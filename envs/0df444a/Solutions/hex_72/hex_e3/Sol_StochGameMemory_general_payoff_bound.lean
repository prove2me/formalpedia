-- Prove2me | solution 1 for StochGameMemory.general_payoff_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:50:56.805934+00:00
-- url     : https://prove2.me/submissions/4f63de81-dda1-46b9-8d7d-d89e99c60dae

import Mathlib
import Definitions.hex_cb.hex_6e.Def_StochGameMemory_GenUpdate
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace InfraAux
lemma comp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (f : β → ℝ) (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simp [Kernel.const_apply]
  · rwa [← Measure.comp_eq_comp_const_apply]
lemma pmf_bind_toMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] (p : PMF α) (g : α → PMF β) :
    (p.bind g).toMeasure = (Kernel.ofFunOfCountable (fun x => (g x).toMeasure)) ∘ₘ p.toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_countable']
  congr 1; funext x
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]
  rfl
lemma int_bdd {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (μ : Measure β) [IsFiniteMeasure μ] (f : β → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hf y))
lemma abs_integral_le {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    (f : β → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) : |∫ y, f y ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hf y))
  simpa [Real.norm_eq_abs] using this
lemma integral_pmf_bind {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] (p : PMF α) (g : α → PMF β)
    (f : β → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(p.bind g).toMeasure = ∫ x, ∫ y, f y ∂(g x).toMeasure ∂p.toMeasure := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun x => (g x).toMeasure) :=
    ⟨fun x => by simp only [Kernel.ofFunOfCountable, Kernel.coe_mk]; infer_instance⟩
  rw [pmf_bind_toMeasure, comp_integral]
  · rfl
  · rw [← pmf_bind_toMeasure]; exact int_bdd _ f C hf
lemma integral_pmf_map {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] (p : PMF α) (g : α → β)
    (f : β → ℝ) :
    ∫ y, f y ∂(p.map g).toMeasure = ∫ x, f (g x) ∂p.toMeasure := by
  rw [← PMF.toMeasure_map (f := g) p (measurable_of_countable g), integral_map
    (measurable_of_countable g).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
lemma integral_pmf_fintype {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
    (p : PMF α) (f : α → ℝ) : ∫ y, f y ∂p.toMeasure = ∑ a, (p a).toReal * f a := by
  rw [PMF.integral_eq_sum]; rfl
lemma integral_pmf_countable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (p : PMF α) (f : α → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂p.toMeasure = ∑' a, (p a).toReal * f a := by
  rw [PMF.integral_eq_tsum _ _ (int_bdd _ f C hf)]; rfl
end InfraAux
namespace Infra
open InfraAux
variable {Z Mem I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Countable Mem]
instance isProbabilityMeasure_playMeasure (Γ : StochasticGame Z I J) (m₁ : Mem)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) :
    IsProbabilityMeasure (Γ.playMeasure m₁ upd act τ z₁) := by
  unfold StochasticGame.playMeasure; infer_instance
theorem measurable_prefix {β : Type*} [MeasurableSpace β] (a : ℕ)
    (F : ((n : Iic a) → Stage Z Mem I J) → β) : Measurable F := by
  exact measurable_of_countable F
theorem measurable_stage {β : Type*} [MeasurableSpace β] (F : Stage Z Mem I J → β) :
    Measurable F := by
  exact measurable_of_countable F
theorem histOf_frestrictLe (ω : Play Z Mem I J) (a : ℕ) :
    StochasticGame.histOf (Preorder.frestrictLe a ω) = List.ofFn (fun i : Fin (a + 1) => ω i) := by
  rfl
theorem integral_coord_zero (Γ : StochasticGame Z I J) (m₁ : Mem)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) (f : Stage Z Mem I J → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ ω, f (ω 0) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      ∫ y, f y ∂(StochasticGame.initPMF m₁ act τ z₁).toMeasure := by
  have hm : (Kernel.trajMeasure (X := fun _ : ℕ => Stage Z Mem I J)
      (StochasticGame.initPMF m₁ act τ z₁).toMeasure (Γ.stepKernel upd act τ)).map
        (Preorder.frestrictLe 0) =
      (StochasticGame.initPMF m₁ act τ z₁).toMeasure.map
        (MeasurableEquiv.piUnique (fun i : Iic 0 => Stage Z Mem I J)).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have e1 : ∫ ω, f (ω 0) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      ∫ x, f (x ⟨0, by simp⟩) ∂((Kernel.trajMeasure (X := fun _ : ℕ => Stage Z Mem I J)
      (StochasticGame.initPMF m₁ act τ z₁).toMeasure (Γ.stepKernel upd act τ)).map
        (Preorder.frestrictLe 0)) := by
    rw [integral_map (Preorder.measurable_frestrictLe 0).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [e1, hm, integral_map (MeasurableEquiv.measurable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rfl
theorem integral_step (Γ : StochasticGame Z I J) (m₁ : Mem)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) (a : ℕ)
    (F : ((n : Iic a) → Stage Z Mem I J) → Stage Z Mem I J → ℝ) (C : ℝ)
    (hF : ∀ p y, |F p y| ≤ C) :
    ∫ ω, F (Preorder.frestrictLe a ω) (ω (a + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      ∫ ω, (∫ y, F (Preorder.frestrictLe a ω) y
          ∂(Γ.stepPMF upd act τ (a + 1) (List.ofFn (fun i : Fin (a + 1) => ω i)) (ω a)).toMeasure)
        ∂(Γ.playMeasure m₁ upd act τ z₁) := by
  set P := Γ.playMeasure m₁ upd act τ z₁ with hP
  have hφ : Measurable (fun ω : Play Z Mem I J => (Preorder.frestrictLe a ω, ω (a + 1))) := by
    fun_prop
  have hG : Measurable (Function.uncurry F) := measurable_of_countable _
  have h1 : ∫ ω, F (Preorder.frestrictLe a ω) (ω (a + 1)) ∂P =
      ∫ q, Function.uncurry F q ∂(P.map (fun ω => (Preorder.frestrictLe a ω, ω (a + 1)))) := by
    rw [integral_map hφ.aemeasurable hG.aestronglyMeasurable]; rfl
  rw [h1, hP, StochasticGame.playMeasure,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, Measure.integral_compProd]
  · rw [integral_map (Preorder.measurable_frestrictLe a).aemeasurable]
    · rfl
    · exact (measurable_of_countable _).aestronglyMeasurable
  · exact int_bdd _ _ C (fun q => hF q.1 q.2)
theorem integral_initPMF (m₁ : Mem) (act : MemStrategy Z I Mem) (τ : P2Strategy Z Mem I J)
    (z₁ : Z) (f : Stage Z Mem I J → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(StochasticGame.initPMF m₁ act τ z₁).toMeasure =
      ∑ a, (act 1 z₁ m₁ a).toReal * ∑ b, (τ ([], z₁, m₁) b).toReal * f (Stage.mk z₁ m₁ a b) := by
  letI : MeasurableSpace Z := ⊤
  letI : MeasurableSpace Mem := ⊤
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSpace J := ⊤
  haveI : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass Mem := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  unfold StochasticGame.initPMF
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_fintype]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_pmf_map, integral_pmf_fintype]
theorem integral_stepPMF (Γ : StochasticGame Z I J)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (t : ℕ) (h : List (Stage Z Mem I J)) (cur : Stage Z Mem I J)
    (f : Stage Z Mem I J → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(Γ.stepPMF upd act τ t h cur).toMeasure =
      ∑ z', (Γ.p cur.z cur.i cur.j z').toReal *
        ∑' m', (upd t cur.z cur.m cur.i cur.j z' m').toReal *
          ∑ a, (act (t + 1) z' m' a).toReal *
            ∑ b, (τ (h, z', m') b).toReal * f (Stage.mk z' m' a b) := by
  letI : MeasurableSpace Z := ⊤
  letI : MeasurableSpace Mem := ⊤
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSpace J := ⊤
  haveI : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass Mem := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  unfold StochasticGame.stepPMF
  have hb1 : ∀ z' m' a, |∫ y, f y ∂((τ (h, z', m')).map fun b => Stage.mk z' m' a b).toMeasure| ≤ C :=
    fun _ _ _ => abs_integral_le _ f C hf
  have hb2 : ∀ z' m', |∫ y, f y ∂((act (t + 1) z' m').bind fun a =>
      (τ (h, z', m')).map fun b => Stage.mk z' m' a b).toMeasure| ≤ C :=
    fun _ _ => abs_integral_le _ f C hf
  have hb3 : ∀ z', |∫ y, f y ∂((upd t cur.z cur.m cur.i cur.j z').bind fun m' =>
      (act (t + 1) z' m').bind fun a =>
        (τ (h, z', m')).map fun b => Stage.mk z' m' a b).toMeasure| ≤ C :=
    fun _ => abs_integral_le _ f C hf
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_fintype]
  refine Finset.sum_congr rfl (fun z' _ => ?_)
  congr 1
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_countable _ _ C (hb2 z')]
  congr 1; funext m'; congr 1
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_fintype]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  rw [integral_pmf_map, integral_pmf_fintype]
theorem integrable_prefix (P : Measure (Play Z Mem I J)) [IsFiniteMeasure P] (a : ℕ)
    (F : ((n : Iic a) → Stage Z Mem I J) → ℝ) (C : ℝ) (hF : ∀ p, |F p| ≤ C) :
    Integrable (fun ω => F (Preorder.frestrictLe a ω)) P := by
  exact Integrable.of_bound ((measurable_of_countable F).comp
    (Preorder.measurable_frestrictLe a)).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hF _))
end Infra
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GA
section pmf
variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
lemma integrable_bdd (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) (C : ℝ)
    (hf : ∀ a, |f a| ≤ C) : Integrable f μ :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
    (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hf a)
lemma tsum_eq_integral (q : PMF α) (f : α → ℝ) (C : ℝ) (hf : ∀ a, |f a| ≤ C) :
    ∑' a, (q a).toReal * f a = ∫ a, f a ∂q.toMeasure := by
  rw [PMF.integral_eq_tsum _ _ (integrable_bdd _ f C hf)]
  simp [smul_eq_mul]
lemma integral_map_pmf {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (q : PMF α) (e : α → β) (f : β → ℝ) :
    ∫ b, f b ∂(q.map e).toMeasure = ∫ a, f (e a) ∂q.toMeasure := by
  rw [← PMF.toMeasure_map e q (measurable_of_countable e),
    integral_map (measurable_of_countable e).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable]
end pmf
lemma sum_pmf_toReal {α : Type*} [Fintype α] (q : PMF α) : ∑ a, (q a).toReal = 1 := by
  have h := q.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => q.apply_ne_top a), h, ENNReal.toReal_one]
lemma pmf_toReal_nonneg {α : Type*} (q : PMF α) (a : α) : 0 ≤ (q a).toReal := ENNReal.toReal_nonneg
lemma integral_coin (c : NNReal) (hc : c ≤ 1) (g : Bool → ℝ) :
    ∫ b, g b ∂(coin c hc).toMeasure = (c : ℝ) * g true + (1 - (c : ℝ)) * g false := by
  rw [PMF.integral_eq_sum]
  simp only [Fintype.univ_bool, smul_eq_mul]
  rw [Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [coin, PMF.ofFintype_apply, if_true, Bool.false_eq_true, if_false]
  have : (c : ENNReal) ≤ 1 := by exact_mod_cast hc
  rw [ENNReal.toReal_sub_of_le this ENNReal.one_ne_top]
  simp
noncomputable def LE (ε M : ℝ) (k : ℕ) (d : ℝ) (φ : ℕ → ℝ) : ℝ :=
  ∫ k', φ k' ∂(levelLaw ε M k d).toMeasure
lemma LE_formula (ε M : ℝ) (k : ℕ) (d : ℝ) (φ : ℕ → ℝ) :
    LE ε M k d φ =
      if 0 < d then φ k + (clipProb (upFormula ε M k d) : ℝ) * (φ (k + 1) - φ k)
      else if d < 0 ∧ M < sOf ε M k then
        φ k + (clipProb (downFormula ε M k d) : ℝ) * (φ (k - 1) - φ k)
      else φ k := by
  unfold LE levelLaw
  split_ifs with h1 h2
  · rw [integral_map_pmf, integral_coin]; simp only [if_true, Bool.false_eq_true, if_false]; ring
  · rw [integral_map_pmf, integral_coin]; simp only [if_true, Bool.false_eq_true, if_false]; ring
  · rw [PMF.toMeasure_pure, integral_dirac]
end GA
end StochGameMemory


namespace StochGameMemory
namespace GA
lemma phi_up (L g e : ℝ) (hL : 8 ≤ L) (he : 0 < e) (he1 : e < 1/36) (hg1 : e/(1+e) ≤ g) (hg2 : g ≤ e) :
    e*(1 - 9*e/8)/L^2 ≤ 1/L - 1/(L+g) := by
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg1
  have hL0 : 0 < L := by linarith
  have hg1' : e ≤ g * (1 + e) := by rw [div_le_iff₀ (by linarith)] at hg1; linarith
  have h1 : e * L ≤ g * L * (1 + e) := by nlinarith
  have h2 : (1+e)*(1-9*e/8)*(L+g) ≤ L := by
    have : (1+e)*(1-9*e/8) ≤ 1 - e/8 := by nlinarith
    have h3 : 0 ≤ 1 - 9*e/8 := by linarith
    calc (1+e)*(1-9*e/8)*(L+g) ≤ (1 - e/8)*(L+g) := by
          apply mul_le_mul_of_nonneg_right this; linarith
      _ ≤ (1 - e/8)*(L+e) := by apply mul_le_mul_of_nonneg_left; linarith; linarith
      _ ≤ L := by nlinarith
  have key : e*(1-9*e/8)*(L+g) ≤ g*L := by
    have : (1+e) * (e*(1-9*e/8)*(L+g)) ≤ (1+e) * (g*L) := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  rw [show 1/L - 1/(L+g) = g/(L*(L+g)) by field_simp; ring,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [key]
lemma phi_dn (L g e : ℝ) (hL : 9 ≤ L) (he : 0 < e) (he1 : e < 1/36) (hg1 : e/(1+e) ≤ g) (hg2 : g ≤ e) :
    -(e/(1+e))*(1 + 9*e/8)/L^2 ≤ 1/L - 1/(L-g) := by
  have hg0 : 0 < g := lt_of_lt_of_le (by positivity) hg1
  have hL0 : 0 < L := by linarith
  have hLg : 0 < L - g := by linarith
  have key : g * L * (1+e) ≤ e*(1 + 9*e/8)*(L-g) := by
    have h1 : g * L * (1+e) ≤ e * L * (1+e) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith); exact mul_le_mul_of_nonneg_right hg2 hL0.le
    have h2 : L * (1+e) ≤ (1 + 9*e/8)*(L-e) := by nlinarith
    have h3 : (1 + 9*e/8)*(L-e) ≤ (1 + 9*e/8)*(L-g) := by nlinarith
    nlinarith
  rw [show 1/L - 1/(L-g) = -(g/(L*(L-g))) by field_simp; ring, neg_mul, neg_div, neg_le_neg_iff,
    div_le_div_iff₀ (by positivity) (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  nlinarith [key]
lemma B_up (ε lam A x xh u Vup dΦ : ℝ) (hε : 0 < ε) (hε1 : ε < 1/4) (hlam : 0 ≤ lam) (hA : 0 < A)
    (hd : 0 < xh - u + ε/2) (hd2 : xh - u + ε/2 ≤ 2) (hxxh : x ≤ xh)
    (hV : |Vup - u| ≤ ε*lam*A/32) (hΦ : lam*A*(1-ε/8) ≤ dΦ) :
    lam*(x-u) + ε*lam/8 ≤ ((xh - u + ε/2)/A) * ((Vup - u) + dΦ) := by
  set d := xh - u + ε/2 with hd_def
  have hp : 0 ≤ d / A := div_nonneg hd.le hA.le
  have h1 : -(d*(ε*lam/32)) ≤ d/A * (Vup - u) := by
    have := (abs_le.mp hV).1
    have h' : d/A * (-(ε*lam*A/32)) ≤ d/A * (Vup - u) := mul_le_mul_of_nonneg_left this hp
    calc -(d*(ε*lam/32)) = d/A * (-(ε*lam*A/32)) := by field_simp
      _ ≤ _ := h'
  have h2 : d*(lam*(1-ε/8)) ≤ d/A * dΦ := by
    have h' : d/A * (lam*A*(1-ε/8)) ≤ d/A * dΦ := mul_le_mul_of_nonneg_left hΦ hp
    calc d*(lam*(1-ε/8)) = d/A * (lam*A*(1-ε/8)) := by field_simp
      _ ≤ _ := h'
  have h3 : d * (ε*lam/32) ≤ 2 * (ε*lam/32) := mul_le_mul_of_nonneg_right hd2 (by positivity)
  have h4 : d * (lam * (ε/8)) ≤ 2 * (lam*(ε/8)) := mul_le_mul_of_nonneg_right hd2 (by positivity)
  have h5 : lam*(x - u + ε/2) ≤ lam * d := mul_le_mul_of_nonneg_left (by linarith) hlam
  rw [mul_add]
  nlinarith
lemma B_dn (ε lam A A' x u Vdn dΦ : ℝ) (hε : 0 < ε) (hε1 : ε < 1/4) (hlam : 0 ≤ lam) (hA : 0 < A)
    (hA' : 0 < A') (hAA' : A ≤ 2*A')
    (hd : x - u + ε/2 < 0) (hd2 : -1 ≤ x - u + ε/2)
    (hV : |Vdn - u| ≤ ε*lam*A/32) (hΦ : -(lam*A'*(1+ε/8)) ≤ dΦ) :
    lam*(x-u) + ε*lam/8 ≤ (-(x - u + ε/2)/A') * ((Vdn - u) + dΦ) := by
  set d := x - u + ε/2 with hd_def
  have hp : 0 ≤ -d / A' := div_nonneg (by linarith) hA'.le
  have hp2 : -d/A' ≤ 2/A := by
    rw [div_le_div_iff₀ hA' hA]; nlinarith
  have h1 : -(ε*lam/16) ≤ -d/A' * (Vdn - u) := by
    have hlo := (abs_le.mp hV).1
    have h' : -d/A' * (-(ε*lam*A/32)) ≤ -d/A' * (Vdn - u) := mul_le_mul_of_nonneg_left hlo hp
    have h'' : 2/A * (-(ε*lam*A/32)) ≤ -d/A' * (-(ε*lam*A/32)) :=
      mul_le_mul_of_nonpos_right hp2 (by have : 0 ≤ ε*lam*A/32 := by positivity
                                         linarith)
    calc -(ε*lam/16) = 2/A * (-(ε*lam*A/32)) := by field_simp; ring
      _ ≤ _ := h''.trans h'
  have h2 : d*(lam*(1+ε/8)) ≤ -d/A' * dΦ := by
    have h' : -d/A' * (-(lam*A'*(1+ε/8))) ≤ -d/A' * dΦ := mul_le_mul_of_nonneg_left hΦ hp
    calc d*(lam*(1+ε/8)) = -d/A' * (-(lam*A'*(1+ε/8))) := by field_simp
      _ ≤ _ := h'
  have h4 : -(lam*(ε/8)) ≤ d * (lam * (ε/8)) := by
    have := mul_le_mul_of_nonneg_right hd2 (show 0 ≤ lam*(ε/8) by positivity)
    linarith
  rw [mul_add]
  nlinarith
lemma B_stay (ε lam x u : ℝ) (hε : 0 ≤ ε) (hlam : 0 ≤ lam) (hd : x - u + ε/2 ≤ 0) :
    lam*(x-u) + ε*lam/8 ≤ 0 := by
  have := mul_le_mul_of_nonneg_left hd hlam
  nlinarith
lemma A_up (ε lam A x xh u Vup ind : ℝ) (hε : 0 < ε) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hA : 0 < A)
    (hd : 0 < xh - u + ε/2) (hd2 : xh - u + ε/2 ≤ 2)
    (hV : |Vup - u| ≤ ε*lam*A/32) (hx0 : 0 ≤ x) (hxh1 : xh ≤ 1)
    (hcase : ind = 1 ∨ (0 ≤ ind ∧ xh = x)) :
    -(9*ε/16) ≤ (x - u + ind) + ((xh - u + ε/2)/A) * (-(Vup - u) - A) := by
  set d := xh - u + ε/2 with hd_def
  have hp : 0 ≤ d / A := div_nonneg hd.le hA.le
  have h1 : d/A * (-(Vup - u)) ≥ -(ε/16) := by
    have hhi := (abs_le.mp hV).2
    have h' : d/A * (-(ε*lam*A/32)) ≤ d/A * (-(Vup - u)) := mul_le_mul_of_nonneg_left (by linarith) hp
    have h3 : d * (ε*lam/32) ≤ 2 * (ε*1/32) := by
      apply mul_le_mul hd2 (by nlinarith) (by positivity) (by norm_num)
    calc -(ε/16) ≤ -(d*(ε*lam/32)) := by linarith
      _ = d/A * (-(ε*lam*A/32)) := by field_simp
      _ ≤ _ := h'
  have h2 : d/A * A = d := by field_simp
  rw [mul_sub, h2]
  rcases hcase with h | ⟨h0, h⟩
  · subst h; linarith
  · rw [h] at hd_def; linarith
lemma A_dn (ε lam A A' x u Vdn ind : ℝ) (hε : 0 < ε) (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1) (hA : 0 < A)
    (hA' : 0 < A') (hAA' : A ≤ 2*A')
    (hd : x - u + ε/2 < 0) (hd2 : -1 ≤ x - u + ε/2)
    (hV : |Vdn - u| ≤ ε*lam*A/32) (hind : 0 ≤ ind) :
    -(9*ε/16) ≤ (x - u + ind) + (-(x - u + ε/2)/A') * (-(Vdn - u) + A') := by
  set d := x - u + ε/2 with hd_def
  have hp : 0 ≤ -d / A' := div_nonneg (by linarith) hA'.le
  have hp2 : -d/A' ≤ 2/A := by
    rw [div_le_div_iff₀ hA' hA]; nlinarith
  have h1 : -(ε/16) ≤ -d/A' * (-(Vdn - u)) := by
    have hhi := (abs_le.mp hV).2
    have h' : -d/A' * (-(ε*lam*A/32)) ≤ -d/A' * (-(Vdn - u)) :=
      mul_le_mul_of_nonneg_left (by linarith) hp
    have h'' : 2/A * (-(ε*lam*A/32)) ≤ -d/A' * (-(ε*lam*A/32)) :=
      mul_le_mul_of_nonpos_right hp2 (by have : 0 ≤ ε*lam*A/32 := by positivity
                                         linarith)
    have h3 : -(ε/16) ≤ 2/A * (-(ε*lam*A/32)) := by
      rw [show 2/A * (-(ε*lam*A/32)) = -(ε*lam/16) by field_simp; ring]; nlinarith
    linarith
  have h2 : -d/A' * A' = -d := by field_simp
  rw [mul_add, h2]
  linarith
lemma A_stay (ε x u ind : ℝ) (hε : 0 < ε)
    (hcase : (ind = 1 ∧ 0 ≤ x ∧ u ≤ 1) ∨ (x - u + ε/2 = 0 ∧ 0 ≤ ind)) :
    -(9*ε/16) ≤ x - u + ind := by
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;> linarith
end GA
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GA
noncomputable def M0 (ε : ℝ) : ℝ := max (Real.exp 9) (18 / ε)
section
variable {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hM : M0 ε ≤ M)
include hε0 hε1 hM
lemma gam_gt : 1 < gammaEps ε := by unfold gammaEps; linarith
lemma M_ge_exp : Real.exp 9 ≤ M := (le_max_left _ _).trans hM
lemma M_pos : 0 < M := (Real.exp_pos 9).trans_le (M_ge_exp hε0 hε1 hM)
lemma s_ge (k : ℕ) : M ≤ sOf ε M k := by
  unfold sOf
  have h1 : 1 ≤ gammaEps ε ^ k := one_le_pow₀ (gam_gt hε0 hε1 hM).le
  have := M_pos hε0 hε1 hM
  nlinarith
lemma s_pos (k : ℕ) : 0 < sOf ε M k := (M_pos hε0 hε1 hM).trans_le (s_ge hε0 hε1 hM k)
lemma s_succ (k : ℕ) : sOf ε M (k + 1) = gammaEps ε * sOf ε M k := by
  unfold sOf; ring
lemma lt_s_iff (k : ℕ) : M < sOf ε M k ↔ 1 ≤ k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    have : k = 0 := by omega
    subst this
    simp [sOf] at h
  · intro hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [s_succ hε0 hε1 hM]
    have h1 := s_ge hε0 hε1 hM j
    have h2 := gam_gt hε0 hε1 hM
    have h3 := M_pos hε0 hε1 hM
    nlinarith
lemma L_ge (k : ℕ) : 9 ≤ Real.log (sOf ε M k) := by
  rw [Real.le_log_iff_exp_le (s_pos hε0 hε1 hM k)]
  exact (M_ge_exp hε0 hε1 hM).trans (s_ge hε0 hε1 hM k)
lemma A_ge (k : ℕ) : 2 ≤ sOf ε M k * (gammaEps ε - 1) := by
  have h1 : 18 / ε ≤ sOf ε M k := ((le_max_right _ _).trans hM).trans (s_ge hε0 hε1 hM k)
  unfold gammaEps
  have : 18 / ε * (ε / 9) = 2 := by field_simp; norm_num
  calc (2:ℝ) = 18 / ε * (ε / 9) := this.symm
    _ ≤ sOf ε M k * (1 + ε / 9 - 1) := by
      rw [show 1 + ε / 9 - 1 = ε / 9 by ring]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
lemma logs_succ (k : ℕ) :
    Real.log (sOf ε M (k + 1)) = Real.log (sOf ε M k) + Real.log (gammaEps ε) := by
  rw [s_succ hε0 hε1 hM, Real.log_mul (by linarith [gam_gt hε0 hε1 hM]) (s_pos hε0 hε1 hM k).ne']
  ring
lemma logg_le : Real.log (gammaEps ε) ≤ ε / 9 := by
  have := Real.log_le_sub_one_of_pos (show 0 < gammaEps ε by linarith [gam_gt hε0 hε1 hM])
  unfold gammaEps at *; linarith
lemma logg_ge : (ε / 9) / (1 + ε / 9) ≤ Real.log (gammaEps ε) := by
  have := Real.one_sub_inv_le_log_of_pos (show 0 < gammaEps ε by linarith [gam_gt hε0 hε1 hM])
  unfold gammaEps at *
  have e : 1 - (1 + ε / 9)⁻¹ = (ε / 9) / (1 + ε / 9) := by field_simp; ring
  linarith
lemma lamA (k : ℕ) : lamLog (sOf ε M k) * (sOf ε M k * (gammaEps ε - 1)) =
    (gammaEps ε - 1) / Real.log (sOf ε M k) ^ 2 := by
  unfold lamLog
  have := s_pos hε0 hε1 hM k
  have := L_ge hε0 hε1 hM k
  field_simp
lemma lam_pos (k : ℕ) : 0 < lamLog (sOf ε M k) := by
  unfold lamLog
  have := s_pos hε0 hε1 hM k
  have := L_ge hε0 hε1 hM k
  positivity
lemma lam_lt_one (k : ℕ) : lamLog (sOf ε M k) < 1 := by
  unfold lamLog
  have h1 := s_pos hε0 hε1 hM k
  have h2 := L_ge hε0 hε1 hM k
  have h3 : 1 ≤ sOf ε M k := by
    have := (M_ge_exp hε0 hε1 hM).trans (s_ge hε0 hε1 hM k)
    have := Real.add_one_le_exp 9
    linarith
  rw [div_lt_one (by positivity)]
  nlinarith
lemma Lsq_mono (k : ℕ) : 1 / Real.log (sOf ε M (k + 1)) ^ 2 ≤ 1 / Real.log (sOf ε M k) ^ 2 := by
  rw [logs_succ hε0 hε1 hM]
  have h1 := L_ge hε0 hε1 hM k
  have h2 : 0 ≤ Real.log (gammaEps ε) :=
    le_trans (by positivity) (logg_ge hε0 hε1 hM)
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith
lemma V1_le (k : ℕ) (a b : ℝ)
    (h : |a - b| ≤ ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)) :
    |b - a| ≤ ε * lamLog (sOf ε M k) * (sOf ε M k * (gammaEps ε - 1)) / 32 := by
  rw [abs_sub_comm]
  refine h.trans ?_
  rw [mul_assoc ε, lamA hε0 hε1 hM]
  have hm := Lsq_mono hε0 hε1 hM k
  have hg : 0 ≤ ε * (gammaEps ε - 1) := by
    have := gam_gt hε0 hε1 hM; positivity
  calc ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)
      = ε * (gammaEps ε - 1) / 32 * (1 / Real.log (sOf ε M (k + 1)) ^ 2) := by
        field_simp
    _ ≤ ε * (gammaEps ε - 1) / 32 * (1 / Real.log (sOf ε M k) ^ 2) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
    _ = ε * ((gammaEps ε - 1) / Real.log (sOf ε M k) ^ 2) / 32 := by
        field_simp
lemma phi_up' (k : ℕ) :
    lamLog (sOf ε M k) * (sOf ε M k * (gammaEps ε - 1)) * (1 - ε / 8) ≤
      1 / Real.log (sOf ε M k) - 1 / Real.log (sOf ε M (k + 1)) := by
  rw [lamA hε0 hε1 hM, logs_succ hε0 hε1 hM]
  have h := phi_up (Real.log (sOf ε M k)) (Real.log (gammaEps ε)) (ε / 9)
    (by linarith [L_ge hε0 hε1 hM k]) (by positivity) (by linarith)
    (logg_ge hε0 hε1 hM) (logg_le hε0 hε1 hM)
  have e : (gammaEps ε - 1) / Real.log (sOf ε M k) ^ 2 * (1 - ε / 8) =
      ε / 9 * (1 - 9 * (ε / 9) / 8) / Real.log (sOf ε M k) ^ 2 := by
    unfold gammaEps; ring
  rw [e]; exact h
lemma phi_dn' (j : ℕ) :
    -(lamLog (sOf ε M (j + 1)) * (sOf ε M (j + 1) * (1 - (gammaEps ε)⁻¹)) * (1 + ε / 8)) ≤
      1 / Real.log (sOf ε M (j + 1)) - 1 / Real.log (sOf ε M j) := by
  have hL : Real.log (sOf ε M j) = Real.log (sOf ε M (j + 1)) - Real.log (gammaEps ε) := by
    rw [logs_succ hε0 hε1 hM]; ring
  rw [hL]
  have h := phi_dn (Real.log (sOf ε M (j + 1))) (Real.log (gammaEps ε)) (ε / 9)
    (L_ge hε0 hε1 hM _) (by positivity) (by linarith)
    (logg_ge hε0 hε1 hM) (logg_le hε0 hε1 hM)
  have hs := s_pos hε0 hε1 hM (j + 1)
  have hL9 := L_ge hε0 hε1 hM (j + 1)
  have e : lamLog (sOf ε M (j + 1)) * (sOf ε M (j + 1) * (1 - (gammaEps ε)⁻¹)) * (1 + ε / 8) =
      (ε / 9 / (1 + ε / 9)) * (1 + 9 * (ε / 9) / 8) / Real.log (sOf ε M (j + 1)) ^ 2 := by
    unfold lamLog gammaEps
    field_simp
    ring
  rw [e, ← neg_div, ← neg_mul]; exact h
lemma A'_pos (k : ℕ) : 0 < sOf ε M k * (1 - (gammaEps ε)⁻¹) := by
  have := s_pos hε0 hε1 hM k
  have h := gam_gt hε0 hε1 hM
  have : (gammaEps ε)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h
  nlinarith
lemma A_le_2A' (k : ℕ) : sOf ε M k * (gammaEps ε - 1) ≤ 2 * (sOf ε M k * (1 - (gammaEps ε)⁻¹)) := by
  have hs := s_pos hε0 hε1 hM k
  have h := gam_gt hε0 hε1 hM
  have e : 1 - (gammaEps ε)⁻¹ = (gammaEps ε - 1) / gammaEps ε := by field_simp
  rw [e]
  have hg2 : gammaEps ε ≤ 2 := by unfold gammaEps; linarith
  rw [show 2 * (sOf ε M k * ((gammaEps ε - 1) / gammaEps ε)) =
    sOf ε M k * (gammaEps ε - 1) * (2 / gammaEps ε) by field_simp]
  have : 1 ≤ 2 / gammaEps ε := by rw [le_div_iff₀ (by linarith)]; linarith
  have : 0 ≤ sOf ε M k * (gammaEps ε - 1) := by nlinarith
  nlinarith
lemma clip_up (k : ℕ) (d : ℝ) (hd : 0 < d) (hd2 : d ≤ 2) :
    (clipProb (upFormula ε M k d) : ℝ) = d / (sOf ε M k * (gammaEps ε - 1)) := by
  have hA := A_ge hε0 hε1 hM k
  have h1 : d / (sOf ε M k * (gammaEps ε - 1)) ≤ 1 := by
    rw [div_le_one (by linarith)]; linarith
  have h0 : 0 ≤ d / (sOf ε M k * (gammaEps ε - 1)) := div_nonneg hd.le (by linarith)
  show max 0 (min 1 (upFormula ε M k d)) = _
  rw [upFormula, if_pos hd, min_eq_right h1, max_eq_right h0]
lemma clip_dn (k : ℕ) (d : ℝ) (hd : d < 0) (hd2 : -1 ≤ d) (hk : M < sOf ε M k) :
    (clipProb (downFormula ε M k d) : ℝ) = -d / (sOf ε M k * (1 - (gammaEps ε)⁻¹)) := by
  have hA' := A'_pos hε0 hε1 hM k
  have hA := A_ge hε0 hε1 hM k
  have h2 := A_le_2A' hε0 hε1 hM k
  have e : d / (sOf ε M k * ((gammaEps ε)⁻¹ - 1)) = -d / (sOf ε M k * (1 - (gammaEps ε)⁻¹)) := by
    rw [show sOf ε M k * ((gammaEps ε)⁻¹ - 1) = -(sOf ε M k * (1 - (gammaEps ε)⁻¹)) by ring,
      div_neg, neg_div]
  have h1 : -d / (sOf ε M k * (1 - (gammaEps ε)⁻¹)) ≤ 1 := by
    rw [div_le_one hA']; linarith
  have h0 : 0 ≤ -d / (sOf ε M k * (1 - (gammaEps ε)⁻¹)) := div_nonneg (by linarith) hA'.le
  show max 0 (min 1 (downFormula ε M k d)) = _
  rw [downFormula, if_pos ⟨hd, hk⟩, e, min_eq_right h1, max_eq_right h0]
lemma s_pred (j : ℕ) : sOf ε M j - sOf ε M (j + 1) = -(sOf ε M (j + 1) * (1 - (gammaEps ε)⁻¹)) := by
  rw [s_succ hε0 hε1 hM]
  have := gam_gt hε0 hε1 hM
  field_simp
  ring
end
end GA
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GA
section
variable {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hM : M0 ε ≤ M)
include hε0 hε1 hM
lemma V1_eq (k : ℕ) :
    ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M k) ^ 2) =
      ε * lamLog (sOf ε M k) * (sOf ε M k * (gammaEps ε - 1)) / 32 := by
  rw [mul_assoc ε, lamA hε0 hε1 hM]
  have := L_ge hε0 hε1 hM k
  field_simp
lemma B1_z (k : ℕ) (x xh : ℝ) (hx0 : 0 ≤ x) (hxxh : x ≤ xh) (hxh1 : xh ≤ 1)
    (hgood : xh = x ∨ k = 0) (vf : ℕ → ℝ) (hv : ∀ k, 0 ≤ vf k ∧ vf k ≤ 1)
    (hV1 : ∀ k, |vf k - vf (k + 1)| ≤
      ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)) :
    lamLog (sOf ε M k) * (x - vf k) + ε * lamLog (sOf ε M k) / 8 +
        (vf k - 1 / Real.log (sOf ε M k)) ≤
      LE ε M k (xh - vf k + ε / 2) (fun k' => vf k' - 1 / Real.log (sOf ε M k')) := by
  rw [LE_formula]
  split_ifs with h1 h2
  · rw [clip_up hε0 hε1 hM k _ h1 (by linarith [(hv k).1])]
    have hB := B_up ε (lamLog (sOf ε M k)) (sOf ε M k * (gammaEps ε - 1)) x xh (vf k) (vf (k + 1))
      (1 / Real.log (sOf ε M k) - 1 / Real.log (sOf ε M (k + 1))) hε0 hε1
      (lam_pos hε0 hε1 hM k).le (by linarith [A_ge hε0 hε1 hM k]) h1 (by linarith [(hv k).1])
      hxxh (V1_le hε0 hε1 hM k _ _ (hV1 k)) (phi_up' hε0 hε1 hM k)
    have e : (vf (k + 1) - 1 / Real.log (sOf ε M (k + 1))) - (vf k - 1 / Real.log (sOf ε M k)) =
        (vf (k + 1) - vf k) + (1 / Real.log (sOf ε M k) - 1 / Real.log (sOf ε M (k + 1))) := by
      ring
    rw [e]; linarith
  · have hk := (lt_s_iff hε0 hε1 hM k).1 h2.2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hx : xh = x := hgood.resolve_right (by omega)
    rw [hx] at h2 ⊢
    rw [clip_dn hε0 hε1 hM (j + 1) _ h2.1 (by linarith [(hv (j + 1)).2]) h2.2]
    simp only [Nat.add_sub_cancel]
    have hV : |vf j - vf (j + 1)| ≤
        ε * lamLog (sOf ε M (j + 1)) * (sOf ε M (j + 1) * (gammaEps ε - 1)) / 32 := by
      rw [← V1_eq hε0 hε1 hM]; exact hV1 j
    have hB := B_dn ε (lamLog (sOf ε M (j + 1))) (sOf ε M (j + 1) * (gammaEps ε - 1))
      (sOf ε M (j + 1) * (1 - (gammaEps ε)⁻¹)) x (vf (j + 1)) (vf j)
      (1 / Real.log (sOf ε M (j + 1)) - 1 / Real.log (sOf ε M j)) hε0 hε1
      (lam_pos hε0 hε1 hM _).le (by linarith [A_ge hε0 hε1 hM (j + 1)])
      (A'_pos hε0 hε1 hM _) (A_le_2A' hε0 hε1 hM _) h2.1 (by linarith [(hv (j + 1)).2]) hV
      (phi_dn' hε0 hε1 hM j)
    have e : (vf j - 1 / Real.log (sOf ε M j)) - (vf (j + 1) - 1 / Real.log (sOf ε M (j + 1))) =
        (vf j - vf (j + 1)) + (1 / Real.log (sOf ε M (j + 1)) - 1 / Real.log (sOf ε M j)) := by
      ring
    rw [e]; linarith
  · have := B_stay ε (lamLog (sOf ε M k)) x (vf k) hε0.le (lam_pos hε0 hε1 hM k).le
      (by push Not at h1; linarith)
    linarith
lemma A_z (k n : ℕ) (hkn : k + 1 ≤ n) (x xh : ℝ) (hx0 : 0 ≤ x) (hxxh : x ≤ xh) (hxh1 : xh ≤ 1)
    (hgood : xh = x ∨ k = 0) (vf : ℕ → ℝ) (hv : ∀ k, 0 ≤ vf k ∧ vf k ≤ 1)
    (hV1 : ∀ k, |vf k - vf (k + 1)| ≤
      ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2))
    (c : ℝ) (hc : c = x + sOf ε M k + (if k = 0 then (1 : ℝ) else 0)) :
    -(9 * ε / 16) ≤
      LE ε M k (xh - vf k + ε / 2) (fun k' => c - vf k' - sOf ε M (min k' n)) := by
  rw [LE_formula]
  have hk0 : min k n = k := min_eq_left (by omega)
  have hk1 : min (k + 1) n = k + 1 := min_eq_left hkn
  have hk2 : min (k - 1) n = k - 1 := min_eq_left (by omega)
  simp only [hk0, hk1, hk2]
  have hind0 : 0 ≤ (if k = 0 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
  split_ifs with h1 h2
  · rw [clip_up hε0 hε1 hM k _ h1 (by linarith [(hv k).1])]
    have hcase : (if k = 0 then (1 : ℝ) else 0) = 1 ∨
        (0 ≤ (if k = 0 then (1 : ℝ) else 0) ∧ xh = x) := by
      by_cases hk : k = 0
      · left; simp [hk]
      · right; exact ⟨hind0, hgood.resolve_right hk⟩
    have hA := A_up ε (lamLog (sOf ε M k)) (sOf ε M k * (gammaEps ε - 1)) x xh (vf k) (vf (k + 1))
      (if k = 0 then (1 : ℝ) else 0) hε0 (lam_pos hε0 hε1 hM k).le (lam_lt_one hε0 hε1 hM k).le
      (by linarith [A_ge hε0 hε1 hM k]) h1 (by linarith [(hv k).1])
      (V1_le hε0 hε1 hM k _ _ (hV1 k)) hx0 hxh1 hcase
    have e1 : c - vf k - sOf ε M k = x - vf k + (if k = 0 then (1 : ℝ) else 0) := by
      rw [hc]; ring
    have e2 : (c - vf (k + 1) - sOf ε M (k + 1)) - (c - vf k - sOf ε M k) =
        -(vf (k + 1) - vf k) - sOf ε M k * (gammaEps ε - 1) := by
      rw [s_succ hε0 hε1 hM]; ring
    rw [e2, e1]; linarith
  · have hk := (lt_s_iff hε0 hε1 hM k).1 h2.2
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hx : xh = x := hgood.resolve_right (by omega)
    rw [hx] at h2 ⊢
    rw [clip_dn hε0 hε1 hM (j + 1) _ h2.1 (by linarith [(hv (j + 1)).2]) h2.2]
    simp only [Nat.add_sub_cancel]
    have hV : |vf j - vf (j + 1)| ≤
        ε * lamLog (sOf ε M (j + 1)) * (sOf ε M (j + 1) * (gammaEps ε - 1)) / 32 := by
      rw [← V1_eq hε0 hε1 hM]; exact hV1 j
    have hA := A_dn ε (lamLog (sOf ε M (j + 1))) (sOf ε M (j + 1) * (gammaEps ε - 1))
      (sOf ε M (j + 1) * (1 - (gammaEps ε)⁻¹)) x (vf (j + 1)) (vf j)
      (if j + 1 = 0 then (1 : ℝ) else 0) hε0
      (lam_pos hε0 hε1 hM _).le (lam_lt_one hε0 hε1 hM _).le
      (by linarith [A_ge hε0 hε1 hM (j + 1)])
      (A'_pos hε0 hε1 hM _) (A_le_2A' hε0 hε1 hM _) h2.1 (by linarith [(hv (j + 1)).2]) hV hind0
    have e1 : c - vf (j + 1) - sOf ε M (j + 1) = x - vf (j + 1) + (if j + 1 = 0 then (1 : ℝ) else 0) := by
      rw [hc]; ring
    have e2 : (c - vf j - sOf ε M j) - (c - vf (j + 1) - sOf ε M (j + 1)) =
        -(vf j - vf (j + 1)) + sOf ε M (j + 1) * (1 - (gammaEps ε)⁻¹) := by
      have := s_pred hε0 hε1 hM j
      linarith
    rw [e2, e1]; linarith
  · have e1 : c - vf k - sOf ε M k = x - vf k + (if k = 0 then (1 : ℝ) else 0) := by
      rw [hc]; ring
    rw [e1]
    apply A_stay ε x (vf k) _ hε0
    by_cases hk : k = 0
    · left; subst hk; exact ⟨by simp, hx0, (hv 0).2⟩
    · right
      have hMs : M < sOf ε M k := (lt_s_iff hε0 hε1 hM k).2 (by omega)
      have hx : xh = x := hgood.resolve_right hk
      refine ⟨?_, hind0⟩
      push Not at h1 h2
      have := h2 |>.mt (not_le.mpr hMs)
      rw [hx] at h1 this
      linarith
end
end GA
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GA
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]
lemma levelLaw_support_le (ε M : ℝ) (k : ℕ) (d : ℝ) (k' : ℕ)
    (h : k' ∈ (levelLaw ε M k d).support) : k' ≤ k + 1 := by
  unfold levelLaw at h
  split_ifs at h with h1 h2
  · rw [PMF.mem_support_map_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    cases b <;> simp
  · rw [PMF.mem_support_map_iff] at h
    obtain ⟨b, -, rfl⟩ := h
    cases b <;> simp <;> omega
  · rw [PMF.support_pure, Set.mem_singleton_iff] at h
    omega
variable (Γ : StochasticGame Z I J) (ε M : ℝ) (lamf : ℝ → ℝ) (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ)
  (xhat : Z → ℕ → I → J → ℝ) (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J)
lemma support_step (t : ℕ) (h : List (Stage Z ℕ I J)) (cur : Stage Z ℕ I J)
    (y : Stage Z ℕ I J)
    (hy : y ∈ (Γ.stepPMF (Γ.encUpdate ε M lamf κ enc xhat) act τ t h cur).support) :
    ∃ k', k' ≤ κ cur.m + 1 ∧ y.m = enc k' y.z := by
  unfold StochasticGame.stepPMF at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨z', -, hy⟩ := hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨m', hm', hy⟩ := hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨a, -, hy⟩ := hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨b, -, rfl⟩ := hy
  simp only [StochasticGame.encUpdate, PMF.mem_support_map_iff] at hm'
  obtain ⟨k', hk', rfl⟩ := hm'
  exact ⟨k', levelLaw_support_le _ _ _ _ _ hk', rfl⟩
lemma support_init (m₁ : ℕ) (z₁ : Z) (y : Stage Z ℕ I J)
    (hy : y ∈ (StochasticGame.initPMF m₁ act τ z₁).support) : y.m = m₁ ∧ y.z = z₁ := by
  unfold StochasticGame.initPMF at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨a, -, hy⟩ := hy
  rw [PMF.mem_support_map_iff] at hy
  obtain ⟨b, -, rfl⟩ := hy
  exact ⟨rfl, rfl⟩
lemma step_level (hκ : ∀ k z, κ (enc k z) = k) (t : ℕ) (h : List (Stage Z ℕ I J))
    (cur : Stage Z ℕ I J) (g : Z → ℕ → ℝ) (C : ℝ) (hg : ∀ z k, |g z k| ≤ C) :
    ∫ y, g y.z (κ y.m) ∂(Γ.stepPMF (Γ.encUpdate ε M lamf κ enc xhat) act τ t h cur).toMeasure =
      ∑ z', (Γ.p cur.z cur.i cur.j z').toReal *
        LE ε M (κ cur.m) (xhat cur.z cur.m cur.i cur.j -
          Γ.discValue (lamf (sOf ε M (κ cur.m))) z' + ε / 2) (g z') := by
  rw [Infra.integral_stepPMF Γ _ act τ t h cur (fun y => g y.z (κ y.m)) C (fun y => hg _ _)]
  refine Finset.sum_congr rfl fun z' _ => ?_
  congr 1
  have hin : ∀ m' : ℕ, (∑ a, (act (t + 1) z' m' a).toReal *
      ∑ b, (τ (h, z', m') b).toReal * g (Stage.mk z' m' a b).z (κ (Stage.mk z' m' a b).m)) =
      g z' (κ m') := by
    intro m'
    simp only [Stage.mk, Stage.z, Stage.m]
    simp_rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
  simp_rw [hin]
  rw [tsum_eq_integral _ (fun m' => g z' (κ m')) C (fun m' => hg _ _)]
  simp only [StochasticGame.encUpdate]
  rw [integral_map_pmf]
  simp only [hκ]
  rfl
end GA
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GA
variable {Z Mem I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Countable Mem]
lemma abs_integral_le_of_bdd {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (f : α → ℝ) (C : ℝ) (hf : ∀ a, |f a| ≤ C) : |∫ a, f a ∂μ| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (ae_of_all _ fun a => by simpa [Real.norm_eq_abs] using hf a)
  simpa [Real.norm_eq_abs] using h
variable (Γ : StochasticGame Z I J) (m₁ : Mem) (upd : ℕ → Z → Mem → I → J → Z → PMF Mem)
  (act : MemStrategy Z I Mem) (τ : P2Strategy Z Mem I J) (z₁ : Z)
lemma integrable_stage (c : ℕ) (G : Stage Z Mem I J → ℝ) (C : ℝ) (hG : ∀ y, |G y| ≤ C) :
    Integrable (fun ω : Play Z Mem I J => G (ω c)) (Γ.playMeasure m₁ upd act τ z₁) := by
  have := Infra.integrable_prefix (Γ.playMeasure m₁ upd act τ z₁) c
    (fun p => G (p ⟨c, Finset.mem_Iic.mpr le_rfl⟩)) C (fun p => hG _)
  exact this
lemma tower_ge (a : ℕ) (F : Stage Z Mem I J → Stage Z Mem I J → ℝ) (CF : ℝ)
    (hF : ∀ c y, |F c y| ≤ CF) (G : Stage Z Mem I J → ℝ) (CG : ℝ) (hG : ∀ y, |G y| ≤ CG)
    (good : Stage Z Mem I J → Prop)
    (hgood : ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), good (ω a))
    (hpt : ∀ (h : List (Stage Z Mem I J)) (cur : Stage Z Mem I J), good cur →
      G cur ≤ ∫ y, F cur y ∂(Γ.stepPMF upd act τ (a + 1) h cur).toMeasure) :
    ∫ ω, G (ω a) ∂(Γ.playMeasure m₁ upd act τ z₁) ≤
      ∫ ω, F (ω a) (ω (a + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁) := by
  have hmem : a ∈ Finset.Iic a := Finset.mem_Iic.mpr le_rfl
  have hstep := Infra.integral_step Γ m₁ upd act τ z₁ a (fun p y => F (p ⟨a, hmem⟩) y) CF
    (fun p y => hF _ _)
  simp only [Preorder.frestrictLe_apply] at hstep
  rw [hstep]
  refine integral_mono_ae (integrable_stage Γ m₁ upd act τ z₁ a G CG hG) ?_ ?_
  · have hint := Infra.integrable_prefix (Γ.playMeasure m₁ upd act τ z₁) a
      (fun p => ∫ y, F (p ⟨a, hmem⟩) y ∂(Γ.stepPMF upd act τ (a + 1)
          (StochasticGame.histOf p) (p ⟨a, hmem⟩)).toMeasure) CF
      (fun p => abs_integral_le_of_bdd _ _ CF (fun y => hF _ _))
    refine hint.congr (ae_of_all _ fun ω => ?_)
    simp only [Infra.histOf_frestrictLe, Preorder.frestrictLe_apply]
  · filter_upwards [hgood] with ω hω
    exact hpt _ _ hω
lemma half_ge (c : ℕ) (W : Stage Z Mem I J → ℝ) (CW : ℝ) (hW : ∀ y, |W y| ≤ CW)
    (hpt : ∀ (t : ℕ) (z : Z) (m : Mem) (μ : PMF J),
      0 ≤ ∑ a, (act t z m a).toReal * ∑ b, (μ b).toReal * W (Stage.mk z m a b)) :
    0 ≤ ∫ ω, W (ω c) ∂(Γ.playMeasure m₁ upd act τ z₁) := by
  cases c with
  | zero =>
    rw [Infra.integral_coord_zero Γ m₁ upd act τ z₁ W CW hW,
      Infra.integral_initPMF m₁ act τ z₁ W CW hW]
    exact hpt 1 z₁ m₁ _
  | succ a =>
    have h := tower_ge Γ m₁ upd act τ z₁ a (fun _ y => W y) CW (fun _ y => hW y) (fun _ => 0) 0
      (fun _ => by simp) (fun _ => True) (ae_of_all _ fun _ => trivial) ?_
    · simpa using h
    · intro hh cur _
      rw [Infra.integral_stepPMF Γ upd act τ (a + 1) hh cur W CW hW]
      refine Finset.sum_nonneg fun z' _ => mul_nonneg ENNReal.toReal_nonneg ?_
      exact tsum_nonneg fun m' => mul_nonneg ENNReal.toReal_nonneg (hpt _ _ _ _)
lemma ae_good_succ (a : ℕ) (good good' : Stage Z Mem I J → Prop)
    (hgood : ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), good (ω a))
    (hpt : ∀ (h : List (Stage Z Mem I J)) (cur : Stage Z Mem I J), good cur →
      ∀ y ∈ (Γ.stepPMF upd act τ (a + 1) h cur).support, good' y) :
    ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), good' (ω (a + 1)) := by
  classical
  let F : Stage Z Mem I J → Stage Z Mem I J → ℝ := fun _ y => if good' y then 0 else 1
  have hF : ∀ c y, |F c y| ≤ 1 := by intro c y; simp only [F]; split_ifs <;> simp
  have h := tower_ge Γ m₁ upd act τ z₁ a (fun c y => -F c y) 1 (by simpa using hF)
    (fun _ => 0) 0 (fun _ => by simp) good hgood ?_
  · simp only [integral_zero, integral_neg, Left.nonneg_neg_iff] at h
    have h0 : ∫ ω, F (ω a) (ω (a + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁) = 0 :=
      le_antisymm h (integral_nonneg fun ω => by simp only [F]; split_ifs <;> norm_num)
    have hint : Integrable (fun ω : Play Z Mem I J => F (ω a) (ω (a + 1)))
        (Γ.playMeasure m₁ upd act τ z₁) := by
      have := Infra.integrable_prefix (Γ.playMeasure m₁ upd act τ z₁) (a + 1)
        (fun p => F (p ⟨a, Finset.mem_Iic.mpr (Nat.le_succ a)⟩)
          (p ⟨a + 1, Finset.mem_Iic.mpr le_rfl⟩)) 1
        (fun p => hF (p ⟨a, Finset.mem_Iic.mpr (Nat.le_succ a)⟩) (p ⟨a + 1, Finset.mem_Iic.mpr le_rfl⟩))
      exact this
    have := (integral_eq_zero_iff_of_nonneg (fun ω => by simp only [F]; split_ifs <;> norm_num)
      hint).mp h0
    filter_upwards [this] with ω hω
    simp only [F, Pi.zero_apply] at hω
    by_contra hc
    simp [hc] at hω
  · intro hh cur hcur
    rw [integral_neg, PMF.integral_eq_tsum _ _
      (GA.integrable_bdd _ _ 1 (fun y => hF cur y))]
    have : ∑' y, ((Γ.stepPMF upd act τ (a + 1) hh cur) y).toReal • F cur y = 0 := by
      refine (tsum_congr fun y => ?_).trans tsum_zero
      by_cases hy : y ∈ (Γ.stepPMF upd act τ (a + 1) hh cur).support
      · simp [F, hpt hh cur hcur y hy]
      · rw [PMF.mem_support_iff, not_not] at hy
        simp [hy]
    rw [this]; simp
lemma ae_good_zero (good : Stage Z Mem I J → Prop)
    (hpt : ∀ y ∈ (StochasticGame.initPMF m₁ act τ z₁).support, good y) :
    ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), good (ω 0) := by
  classical
  let F : Stage Z Mem I J → ℝ := fun y => if good y then 0 else 1
  have hF : ∀ y, |F y| ≤ 1 := by intro y; simp only [F]; split_ifs <;> simp
  have h0 : ∫ ω, F (ω 0) ∂(Γ.playMeasure m₁ upd act τ z₁) = 0 := by
    rw [Infra.integral_coord_zero Γ m₁ upd act τ z₁ F 1 hF,
      PMF.integral_eq_tsum _ _ (GA.integrable_bdd _ _ 1 hF)]
    refine (tsum_congr fun y => ?_).trans tsum_zero
    by_cases hy : y ∈ (StochasticGame.initPMF m₁ act τ z₁).support
    · simp [F, hpt y hy]
    · rw [PMF.mem_support_iff, not_not] at hy
      simp [hy]
  have hint : Integrable (fun ω : Play Z Mem I J => F (ω 0)) (Γ.playMeasure m₁ upd act τ z₁) :=
    integrable_stage Γ m₁ upd act τ z₁ 0 F 1 hF
  have := (integral_eq_zero_iff_of_nonneg (fun ω => by simp only [F]; split_ifs <;> norm_num)
    hint).mp h0
  filter_upwards [this] with ω hω
  simp only [F, Pi.zero_apply] at hω
  by_contra hc
  simp [hc] at hω
end GA
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GA
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]
lemma LE_sub_const (ε M : ℝ) (k : ℕ) (d : ℝ) (φ : ℕ → ℝ) (C : ℝ) :
    LE ε M k d (fun k' => φ k' - C) = LE ε M k d φ - C := by
  rw [LE_formula, LE_formula]; split_ifs <;> ring
lemma sum_affine (q : PMF Z) (A B : ℝ) (u : Z → ℝ) :
    ∑ z, (q z).toReal * (A + B * u z) = A + B * ∑ z, (q z).toReal * u z := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, sum_pmf_toReal, one_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun z _ => by ring
lemma sum_pmf_bound (q : PMF Z) (u : Z → ℝ) (h : ∀ z, 0 ≤ u z ∧ u z ≤ 1) :
    0 ≤ ∑ z, (q z).toReal * u z ∧ ∑ z, (q z).toReal * u z ≤ 1 := by
  constructor
  · exact Finset.sum_nonneg fun z _ => mul_nonneg ENNReal.toReal_nonneg (h z).1
  · calc ∑ z, (q z).toReal * u z ≤ ∑ z, (q z).toReal * 1 :=
          Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z).2 ENNReal.toReal_nonneg
      _ = 1 := by simp [sum_pmf_toReal]
noncomputable def lamS (ε M : ℝ) (κ : ℕ → ℕ) (y : Stage Z ℕ I J) : ℝ := lamLog (sOf ε M (κ y.m))
noncomputable def vS (Γ : StochasticGame Z I J) (ε M : ℝ) (κ : ℕ → ℕ) (y : Stage Z ℕ I J) : ℝ :=
  Γ.discValue (lamS ε M κ y) y.z
noncomputable def Yf (Γ : StochasticGame Z I J) (ε M : ℝ) (κ : ℕ → ℕ) (y : Stage Z ℕ I J) : ℝ :=
  vS Γ ε M κ y - 1 / Real.log (sOf ε M (κ y.m))
noncomputable def Wf (Γ : StochasticGame Z I J) (ε M : ℝ) (κ : ℕ → ℕ) (y : Stage Z ℕ I J) : ℝ :=
  lamS ε M κ y * Γ.r y.z y.i y.j +
    (1 - lamS ε M κ y) * ∑ z', (Γ.p y.z y.i y.j z').toReal * Γ.discValue (lamS ε M κ y) z' -
    vS Γ ε M κ y
noncomputable def indS (κ : ℕ → ℕ) (y : Stage Z ℕ I J) : ℝ := if κ y.m = 0 then 1 else 0
noncomputable def rS (Γ : StochasticGame Z I J) (y : Stage Z ℕ I J) : ℝ := Γ.r y.z y.i y.j
noncomputable def sT (ε M : ℝ) (κ : ℕ → ℕ) (n : ℕ) (y : Stage Z ℕ I J) : ℝ :=
  sOf ε M (min (κ y.m) n)
def good (Γ : StochasticGame Z I J) (κ : ℕ → ℕ) (xhat : Z → ℕ → I → J → ℝ) (m₁ : ℕ) (c : ℕ)
    (y : Stage Z ℕ I J) : Prop :=
  κ y.m ≤ c ∧ (xhat y.z y.m y.i y.j = Γ.r y.z y.i y.j ∨ y.m = m₁)
section
variable (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
  (hv01 : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z, 0 ≤ Γ.discValue lam z ∧ Γ.discValue lam z ≤ 1)
  {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hM : M0 ε ≤ M) {κ : ℕ → ℕ}
include hε0 hε1 hM
lemma s_min_le (k n : ℕ) : sOf ε M (min k n) ≤ sOf ε M n := by
  unfold sOf
  have hM0 := M_pos hε0 hε1 hM
  have := pow_le_pow_right₀ (gam_gt hε0 hε1 hM).le (min_le_right k n)
  nlinarith
lemma vk_bd (k : ℕ) (z : Z) (hv01 : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z,
      0 ≤ Γ.discValue lam z ∧ Γ.discValue lam z ≤ 1) :
    0 ≤ Γ.discValue (lamLog (sOf ε M k)) z ∧ Γ.discValue (lamLog (sOf ε M k)) z ≤ 1 :=
  hv01 _ (lam_pos hε0 hε1 hM k) (lam_lt_one hε0 hε1 hM k) z
lemma phi_bd (k : ℕ) : 0 ≤ 1 / Real.log (sOf ε M k) ∧ 1 / Real.log (sOf ε M k) ≤ 1 := by
  have := L_ge hε0 hε1 hM k
  constructor
  · positivity
  · rw [div_le_one (by linarith)]; linarith
include hv01 in
lemma vS_bd (y : Stage Z ℕ I J) : |vS Γ ε M κ y| ≤ 1 := by
  have := vk_bd Γ hε0 hε1 hM (κ y.m) y.z hv01
  rw [abs_le]; unfold vS lamS; constructor <;> linarith
include hv01 in
lemma Yf_bd (y : Stage Z ℕ I J) : |Yf Γ ε M κ y| ≤ 2 := by
  have := vk_bd Γ hε0 hε1 hM (κ y.m) y.z hv01
  have := phi_bd hε0 hε1 hM (κ y.m)
  rw [abs_le]; unfold Yf vS lamS; constructor <;> linarith
lemma lamS_bd (y : Stage Z ℕ I J) : |lamS ε M κ y| ≤ 1 := by
  have := lam_pos hε0 hε1 hM (κ y.m)
  have := lam_lt_one hε0 hε1 hM (κ y.m)
  rw [abs_le]; unfold lamS; constructor <;> linarith
include hv01 hr in
lemma Wf_bd (y : Stage Z ℕ I J) : |Wf Γ ε M κ y| ≤ 3 := by
  have h1 := vk_bd Γ hε0 hε1 hM (κ y.m) y.z hv01
  have h2 := lam_pos hε0 hε1 hM (κ y.m)
  have h3 := lam_lt_one hε0 hε1 hM (κ y.m)
  have h4 := sum_pmf_bound (Γ.p y.z y.i y.j) _ (fun z => vk_bd Γ hε0 hε1 hM (κ y.m) z hv01)
  have h5 := hr y.z y.i y.j
  have h6 : 0 ≤ lamLog (sOf ε M (κ y.m)) * Γ.r y.z y.i y.j := mul_nonneg h2.le h5.1
  have h7 : lamLog (sOf ε M (κ y.m)) * Γ.r y.z y.i y.j ≤ 1 := by nlinarith
  have h8 : 0 ≤ (1 - lamLog (sOf ε M (κ y.m))) *
      ∑ z', (Γ.p y.z y.i y.j z').toReal * Γ.discValue (lamLog (sOf ε M (κ y.m))) z' :=
    mul_nonneg (by linarith) h4.1
  have h9 : (1 - lamLog (sOf ε M (κ y.m))) *
      ∑ z', (Γ.p y.z y.i y.j z').toReal * Γ.discValue (lamLog (sOf ε M (κ y.m))) z' ≤ 1 := by
    nlinarith
  rw [abs_le]; unfold Wf vS lamS; constructor <;> linarith
lemma indS_bd (y : Stage Z ℕ I J) : |indS κ y| ≤ 1 := by
  unfold indS; split_ifs <;> simp
lemma sT_bd (n : ℕ) (y : Stage Z ℕ I J) : |sT ε M κ n y| ≤ sOf ε M n := by
  have hp := s_pos hε0 hε1 hM (min (κ y.m) n)
  unfold sT; rw [abs_of_pos hp]
  exact s_min_le hε0 hε1 hM _ _
include hr in
lemma rS_bd (y : Stage Z ℕ I J) : |rS Γ y| ≤ 1 := by
  have := hr y.z y.i y.j
  rw [abs_le]; unfold rS; constructor <;> linarith
end
section
variable (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
  (hv01 : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z, 0 ≤ Γ.discValue lam z ∧ Γ.discValue lam z ≤ 1)
  {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hM : M0 ε ≤ M)
  (hV1 : ∀ (k : ℕ) (z : Z),
        |Γ.discValue (lamLog (sOf ε M k)) z - Γ.discValue (lamLog (sOf ε M (k + 1))) z| ≤
          ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2))
  (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ) (m₁ : ℕ)
  (hκ : ∀ k z, κ (enc k z) = k) (hκ1 : κ m₁ = 0)
  (hxh01 : ∀ z m a b, 0 ≤ xhat z m a b ∧ xhat z m a b ≤ 1)
  (hxhr : ∀ k z a b, xhat z (enc k z) a b = Γ.r z a b)
  (hxh1 : ∀ z a b, Γ.r z a b ≤ xhat z m₁ a b)
  (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J)
include hr hv01 hε0 hε1 hM hV1 hκ hκ1 hxh01 hxh1
lemma good_facts (c : ℕ) (cur : Stage Z ℕ I J) (hc : good Γ κ xhat m₁ c cur) :
    Γ.r cur.z cur.i cur.j ≤ xhat cur.z cur.m cur.i cur.j ∧
      (xhat cur.z cur.m cur.i cur.j = Γ.r cur.z cur.i cur.j ∨ κ cur.m = 0) := by
  rcases hc.2 with h | h
  · exact ⟨h.ge, Or.inl h⟩
  · rw [h]; exact ⟨hxh1 _ _ _, Or.inr hκ1⟩
lemma pointB (c : ℕ) (t : ℕ) (h : List (Stage Z ℕ I J)) (cur : Stage Z ℕ I J)
    (hc : good Γ κ xhat m₁ c cur) :
    Wf Γ ε M κ cur ≤ ∫ y, (Yf Γ ε M κ y - Yf Γ ε M κ cur - ε / 8 * lamS ε M κ cur)
      ∂(Γ.stepPMF (Γ.encUpdate ε M lamLog κ enc xhat) act τ t h cur).toMeasure := by
  obtain ⟨hxx, hg⟩ := good_facts Γ hr hv01 hε0 hε1 hM hV1 κ enc xhat m₁ hκ hκ1 hxh01 hxh1 c cur hc
  set C := Yf Γ ε M κ cur + ε / 8 * lamS ε M κ cur with hC
  have hCb : |C| ≤ 3 := by
    have h1 := abs_le.mp (Yf_bd Γ hv01 hε0 hε1 hM (κ := κ) cur)
    have h2 := abs_le.mp (lamS_bd hε0 hε1 hM (κ := κ) cur)
    rw [abs_le]; constructor <;> nlinarith
  have hstep := step_level Γ ε M lamLog κ enc xhat act τ hκ t h cur
    (fun z k' => (Γ.discValue (lamLog (sOf ε M k')) z - 1 / Real.log (sOf ε M k')) - C) 6
    (fun z k' => by
      have := vk_bd Γ hε0 hε1 hM k' z hv01
      have := phi_bd hε0 hε1 hM k'
      rw [abs_le] at *; constructor <;> linarith)
  have e : ∫ y, (Yf Γ ε M κ y - Yf Γ ε M κ cur - ε / 8 * lamS ε M κ cur)
      ∂(Γ.stepPMF (Γ.encUpdate ε M lamLog κ enc xhat) act τ t h cur).toMeasure =
      ∫ y, (fun z k' => (Γ.discValue (lamLog (sOf ε M k')) z - 1 / Real.log (sOf ε M k')) - C)
        y.z (κ y.m)
      ∂(Γ.stepPMF (Γ.encUpdate ε M lamLog κ enc xhat) act τ t h cur).toMeasure := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Yf, vS, lamS, hC]; ring
  rw [e, hstep]
  simp only [LE_sub_const]
  have hW : Wf Γ ε M κ cur = ∑ z', (Γ.p cur.z cur.i cur.j z').toReal *
      ((lamS ε M κ cur * Γ.r cur.z cur.i cur.j - vS Γ ε M κ cur) +
        (1 - lamS ε M κ cur) * Γ.discValue (lamLog (sOf ε M (κ cur.m))) z') := by
    rw [sum_affine]; unfold Wf lamS; ring
  rw [hW]
  refine Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have hB := B1_z hε0 hε1 hM (κ cur.m) (Γ.r cur.z cur.i cur.j) (xhat cur.z cur.m cur.i cur.j)
    (hr _ _ _).1 hxx (hxh01 _ _ _ _).2 hg (fun k' => Γ.discValue (lamLog (sOf ε M k')) z')
    (fun k' => vk_bd Γ hε0 hε1 hM k' z' hv01) (fun k' => hV1 k' z')
  simp only [hC, Yf, vS, lamS] at hB ⊢
  linarith
lemma pointA (n c : ℕ) (hcn : c + 1 ≤ n) (t : ℕ) (h : List (Stage Z ℕ I J)) (cur : Stage Z ℕ I J)
    (hc : good Γ κ xhat m₁ c cur) :
    -(9 * ε / 16) ≤ ∫ y, (rS Γ cur + sT ε M κ n cur + indS κ cur - vS Γ ε M κ y - sT ε M κ n y)
      ∂(Γ.stepPMF (Γ.encUpdate ε M lamLog κ enc xhat) act τ t h cur).toMeasure := by
  obtain ⟨hxx, hg⟩ := good_facts Γ hr hv01 hε0 hε1 hM hV1 κ enc xhat m₁ hκ hκ1 hxh01 hxh1 c cur hc
  set c0 := rS Γ cur + sT ε M κ n cur + indS κ cur with hc0
  have hc0b : |c0| ≤ 2 + sOf ε M n := by
    have := rS_bd Γ hr hε0 hε1 hM cur
    have := sT_bd hε0 hε1 hM (κ := κ) n cur
    have := indS_bd hε0 hε1 hM (κ := κ) cur
    rw [abs_le] at *; constructor <;> linarith
  have hstep := step_level Γ ε M lamLog κ enc xhat act τ hκ t h cur
    (fun z k' => c0 - Γ.discValue (lamLog (sOf ε M k')) z - sOf ε M (min k' n))
    (3 + 2 * sOf ε M n)
    (fun z k' => by
      have := vk_bd Γ hε0 hε1 hM k' z hv01
      have h2 := s_min_le hε0 hε1 hM k' n
      have h3 := s_pos hε0 hε1 hM (min k' n)
      rw [abs_le] at *; constructor <;> linarith)
  have e : ∫ y, (c0 - vS Γ ε M κ y - sT ε M κ n y)
      ∂(Γ.stepPMF (Γ.encUpdate ε M lamLog κ enc xhat) act τ t h cur).toMeasure =
      ∫ y, (fun z k' => c0 - Γ.discValue (lamLog (sOf ε M k')) z - sOf ε M (min k' n))
        y.z (κ y.m)
      ∂(Γ.stepPMF (Γ.encUpdate ε M lamLog κ enc xhat) act τ t h cur).toMeasure := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [vS, lamS, sT]
  rw [e, hstep]
  have hkn : κ cur.m + 1 ≤ n := by have := hc.1; omega
  calc -(9 * ε / 16) = ∑ z', (Γ.p cur.z cur.i cur.j z').toReal * (-(9 * ε / 16)) := by
        rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      exact A_z hε0 hε1 hM (κ cur.m) n hkn (Γ.r cur.z cur.i cur.j) (xhat cur.z cur.m cur.i cur.j)
        (hr _ _ _).1 hxx (hxh01 _ _ _ _).2 hg (fun k' => Γ.discValue (lamLog (sOf ε M k')) z')
        (fun k' => vk_bd Γ hε0 hε1 hM k' z' hv01) (fun k' => hV1 k' z') c0
        (by rw [hc0]; simp only [rS, sT, indS, min_eq_left (show κ cur.m ≤ n by omega)])
end
end GA
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GA
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]
lemma sum_Icc_range (n : ℕ) (f : ℕ → ℝ) : ∑ i ∈ Icc 1 n, f i = ∑ c ∈ range n, f (c + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
lemma int_avg (P : Measure (Play Z ℕ I J)) (n : ℕ) (G : Play Z ℕ I J → ℕ → ℝ)
    (hG : ∀ i, Integrable (fun ω => G ω i) P) :
    ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, G ω i ∂P =
      (1 / (n : ℝ)) * ∑ c ∈ range n, ∫ ω, G ω (c + 1) ∂P := by
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hG i), sum_Icc_range]
section
variable (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
  (hv01 : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z, 0 ≤ Γ.discValue lam z ∧ Γ.discValue lam z ≤ 1)
  {ε M : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (hM : M0 ε ≤ M)
  (hV1 : ∀ (k : ℕ) (z : Z),
        |Γ.discValue (lamLog (sOf ε M k)) z - Γ.discValue (lamLog (sOf ε M (k + 1))) z| ≤
          ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2))
  (x : ℝ → Z → PMF I)
  (hx : ∀ lam : ℝ, 0 < lam → lam < 1 → Γ.IsDiscOptimalStationary lam (x lam))
  (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ) (m₁ : ℕ)
  (hκ : ∀ k z, κ (enc k z) = k) (hκ1 : κ m₁ = 0)
  (hxh01 : ∀ z m a b, 0 ≤ xhat z m a b ∧ xhat z m a b ≤ 1)
  (hxhr : ∀ k z a b, xhat z (enc k z) a b = Γ.r z a b)
  (hxh1 : ∀ z a b, Γ.r z a b ≤ xhat z m₁ a b)
  (τ : P2Strategy Z ℕ I J) (z₁ : Z)
include hκ hκ1 hxhr in
lemma ae_good (c : ℕ) :
    ∀ᵐ ω ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
      (StochasticGame.encAct ε M lamLog κ x) τ z₁), good Γ κ xhat m₁ c (ω c) := by
  induction c with
  | zero =>
    refine ae_good_zero Γ m₁ _ _ τ z₁ _ fun y hy => ?_
    have := support_init (StochasticGame.encAct ε M lamLog κ x) τ m₁ z₁ y hy
    refine ⟨by rw [this.1, hκ1], Or.inr this.1⟩
  | succ c ih =>
    refine ae_good_succ Γ m₁ _ _ τ z₁ c _ _ ih fun h cur hc y hy => ?_
    obtain ⟨k', hk', hm⟩ := support_step Γ ε M lamLog κ enc xhat _ τ (c + 1) h cur y hy
    refine ⟨?_, Or.inl ?_⟩
    · rw [hm, hκ]; have := hc.1; omega
    · rw [hm]; exact hxhr _ _ _ _
include hr hv01 hε0 hε1 hM hV1 hx hκ hκ1 hxh01 hxhr hxh1 in
lemma stepB (c : ℕ) :
    ∫ ω, Yf Γ ε M κ (ω c) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁) +
      ε / 8 * ∫ ω, lamS ε M κ (ω c) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁) ≤
    ∫ ω, Yf Γ ε M κ (ω (c + 1)) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁) := by
  set upd := Γ.encUpdate ε M lamLog κ enc xhat
  set act := StochasticGame.encAct ε M lamLog κ x
  have hFb : ∀ cur y : Stage Z ℕ I J,
      |Yf Γ ε M κ y - Yf Γ ε M κ cur - ε / 8 * lamS ε M κ cur| ≤ 5 := by
    intro cur y
    have h1 := abs_le.mp (Yf_bd Γ hv01 hε0 hε1 hM (κ := κ) y)
    have h2 := abs_le.mp (Yf_bd Γ hv01 hε0 hε1 hM (κ := κ) cur)
    have h3 := abs_le.mp (lamS_bd hε0 hε1 hM (κ := κ) cur)
    rw [abs_le]; constructor <;> nlinarith
  have ht := tower_ge Γ m₁ upd act τ z₁ c
    (fun cur y => Yf Γ ε M κ y - Yf Γ ε M κ cur - ε / 8 * lamS ε M κ cur) 5 hFb
    (Wf Γ ε M κ) 3 (Wf_bd Γ hr hv01 hε0 hε1 hM) (good Γ κ xhat m₁ c)
    (ae_good Γ x κ enc xhat m₁ hκ hκ1 hxhr τ z₁ c)
    (fun h cur hc => pointB Γ hr hv01 hε0 hε1 hM hV1 κ enc xhat m₁ hκ hκ1 hxh01 hxh1 act τ c
      (c + 1) h cur hc)
  have hh := half_ge Γ m₁ upd act τ z₁ c (Wf Γ ε M κ) 3 (Wf_bd Γ hr hv01 hε0 hε1 hM)
    (fun t z m μ => by
      set lam := lamLog (sOf ε M (κ m)) with hlam
      have hl0 : 0 < lam := lam_pos hε0 hε1 hM _
      have hl1 : lam < 1 := lam_lt_one hε0 hε1 hM _
      have hW : ∀ a b, Wf Γ ε M κ (Stage.mk z m a b) =
          Γ.localGame lam (Γ.discValue lam) z a b - Γ.discValue lam z := by
        intro a b
        simp only [Wf, lamS, vS, StochasticGame.localGame, Matrix.of_apply, Stage.mk, Stage.z,
          Stage.m, Stage.i, Stage.j, hlam]
      have hact : ∀ a, act t z m a = x lam z a := fun a => rfl
      simp_rw [hW, hact, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_nonneg fun b _ => ?_
      have e : ∑ a, (x lam z a).toReal * ((μ b).toReal *
          (Γ.localGame lam (Γ.discValue lam) z a b - Γ.discValue lam z)) =
          (μ b).toReal * ((∑ a, (x lam z a).toReal * Γ.localGame lam (Γ.discValue lam) z a b) -
            Γ.discValue lam z) := by
        have hs := sum_pmf_toReal (x lam z)
        calc ∑ a, (x lam z a).toReal * ((μ b).toReal *
              (Γ.localGame lam (Γ.discValue lam) z a b - Γ.discValue lam z))
            = (μ b).toReal * (∑ a, (x lam z a).toReal * Γ.localGame lam (Γ.discValue lam) z a b) -
                (μ b).toReal * Γ.discValue lam z * ∑ a, (x lam z a).toReal := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun a _ => by ring
          _ = _ := by rw [hs]; ring
      rw [e]
      exact mul_nonneg ENNReal.toReal_nonneg (by linarith [hx lam hl0 hl1 z b]))
  have hi1 := integrable_stage Γ m₁ upd act τ z₁ (c + 1) (Yf Γ ε M κ) 2
    (Yf_bd Γ hv01 hε0 hε1 hM)
  have hi2 := integrable_stage Γ m₁ upd act τ z₁ c (Yf Γ ε M κ) 2 (Yf_bd Γ hv01 hε0 hε1 hM)
  have hi3 := integrable_stage Γ m₁ upd act τ z₁ c (lamS ε M κ) 1 (lamS_bd hε0 hε1 hM)
  have e : ∫ ω, (fun cur y => Yf Γ ε M κ y - Yf Γ ε M κ cur - ε / 8 * lamS ε M κ cur) (ω c)
      (ω (c + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      ∫ ω, Yf Γ ε M κ (ω (c + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁) -
        ∫ ω, Yf Γ ε M κ (ω c) ∂(Γ.playMeasure m₁ upd act τ z₁) -
        ε / 8 * ∫ ω, lamS ε M κ (ω c) ∂(Γ.playMeasure m₁ upd act τ z₁) := by
    show ∫ ω, (Yf Γ ε M κ (ω (c + 1)) - Yf Γ ε M κ (ω c) - ε / 8 * lamS ε M κ (ω c))
      ∂(Γ.playMeasure m₁ upd act τ z₁) = _
    rw [integral_sub, integral_sub hi1 hi2, integral_const_mul]
    · exact hi1.sub hi2
    · exact hi3.const_mul _
  linarith
include hr hv01 hε0 hε1 hM hV1 hx hκ hκ1 hxh01 hxhr hxh1 in
lemma chainB (n : ℕ) :
    ∫ ω, Yf Γ ε M κ (ω 0) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁) +
      ε / 8 * ∑ c ∈ range n, ∫ ω, lamS ε M κ (ω c) ∂(Γ.playMeasure m₁
        (Γ.encUpdate ε M lamLog κ enc xhat) (StochasticGame.encAct ε M lamLog κ x) τ z₁) ≤
    ∫ ω, Yf Γ ε M κ (ω n) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := stepB Γ hr hv01 hε0 hε1 hM hV1 x hx κ enc xhat m₁ hκ hκ1 hxh01 hxhr hxh1 τ z₁ n
    rw [Finset.sum_range_succ, mul_add]
    linarith
include hr hv01 hε0 hε1 hM hV1 hκ hκ1 hxh01 hxhr hxh1 in
lemma stepA (n c : ℕ) (hcn : c + 1 ≤ n) :
    -(9 * ε / 16) ≤
      (∫ ω, rS Γ (ω c) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁)) +
      (∫ ω, sT ε M κ n (ω c) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁)) +
      (∫ ω, indS κ (ω c) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁)) -
      (∫ ω, vS Γ ε M κ (ω (c + 1)) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁)) -
      (∫ ω, sT ε M κ n (ω (c + 1)) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
        (StochasticGame.encAct ε M lamLog κ x) τ z₁)) := by
  set upd := Γ.encUpdate ε M lamLog κ enc xhat
  set act := StochasticGame.encAct ε M lamLog κ x
  have hFb : ∀ cur y : Stage Z ℕ I J,
      |rS Γ cur + sT ε M κ n cur + indS κ cur - vS Γ ε M κ y - sT ε M κ n y| ≤
        3 + 2 * sOf ε M n := by
    intro cur y
    have h1 := abs_le.mp (rS_bd Γ hr hε0 hε1 hM cur)
    have h2 := abs_le.mp (sT_bd hε0 hε1 hM (κ := κ) n cur)
    have h3 := abs_le.mp (indS_bd hε0 hε1 hM (κ := κ) cur)
    have h4 := abs_le.mp (vS_bd Γ hv01 hε0 hε1 hM (κ := κ) y)
    have h5 := abs_le.mp (sT_bd hε0 hε1 hM (κ := κ) n y)
    rw [abs_le]; constructor <;> linarith
  have ht := tower_ge Γ m₁ upd act τ z₁ c
    (fun cur y => rS Γ cur + sT ε M κ n cur + indS κ cur - vS Γ ε M κ y - sT ε M κ n y)
    (3 + 2 * sOf ε M n) hFb
    (fun _ => -(9 * ε / 16)) 1 (fun _ => by rw [abs_le]; constructor <;> linarith)
    (good Γ κ xhat m₁ c) (ae_good Γ x κ enc xhat m₁ hκ hκ1 hxhr τ z₁ c)
    (fun h cur hc => pointA Γ hr hv01 hε0 hε1 hM hV1 κ enc xhat m₁ hκ hκ1 hxh01 hxh1 act τ n c
      hcn (c + 1) h cur hc)
  have ia := integrable_stage Γ m₁ upd act τ z₁ c (rS Γ) 1 (rS_bd Γ hr hε0 hε1 hM)
  have ib := integrable_stage Γ m₁ upd act τ z₁ c (sT ε M κ n) _ (sT_bd hε0 hε1 hM n)
  have ic := integrable_stage Γ m₁ upd act τ z₁ c (indS κ) 1 (indS_bd hε0 hε1 hM)
  have id := integrable_stage Γ m₁ upd act τ z₁ (c + 1) (vS Γ ε M κ) 1
    (vS_bd Γ hv01 hε0 hε1 hM)
  have ie := integrable_stage Γ m₁ upd act τ z₁ (c + 1) (sT ε M κ n) _ (sT_bd hε0 hε1 hM n)
  simp only [integral_const, probReal_univ, one_smul] at ht
  have e : ∫ ω, (fun cur y => rS Γ cur + sT ε M κ n cur + indS κ cur - vS Γ ε M κ y -
      sT ε M κ n y) (ω c) (ω (c + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      (∫ ω, rS Γ (ω c) ∂(Γ.playMeasure m₁ upd act τ z₁)) +
      (∫ ω, sT ε M κ n (ω c) ∂(Γ.playMeasure m₁ upd act τ z₁)) +
      (∫ ω, indS κ (ω c) ∂(Γ.playMeasure m₁ upd act τ z₁)) -
      (∫ ω, vS Γ ε M κ (ω (c + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁)) -
      (∫ ω, sT ε M κ n (ω (c + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁)) := by
    show ∫ ω, (rS Γ (ω c) + sT ε M κ n (ω c) + indS κ (ω c) - vS Γ ε M κ (ω (c + 1)) -
      sT ε M κ n (ω (c + 1))) ∂(Γ.playMeasure m₁ upd act τ z₁) = _
    have iab : Integrable (fun ω : Play Z ℕ I J => rS Γ (ω c) + sT ε M κ n (ω c))
        (Γ.playMeasure m₁ upd act τ z₁) := ia.add ib
    have iabc : Integrable (fun ω : Play Z ℕ I J => rS Γ (ω c) + sT ε M κ n (ω c) + indS κ (ω c))
        (Γ.playMeasure m₁ upd act τ z₁) := iab.add ic
    have iabcd : Integrable (fun ω : Play Z ℕ I J => rS Γ (ω c) + sT ε M κ n (ω c) + indS κ (ω c) -
        vS Γ ε M κ (ω (c + 1))) (Γ.playMeasure m₁ upd act τ z₁) := iabc.sub id
    rw [integral_sub iabcd ie, integral_sub iabc id, integral_add iab ic, integral_add ia ib]
  rw [e] at ht
  exact ht
end
lemma int_zero_const (Γ : StochasticGame Z I J) (m₁ : ℕ)
    (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ) (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J)
    (z₁ : Z) (G : Stage Z ℕ I J → ℝ) (C0 B : ℝ) (hG : ∀ y, |G y| ≤ B)
    (h : ∀ a b, G (Stage.mk z₁ m₁ a b) = C0) :
    ∫ ω, G (ω 0) ∂(Γ.playMeasure m₁ upd act τ z₁) = C0 := by
  rw [Infra.integral_coord_zero Γ m₁ upd act τ z₁ G B hG, Infra.integral_initPMF m₁ act τ z₁ G B hG]
  simp_rw [h, ← Finset.sum_mul, sum_pmf_toReal, one_mul]
end GA
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset StochGameMemory StochGameMemory.GA
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (hv01 : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z, 0 ≤ Γ.discValue lam z ∧ Γ.discValue lam z ≤ 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
      (∀ (k : ℕ) (z : Z),
        |Γ.discValue (lamLog (sOf ε M k)) z - Γ.discValue (lamLog (sOf ε M (k + 1))) z| ≤
          ε * (gammaEps ε - 1) / (32 * Real.log (sOf ε M (k + 1)) ^ 2)) →
      ∀ V : Z → ℝ, (∀ z, 0 ≤ V z) →
      (∀ z, V z - ε / 8 ≤ Γ.discValue (lamLog M) z - 1 / Real.log M) →
      ∀ x : ℝ → Z → PMF I, (∀ lam : ℝ, 0 < lam → lam < 1 → Γ.IsDiscOptimalStationary lam (x lam)) →
      ∀ (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ) (m₁ : ℕ),
      (∀ k z, κ (enc k z) = k) → κ m₁ = 0 →
      (∀ z m a b, 0 ≤ xhat z m a b ∧ xhat z m a b ≤ 1) →
      (∀ k z a b, xhat z (enc k z) a b = Γ.r z a b) →
      (∀ z a b, Γ.r z a b ≤ xhat z m₁ a b) →
      ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z) (P : Measure (Play Z ℕ I J)),
      P = Γ.playMeasure m₁ (Γ.encUpdate ε M lamLog κ enc xhat)
            (StochasticGame.encAct ε M lamLog κ x) τ z₁ →
      ∀ n : ℕ, 1 ≤ n →
        V z₁ - ε / 8 ≤
            ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
              Γ.discValue (lamLog (sOf ε M (κ (memAt ω (i + 1))))) (stateAt ω (i + 1)) ∂P ∧
        ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, (if κ (memAt ω i) = 0 then (1 : ℝ) else 0) ∂P ≤
            9 / (n * ε * lamLog M) ∧
        (∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
              Γ.discValue (lamLog (sOf ε M (κ (memAt ω (i + 1))))) (stateAt ω (i + 1)) ∂P)
            - 9 * ε / 16
            - ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, (if κ (memAt ω i) = 0 then (1 : ℝ) else 0) ∂P
          ≤ gammaN Γ P n := by
  refine ⟨M0 ε, lt_of_lt_of_le (Real.exp_pos 9) (le_max_left _ _), ?_⟩
  intro M hM hV1 V hV0 hVz x hx κ enc xhat m₁ hκ hκ1 hxh01 hxhr hxh1 τ z₁ P hP n hn
  have hs0 : sOf ε M 0 = M := by simp [sOf]
  have hlamM : 0 < lamLog M := by
    have := lam_pos hε0 hε1 hM 0; rwa [hs0] at this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set EY : ℕ → ℝ := fun c => ∫ ω, Yf Γ ε M κ (ω c) ∂P with hEY
  set EL : ℕ → ℝ := fun c => ∫ ω, lamS ε M κ (ω c) ∂P with hEL
  set EV : ℕ → ℝ := fun c => ∫ ω, vS Γ ε M κ (ω c) ∂P with hEV
  set EI : ℕ → ℝ := fun c => ∫ ω, indS κ (ω c) ∂P with hEI
  set ER : ℕ → ℝ := fun c => ∫ ω, rS Γ (ω c) ∂P with hER
  set ES : ℕ → ℝ := fun c => ∫ ω, sT ε M κ n (ω c) ∂P with hES
  have hprob : IsProbabilityMeasure P := by rw [hP]; infer_instance
  have hint : ∀ (c : ℕ) (G : Stage Z ℕ I J → ℝ) (C : ℝ), (∀ y, |G y| ≤ C) →
      Integrable (fun ω : Play Z ℕ I J => G (ω c)) P := by
    intro c G C hG; rw [hP]; exact integrable_stage Γ m₁ _ _ τ z₁ c G C hG
  have hchain : ∀ k, EY 0 + ε / 8 * ∑ c ∈ range k, EL c ≤ EY k := by
    intro k; simp only [hEY, hEL, hP]
    exact chainB Γ hr hv01 hε0 hε1 hM hV1 x hx κ enc xhat m₁ hκ hκ1 hxh01 hxhr hxh1 τ z₁ k
  have hEY0 : EY 0 = Γ.discValue (lamLog M) z₁ - 1 / Real.log M := by
    simp only [hEY, hP]
    refine int_zero_const Γ m₁ _ _ τ z₁ (Yf Γ ε M κ) _ 2 (Yf_bd Γ hv01 hε0 hε1 hM) fun a b => ?_
    simp only [Yf, vS, lamS, Stage.mk, Stage.m, Stage.z, hκ1, hs0]
  have hEY0' : V z₁ - ε / 8 ≤ EY 0 := by rw [hEY0]; exact hVz z₁
  have hEL0 : ∀ c, 0 ≤ EL c := fun c =>
    integral_nonneg fun ω => (lam_pos hε0 hε1 hM _).le
  have hEVY : ∀ c, EY c ≤ EV c := fun c =>
    integral_mono (hint c _ 2 (Yf_bd Γ hv01 hε0 hε1 hM)) (hint c _ 1 (vS_bd Γ hv01 hε0 hε1 hM))
      fun ω => by
        simp only [Yf]
        linarith [(phi_bd hε0 hε1 hM (κ (ω c).m)).1]
  have hEY1 : ∀ c, EY c ≤ 1 := fun c => by
    have : EY c ≤ ∫ _ω, (1 : ℝ) ∂P :=
      integral_mono (hint c _ 2 (Yf_bd Γ hv01 hε0 hε1 hM)) (integrable_const _) fun ω => by
        simp only [Yf, vS, lamS]
        linarith [(phi_bd hε0 hε1 hM (κ (ω c).m)).1,
          (vk_bd Γ hε0 hε1 hM (κ (ω c).m) (ω c).z hv01).2]
    simpa using this
  have hEIL : ∀ c, lamLog M * EI c ≤ EL c := fun c => by
    simp only [hEI, hEL]
    rw [← integral_const_mul]
    refine integral_mono ((hint c _ 1 (indS_bd hε0 hε1 hM)).const_mul _)
      (hint c _ 1 (lamS_bd hε0 hε1 hM)) fun ω => ?_
    simp only [indS, lamS]
    split_ifs with h
    · rw [h, hs0]; ring_nf; rfl
    · simp only [mul_zero]; exact (lam_pos hε0 hε1 hM _).le
  have hA : ∀ c ∈ range n, -(9 * ε / 16) ≤ ER c + ES c + EI c - EV (c + 1) - ES (c + 1) := by
    intro c hc
    simp only [hER, hES, hEI, hEV, hP]
    exact stepA Γ hr hv01 hε0 hε1 hM hV1 x κ enc xhat m₁ hκ hκ1 hxh01 hxhr hxh1 τ z₁ n c
      (by simp at hc; omega)
  have hES0 : ES 0 = M := by
    simp only [hES, hP]
    refine int_zero_const Γ m₁ _ _ τ z₁ (sT ε M κ n) _ _ (sT_bd hε0 hε1 hM n) fun a b => ?_
    simp only [sT, Stage.mk, Stage.m, hκ1, Nat.zero_min, hs0]
  have hESn : M ≤ ES n := by
    have : ∫ _ω, M ∂P ≤ ES n :=
      integral_mono (integrable_const _) (hint n _ _ (sT_bd hε0 hε1 hM n))
        fun ω => s_ge hε0 hε1 hM _
    simpa using this
  have c1 : ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n,
      Γ.discValue (lamLog (sOf ε M (κ (memAt ω (i + 1))))) (stateAt ω (i + 1)) ∂P =
      (1 / (n : ℝ)) * ∑ c ∈ range n, EV (c + 1) := by
    rw [int_avg P n _ (fun i => (hint i (vS Γ ε M κ) 1 (vS_bd Γ hv01 hε0 hε1 hM (κ := κ))).congr
      (ae_of_all _ fun ω => by simp only [memAt, stateAt, vS, lamS, Nat.add_sub_cancel]))]
    congr 1
  have c2 : ∫ ω, (1 / (n : ℝ)) * ∑ i ∈ Icc 1 n, (if κ (memAt ω i) = 0 then (1 : ℝ) else 0) ∂P =
      (1 / (n : ℝ)) * ∑ c ∈ range n, EI c := by
    rw [int_avg P n (fun ω i => if κ (memAt ω i) = 0 then (1 : ℝ) else 0) (fun i => hint (i - 1)
      (fun y : Stage Z ℕ I J => if κ y.m = 0 then (1 : ℝ) else 0) 1
      (fun y => by split_ifs <;> simp))]
    congr 1
  have c3 : gammaN Γ P n = (1 / (n : ℝ)) * ∑ c ∈ range n, ER c := by
    unfold gammaN avgPayoff
    rw [int_avg P n _ (fun i => (hint (i - 1) (rS Γ) 1 (rS_bd Γ hr hε0 hε1 hM)).congr
      (ae_of_all _ fun ω => by simp only [stagePayoff, rS]))]
    congr 1
  rw [c1, c2, c3]
  have hSL : ε / 8 * ∑ c ∈ range n, EL c ≤ 1 + ε / 8 := by
    have := hchain n; have := hEY1 n; have := hV0 z₁; linarith
  refine ⟨?_, ?_, ?_⟩
  · 
    have hsum : ∑ c ∈ range n, (V z₁ - ε / 8) ≤ ∑ c ∈ range n, EV (c + 1) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have h1 := hchain (c + 1)
      have h2 : 0 ≤ ε / 8 * ∑ c ∈ range (c + 1), EL c :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun c _ => hEL0 c)
      linarith [hEVY (c + 1)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    calc V z₁ - ε / 8 = 1 / (n : ℝ) * ((n : ℝ) * (V z₁ - ε / 8)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)
  · 
    have hLI : lamLog M * ∑ c ∈ range n, EI c ≤ ∑ c ∈ range n, EL c := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun c _ => hEIL c
    have hSI : ∑ c ∈ range n, EI c ≤ 9 / (ε * lamLog M) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 := mul_le_mul_of_nonneg_left hLI hε0.le
      nlinarith
    calc 1 / (n : ℝ) * ∑ c ∈ range n, EI c ≤ 1 / (n : ℝ) * (9 / (ε * lamLog M)) :=
          mul_le_mul_of_nonneg_left hSI (by positivity)
      _ = 9 / (n * ε * lamLog M) := by field_simp
  · 
    have hsum := Finset.sum_le_sum hA
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hsplit : ∑ c ∈ range n, (ER c + ES c + EI c - EV (c + 1) - ES (c + 1)) =
        ∑ c ∈ range n, ER c + ∑ c ∈ range n, EI c - ∑ c ∈ range n, EV (c + 1) +
          ∑ c ∈ range n, (ES c - ES (c + 1)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hsplit, Finset.sum_range_sub'] at hsum
    have hkey : -(9 * ε / 16) * n ≤
        ∑ c ∈ range n, ER c - ∑ c ∈ range n, EV (c + 1) + ∑ c ∈ range n, EI c := by
      linarith
    have := mul_le_mul_of_nonneg_left hkey (show 0 ≤ 1 / (n : ℝ) by positivity)
    have e : 1 / (n : ℝ) * (-(9 * ε / 16) * n) = -(9 * ε / 16) := by field_simp
    rw [e, mul_add, mul_sub] at this
    linarith
