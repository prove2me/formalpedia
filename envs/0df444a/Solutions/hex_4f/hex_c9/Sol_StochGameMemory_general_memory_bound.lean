-- Prove2me | solution 1 for StochGameMemory.general_memory_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:30:56.434399+00:00
-- url     : https://prove2.me/submissions/5488aeb4-8a63-403e-948a-aec874986ffc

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
namespace GMPf
theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top p a)]
  have : ∑ a, p a = 1 := by rw [← tsum_fintype (L := .unconditional _)]; exact PMF.tsum_coe p
  rw [this]; simp
theorem pmf_sum_mul_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ a, (p a).toReal * c = c := by
  rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
theorem gammaEps_gt_one {ε : ℝ} (hε : 0 < ε) : 1 < gammaEps ε := by
  unfold gammaEps; linarith
theorem sOf_nonneg {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (k : ℕ) : 0 ≤ sOf ε M k := by
  unfold sOf; have := gammaEps_gt_one hε; positivity
theorem sOf_mono {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) {k k' : ℕ} (h : k ≤ k') :
    sOf ε M k ≤ sOf ε M k' := by
  unfold sOf
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (gammaEps_gt_one hε).le h) hM.le
theorem coin_integral (q : NNReal) (hq : q ≤ 1) (g : Bool → ℝ) :
    ∫ b, g b ∂(coin q hq).toMeasure = (q : ℝ) * g true + (1 - (q : ℝ)) * g false := by
  rw [PMF.integral_eq_sum]
  simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
    Finset.sum_insert, Finset.sum_singleton, smul_eq_mul, coin, PMF.ofFintype_apply, if_true]
  have : ((1 : ENNReal) - (q : ENNReal)).toReal = 1 - (q : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast hq) ENNReal.one_ne_top]; simp
  simp [this]
theorem clipProb_le {u : ℝ} (hu : 0 ≤ u) : ((clipProb u : NNReal) : ℝ) ≤ u := by
  show max 0 (min 1 u) ≤ u
  exact max_le hu (min_le_right _ _)
theorem clipProb_nonneg' (u : ℝ) : 0 ≤ ((clipProb u : NNReal) : ℝ) := (clipProb u).2
theorem clipProb_le_one' (u : ℝ) : ((clipProb u : NNReal) : ℝ) ≤ 1 := by
  exact_mod_cast clipProb_le_one u
theorem integral_map_pmf {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [Countable α] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (p : PMF α) (f : α → β) (g : β → ℝ) :
    ∫ y, g y ∂(p.map f).toMeasure = ∫ x, g (f x) ∂p.toMeasure := by
  have h := PMF.toMeasure_map p (f := f) (measurable_of_countable f)
  rw [← h]
  rw [integral_map (measurable_of_countable f).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable]
theorem levelLaw_integral_le {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (k N : ℕ) (d : ℝ)
    (hd : d ≤ 2) :
    ∫ k', sOf ε M (min k' N) ∂(levelLaw ε M k d).toMeasure ≤ sOf ε M (min k N) + 2 := by
  have hγ := gammaEps_gt_one hε
  unfold levelLaw
  split_ifs with h1 h2
  · rw [integral_map_pmf, coin_integral]
    simp only [if_true, Bool.false_eq_true, if_false]
    set q : ℝ := ((clipProb (upFormula ε M k d) : NNReal) : ℝ)
    have hq0 : 0 ≤ q := clipProb_nonneg' _
    have hup : 0 ≤ upFormula ε M k d := by
      unfold upFormula; rw [if_pos h1]
      have : 0 < sOf ε M k * (gammaEps ε - 1) := by
        unfold sOf; have := sub_pos.2 hγ; positivity
      positivity
    have hqle : q ≤ upFormula ε M k d := clipProb_le hup
    have key : q * (sOf ε M (min (k + 1) N) - sOf ε M (min k N)) ≤ 2 := by
      rcases lt_or_ge k N with hk | hk
      · rw [min_eq_left (by omega : k + 1 ≤ N), min_eq_left hk.le]
        have hs : sOf ε M (k + 1) - sOf ε M k = sOf ε M k * (gammaEps ε - 1) := by
          unfold sOf; ring
        rw [hs]
        have hpos : 0 < sOf ε M k * (gammaEps ε - 1) := by
          unfold sOf; have := sub_pos.2 hγ; positivity
        calc q * (sOf ε M k * (gammaEps ε - 1))
            ≤ upFormula ε M k d * (sOf ε M k * (gammaEps ε - 1)) :=
              mul_le_mul_of_nonneg_right hqle hpos.le
          _ = d := by unfold upFormula; rw [if_pos h1]; field_simp; exact div_self hpos.ne'
          _ ≤ 2 := hd
      · rw [min_eq_right (by omega : N ≤ k + 1), min_eq_right hk]; simp
    nlinarith
  · rw [integral_map_pmf, coin_integral]
    simp only [if_true, Bool.false_eq_true, if_false]
    set q : ℝ := ((clipProb (downFormula ε M k d) : NNReal) : ℝ)
    have hq0 : 0 ≤ q := clipProb_nonneg' _
    have hmono : sOf ε M (min (k - 1) N) ≤ sOf ε M (min k N) :=
      sOf_mono hε hM (min_le_min_right _ (Nat.sub_le k 1))
    nlinarith
  · rw [PMF.toMeasure_pure, integral_dirac]; linarith
end GMPf
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace GMPf
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]
noncomputable def trunc (ε M : ℝ) (κ : ℕ → ℕ) (N : ℕ) (y : Stage Z ℕ I J) : ℝ :=
  sOf ε M (min (κ y.m) N)
theorem trunc_nonneg {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (κ : ℕ → ℕ) (N : ℕ)
    (y : Stage Z ℕ I J) : 0 ≤ trunc ε M κ N y := sOf_nonneg hε hM _
theorem trunc_abs_le {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (κ : ℕ → ℕ) (N : ℕ)
    (y : Stage Z ℕ I J) : |trunc ε M κ N y| ≤ sOf ε M N := by
  rw [abs_of_nonneg (trunc_nonneg hε hM κ N y)]
  exact sOf_mono hε hM (min_le_right _ _)
theorem step_le (Γ : StochasticGame Z I J) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) (lamf : ℝ → ℝ)
    (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ)
    (hκ : ∀ k z, κ (enc k z) = k)
    (hdrift : ∀ z m a b z', xhat z m a b - Γ.discValue (lamf (sOf ε M (κ m))) z' + ε / 2 ≤ 2)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (t : ℕ) (h : List (Stage Z ℕ I J))
    (cur : Stage Z ℕ I J) (N : ℕ) :
    ∫ y, trunc ε M κ N y ∂(Γ.stepPMF (Γ.encUpdate ε M lamf κ enc xhat) act τ t h cur).toMeasure
      ≤ trunc ε M κ N cur + 2 := by
  rw [Infra.integral_stepPMF Γ _ act τ t h cur _ _ (trunc_abs_le hε hM κ N)]
  have hin : ∀ z' (m' : ℕ), ∑ a, (act (t + 1) z' m' a).toReal *
      ∑ b, (τ (h, z', m') b).toReal * trunc ε M κ N (Stage.mk z' m' a b) = sOf ε M (min (κ m') N) := by
    intro z' m'
    have : ∀ a : I, ∑ b, (τ (h, z', m') b).toReal * trunc ε M κ N (Stage.mk z' m' a b) =
        sOf ε M (min (κ m') N) := fun a => by
      show ∑ b, ((τ (h, z', m')) b).toReal * sOf ε M (min (κ m') N) = _
      exact pmf_sum_mul_const _ _
    simp only [this]; exact pmf_sum_mul_const _ _
  simp only [hin]
  have hz : ∀ z', ∑' m', ((Γ.encUpdate ε M lamf κ enc xhat) t cur.z cur.m cur.i cur.j z' m').toReal *
      sOf ε M (min (κ m') N) ≤ trunc ε M κ N cur + 2 := by
    intro z'
    set p := (Γ.encUpdate ε M lamf κ enc xhat) t cur.z cur.m cur.i cur.j z'
    have hint : Integrable (fun m' : ℕ => sOf ε M (min (κ m') N)) p.toMeasure := by
      refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (sOf ε M N)
        (ae_of_all _ fun m' => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sOf_nonneg hε hM _)]
      exact sOf_mono hε hM (min_le_right _ _)
    have e1 := PMF.integral_eq_tsum p (fun m' : ℕ => sOf ε M (min (κ m') N)) hint
    simp only [smul_eq_mul] at e1
    rw [← e1]
    show ∫ m', sOf ε M (min (κ m') N) ∂((levelLaw ε M (κ cur.m) _).map fun k' => enc k' z').toMeasure
      ≤ _
    rw [integral_map_pmf]
    simp only [hκ]
    exact levelLaw_integral_le hε hM _ N _ (hdrift _ _ _ _ _)
  calc ∑ z', (Γ.p cur.z cur.i cur.j z').toReal * ∑' m',
        ((Γ.encUpdate ε M lamf κ enc xhat) t cur.z cur.m cur.i cur.j z' m').toReal *
          sOf ε M (min (κ m') N)
      ≤ ∑ z', (Γ.p cur.z cur.i cur.j z').toReal * (trunc ε M κ N cur + 2) :=
        Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (hz z') ENNReal.toReal_nonneg
    _ = trunc ε M κ N cur + 2 := pmf_sum_mul_const _ _
theorem integrable_coord (P : Measure (Play Z ℕ I J)) [IsFiniteMeasure P] (j : ℕ)
    (g : Stage Z ℕ I J → ℝ) (C : ℝ) (hg : ∀ y, |g y| ≤ C) :
    Integrable (fun ω : Play Z ℕ I J => g (ω j)) P := by
  have := Infra.integrable_prefix P j (fun p => g (p ⟨j, Finset.mem_Iic.mpr le_rfl⟩)) C
    (fun p => hg _)
  exact this
theorem expect_trunc_le (Γ : StochasticGame Z I J) {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M)
    (lamf : ℝ → ℝ) (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ)
    (hκ : ∀ k z, κ (enc k z) = k)
    (hdrift : ∀ z m a b z', xhat z m a b - Γ.discValue (lamf (sOf ε M (κ m))) z' + ε / 2 ≤ 2)
    (m₁ : ℕ) (hm₁ : κ m₁ = 0) (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z)
    (N : ℕ) : ∀ j : ℕ,
    ∫ ω, trunc ε M κ N (ω j) ∂(Γ.playMeasure m₁ (Γ.encUpdate ε M lamf κ enc xhat) act τ z₁)
      ≤ M + 2 * (j : ℝ) := by
  intro j
  induction j with
  | zero =>
    rw [Infra.integral_coord_zero Γ m₁ _ act τ z₁ _ _ (trunc_abs_le hε hM κ N),
      Infra.integral_initPMF m₁ act τ z₁ _ _ (trunc_abs_le hε hM κ N)]
    have : ∀ a : I, ∑ b, (τ ([], z₁, m₁) b).toReal * trunc ε M κ N (Stage.mk z₁ m₁ a b) =
        sOf ε M (min (κ m₁) N) := fun a => by
      show ∑ b, ((τ ([], z₁, m₁)) b).toReal * sOf ε M (min (κ m₁) N) = _
      exact pmf_sum_mul_const _ _
    simp only [this, pmf_sum_mul_const, hm₁, Nat.zero_min]
    simp [sOf]
  | succ j ih =>
    set P := Γ.playMeasure m₁ (Γ.encUpdate ε M lamf κ enc xhat) act τ z₁
    have e := Infra.integral_step Γ m₁ (Γ.encUpdate ε M lamf κ enc xhat) act τ z₁ j
      (fun _ y => trunc ε M κ N y) _ (fun _ y => trunc_abs_le hε hM κ N y)
    rw [e]
    have hint : Integrable (fun ω : Play Z ℕ I J => trunc ε M κ N (ω j) + 2) P := by
      refine (integrable_coord P j _ _ (trunc_abs_le hε hM κ N)).add (integrable_const _)
    calc ∫ ω, (∫ y, trunc ε M κ N y ∂(Γ.stepPMF (Γ.encUpdate ε M lamf κ enc xhat) act τ (j + 1)
            (List.ofFn fun i : Fin (j + 1) => ω i) (ω j)).toMeasure) ∂P
        ≤ ∫ ω, (trunc ε M κ N (ω j) + 2) ∂P := by
          refine integral_mono_of_nonneg (ae_of_all _ fun ω => ?_) hint (ae_of_all _ fun ω => ?_)
          · exact integral_nonneg fun y => trunc_nonneg hε hM κ N y
          · exact step_le Γ hε hM lamf κ enc xhat hκ hdrift act τ _ _ _ N
      _ = ∫ ω, trunc ε M κ N (ω j) ∂P + 2 := by
          rw [integral_add (integrable_coord P j _ _ (trunc_abs_le hε hM κ N)) (integrable_const _)]
          simp
      _ ≤ M + 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; linarith
end GMPf
open GMPf in
theorem GMPf.general_memory_bound
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (ε M : ℝ) (hε0 : 0 < ε) (hM : 0 < M) (lamf : ℝ → ℝ)
    (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ)
    (hκ : ∀ k z, κ (enc k z) = k)
    (hdrift : ∀ z m a b z', xhat z m a b - Γ.discValue (lamf (sOf ε M (κ m))) z' + ε / 2 ≤ 2)
    (m₁ : ℕ) (hm₁ : κ m₁ = 0) (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z)
    (P : Measure (Play Z ℕ I J))
    (hP : P = Γ.playMeasure m₁ (Γ.encUpdate ε M lamf κ enc xhat) act τ z₁) :
    (∀ i : ℕ, 1 ≤ i → ∫ ω, sOf ε M (κ (memAt ω i)) ∂P ≤ M + 2 * ((i : ℝ) - 1)) ∧
    (∀ i k : ℕ, 1 ≤ i → P {ω | k ≤ κ (memAt ω i)} ≤
      ENNReal.ofReal ((M + 2 * ((i : ℝ) - 1)) / (gammaEps ε ^ k * M))) := by
  subst hP
  set P := Γ.playMeasure m₁ (Γ.encUpdate ε M lamf κ enc xhat) act τ z₁
  have hT := expect_trunc_le Γ hε0 hM lamf κ enc xhat hκ hdrift m₁ hm₁ act τ z₁
  have hcast : ∀ i : ℕ, 1 ≤ i → ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
    intro i hi; rw [Nat.cast_sub hi]; simp
  constructor
  · intro i hi
    by_cases hint : Integrable (fun ω => sOf ε M (κ (memAt ω i))) P
    · have hlim : Filter.Tendsto (fun N : ℕ => ∫ ω, trunc ε M κ N (ω (i - 1)) ∂P) Filter.atTop
          (nhds (∫ ω, sOf ε M (κ (memAt ω i)) ∂P)) := by
        refine tendsto_integral_of_dominated_convergence (fun ω => sOf ε M (κ (memAt ω i)))
          (fun N => ?_) hint (fun N => ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
        · exact (integrable_coord P (i - 1) _ _ (trunc_abs_le hε0 hM κ N)).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (trunc_nonneg hε0 hM κ N _)]
          exact sOf_mono hε0 hM (min_le_left _ _)
        · refine tendsto_atTop_of_eventually_const (i₀ := κ (memAt ω i)) fun N hN => ?_
          show sOf ε M (min (κ (memAt ω i)) N) = _
          rw [min_eq_left hN]
      refine le_of_tendsto' hlim fun N => ?_
      rw [← hcast i hi]; exact hT N (i - 1)
    · rw [integral_undef hint]
      have : (0 : ℝ) ≤ (i : ℝ) - 1 := by rw [← hcast i hi]; positivity
      linarith
  · intro i k hi
    have hγk : 0 < gammaEps ε ^ k * M := by
      have := gammaEps_gt_one hε0; positivity
    have hsub : {ω : Play Z ℕ I J | k ≤ κ (memAt ω i)} ⊆
        {ω | gammaEps ε ^ k * M ≤ trunc ε M κ k (ω (i - 1))} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      show gammaEps ε ^ k * M ≤ sOf ε M (min (κ (memAt ω i)) k)
      rw [min_eq_right hω]; rfl
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := P)
      (ae_of_all _ fun ω => trunc_nonneg hε0 hM κ k (ω (i - 1)))
      (integrable_coord P (i - 1) _ _ (trunc_abs_le hε0 hM κ k)) (gammaEps ε ^ k * M)
    have h2 := hT k (i - 1)
    rw [hcast i hi] at h2
    have hreal : P.real {ω | gammaEps ε ^ k * M ≤ trunc ε M κ k (ω (i - 1))} ≤
        (M + 2 * ((i : ℝ) - 1)) / (gammaEps ε ^ k * M) := by
      rw [le_div_iff₀ hγk]; linarith
    calc P {ω | k ≤ κ (memAt ω i)} ≤ P {ω | gammaEps ε ^ k * M ≤ trunc ε M κ k (ω (i - 1))} :=
          measure_mono hsub
      _ = ENNReal.ofReal (P.real {ω | gammaEps ε ^ k * M ≤ trunc ε M κ k (ω (i - 1))}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset StochGameMemory
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (ε M : ℝ) (hε0 : 0 < ε) (hM : 0 < M) (lamf : ℝ → ℝ)
    (κ : ℕ → ℕ) (enc : ℕ → Z → ℕ) (xhat : Z → ℕ → I → J → ℝ)
    (hκ : ∀ k z, κ (enc k z) = k)
    (hdrift : ∀ z m a b z', xhat z m a b - Γ.discValue (lamf (sOf ε M (κ m))) z' + ε / 2 ≤ 2)
    (m₁ : ℕ) (hm₁ : κ m₁ = 0) (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z)
    (P : Measure (Play Z ℕ I J))
    (hP : P = Γ.playMeasure m₁ (Γ.encUpdate ε M lamf κ enc xhat) act τ z₁) :
    (∀ i : ℕ, 1 ≤ i → ∫ ω, sOf ε M (κ (memAt ω i)) ∂P ≤ M + 2 * ((i : ℝ) - 1)) ∧
    (∀ i k : ℕ, 1 ≤ i → P {ω | k ≤ κ (memAt ω i)} ≤
      ENNReal.ofReal ((M + 2 * ((i : ℝ) - 1)) / (gammaEps ε ^ k * M))) :=
  GMPf.general_memory_bound Γ ε M hε0 hM lamf κ enc xhat hκ hdrift m₁ hm₁ act τ z₁ P hP
