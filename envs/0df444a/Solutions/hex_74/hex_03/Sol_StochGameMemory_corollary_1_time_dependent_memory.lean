-- Prove2me | solution 1 for StochGameMemory.corollary_1_time_dependent_memory
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:06:31.647478+00:00
-- url     : https://prove2.me/submissions/4035f9ad-82e3-4863-9b52-576371cb7854

import Mathlib
import Definitions.hex_cb.hex_6e.Def_StochGameMemory_GenUpdate
import Theorems.hex_4e.hex_de.Thm_StochGameMemory_discValue_spec
import Theorems.hex_be.hex_4f.Thm_StochGameMemory_discValue_holder_at_zero
import Theorems.hex_20.hex_2a.Thm_StochGameMemory_lamLog_value_conditions
import Theorems.hex_4f.hex_c9.Thm_StochGameMemory_general_memory_bound
import Theorems.hex_72.hex_e3.Thm_StochGameMemory_general_payoff_bound
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Filter Finset
namespace StochGameMemory
namespace T1
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
lemma pmf_sum_toReal (μ : PMF Z) : ∑ z, (μ z).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun _ _ => μ.apply_ne_top _)]
  have : ∑ z, μ z = 1 := by rw [← μ.tsum_coe, tsum_fintype]
  rw [this]; rfl
lemma isMatVal_affine {ι κ : Type*} [Fintype ι] [Fintype κ] (A B : Matrix ι κ ℝ) (w c R : ℝ)
    (hR : 0 < R) (hB : ∀ i j, B i j = (A i j - c) / R) (h : ShapleySnowSG.Kernel.IsMatVal A w) :
    ShapleySnowSG.Kernel.IsMatVal B ((w - c) / R) := by
  obtain ⟨x, hx, y, hy, h1, h2⟩ := h
  refine ⟨x, hx, y, hy, fun j => ?_, fun i => ?_⟩
  · have hs : ∑ i, x i * B i j = (∑ i, x i * A i j - c) / R := by
      simp_rw [hB]
      have : ∑ i, x i * ((A i j - c) / R) = (∑ i, x i * A i j - c * ∑ i, x i) / R := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hx.2, mul_one]
    rw [hs]; exact div_le_div_of_nonneg_right (by linarith [h1 j]) hR.le
  · have hs : ∑ j, B i j * y j = (∑ j, A i j * y j - c) / R := by
      simp_rw [hB]
      have : ∑ j, (A i j - c) / R * y j = (∑ j, A i j * y j - c * ∑ j, y j) / R := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, hy.2, mul_one]
    rw [hs]; exact div_le_div_of_nonneg_right (by linarith [h2 i]) hR.le
noncomputable def normGame (Γ : StochasticGame Z I J) (c R : ℝ) : StochasticGame Z I J :=
  ⟨fun z a b => (Γ.r z a b - c) / R, Γ.p⟩
lemma discValue_normGame (Γ : StochasticGame Z I J) (c R : ℝ) (hR : 0 < R) (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam ≤ 1) (z : Z) :
    (normGame Γ c R).discValue lam z = (Γ.discValue lam z - c) / R := by
  have hspec := discValue_spec Γ lam h0 h1
  have hspec' := discValue_spec (normGame Γ c R) lam h0 h1
  have hfix : (normGame Γ c R).IsShapleyFixed lam (fun z => (Γ.discValue lam z - c) / R) := by
    intro z
    refine isMatVal_affine _ _ _ c R hR (fun i j => ?_) (hspec.1 z)
    simp only [StochasticGame.localGame, Matrix.of_apply, normGame]
    have hsum : ∑ z', ((Γ.p z i j) z').toReal * ((Γ.discValue lam z' - c) / R)
        = (∑ z', ((Γ.p z i j) z').toReal * Γ.discValue lam z' - c) / R := by
      have : ∑ z', ((Γ.p z i j) z').toReal * ((Γ.discValue lam z' - c) / R)
          = (∑ z', ((Γ.p z i j) z').toReal * Γ.discValue lam z'
              - c * ∑ z', ((Γ.p z i j) z').toReal) / R := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, pmf_sum_toReal, mul_one]
    rw [hsum]; field_simp; ring
  have := hspec'.2.1 _ hfix
  rw [← this]
end T1
end StochGameMemory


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
namespace COR1
open InfraAux Infra
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]
def ext {a : ℕ} (p : (n : Iic a) → Stage Z ℕ I J) (y : Stage Z ℕ I J) :
    (n : Iic (a + 1)) → Stage Z ℕ I J :=
  fun i => if h : i.1 ≤ a then p ⟨i.1, Finset.mem_Iic.2 h⟩ else y
lemma frestrictLe_succ (ω : Play Z ℕ I J) (a : ℕ) :
    Preorder.frestrictLe (a + 1) ω = ext (Preorder.frestrictLe a ω) (ω (a + 1)) := by
  funext i
  simp only [ext, Preorder.frestrictLe_apply]
  split_ifs with h
  · rfl
  · have : i.1 = a + 1 := by have := Finset.mem_Iic.1 i.2; omega
    rw [this]
lemma frestrictLe_zero (ω : Play Z ℕ I J) :
    Preorder.frestrictLe 0 ω = fun _ => ω 0 := by
  funext i
  have : i.1 = 0 := by have := Finset.mem_Iic.1 i.2; omega
  simp only [Preorder.frestrictLe_apply, this]
def goodPre (κ cap : ℕ → ℕ) (a : ℕ) (p : (n : Iic a) → Stage Z ℕ I J) : Prop :=
  ∀ i : Iic a, κ (p i).m ≤ cap (i.1 + 1)
open Classical in
noncomputable def G (κ cap : ℕ → ℕ) (a : ℕ) (p : (n : Iic a) → Stage Z ℕ I J) : ℝ :=
  if goodPre κ cap a p then 1 else 0
lemma G_01 (κ cap : ℕ → ℕ) (a : ℕ) (p : (n : Iic a) → Stage Z ℕ I J) :
    0 ≤ G κ cap a p ∧ G κ cap a p ≤ 1 := by
  unfold G; split_ifs <;> norm_num
lemma goodPre_succ (κ cap : ℕ → ℕ) (a : ℕ) (p : (n : Iic a) → Stage Z ℕ I J)
    (y : Stage Z ℕ I J) :
    goodPre κ cap (a + 1) (ext p y) ↔ goodPre κ cap a p ∧ κ y.m ≤ cap (a + 2) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := Finset.mem_Iic.1 i.2
      have := h ⟨i.1, Finset.mem_Iic.2 (hi.trans (Nat.le_succ a))⟩
      simp only [ext, dif_pos hi] at this
      exact this
    · have := h ⟨a + 1, Finset.mem_Iic.2 le_rfl⟩
      simp only [ext, dif_neg (show ¬ a + 1 ≤ a by omega)] at this
      exact this
  · rintro ⟨h1, h2⟩ i
    simp only [ext]
    split_ifs with hi
    · exact h1 _
    · have : i.1 = a + 1 := by have := Finset.mem_Iic.1 i.2; omega
      rw [this]; exact h2
lemma G_succ (κ cap : ℕ → ℕ) (a : ℕ) (p : (n : Iic a) → Stage Z ℕ I J) (y : Stage Z ℕ I J) :
    G κ cap (a + 1) (ext p y) = G κ cap a p * (if κ y.m ≤ cap (a + 2) then 1 else 0) := by
  unfold G
  by_cases h1 : goodPre κ cap a p <;> by_cases h2 : κ y.m ≤ cap (a + 2) <;>
    simp [h1, h2, goodPre_succ]
noncomputable def inner (Γ : StochasticGame Z I J) (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (κ cap : ℕ → ℕ) (a : ℕ)
    (F : ((n : Iic (a + 1)) → Stage Z ℕ I J) → ℝ) (p : (n : Iic a) → Stage Z ℕ I J) : ℝ :=
  ∫ y, F (ext p y) * (if κ y.m ≤ cap (a + 2) then 1 else 0)
    ∂(Γ.stepPMF upd act τ (a + 1) (StochasticGame.histOf p)
        (p ⟨a, Finset.mem_Iic.2 le_rfl⟩)).toMeasure
theorem dominate (Γ : StochasticGame Z I J) (upd₁ upd₂ : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z) (κ cap : ℕ → ℕ)
    (hstep : ∀ t h cur (f : Stage Z ℕ I J → ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      (∀ y, cap (t + 1) < κ y.m → f y = 0) →
      ∫ y, f y ∂(Γ.stepPMF upd₁ act τ t h cur).toMeasure ≤
        ∫ y, f y ∂(Γ.stepPMF upd₂ act τ t h cur).toMeasure)
    (a : ℕ) (F : ((n : Iic a) → Stage Z ℕ I J) → ℝ) (hF : ∀ p, 0 ≤ F p ∧ F p ≤ 1) :
    ∫ ω, F (Preorder.frestrictLe a ω) * G κ cap a (Preorder.frestrictLe a ω)
        ∂(Γ.playMeasure 0 upd₁ act τ z₁) ≤
      ∫ ω, F (Preorder.frestrictLe a ω) * G κ cap a (Preorder.frestrictLe a ω)
        ∂(Γ.playMeasure 0 upd₂ act τ z₁) := by
  induction a with
  | zero =>
    set f : Stage Z ℕ I J → ℝ := fun y => F (fun _ => y) * G κ cap 0 (fun _ => y) with hf
    have hfb : ∀ y, |f y| ≤ 1 := by
      intro y
      have h1 := hF (fun _ => y); have h2 := G_01 κ cap 0 (fun _ => y)
      rw [abs_le]; constructor <;> nlinarith
    have he : (fun ω : Play Z ℕ I J => F (Preorder.frestrictLe 0 ω) *
        G κ cap 0 (Preorder.frestrictLe 0 ω)) = fun ω => f (ω 0) := by
      funext ω; rw [frestrictLe_zero]
    rw [he, integral_coord_zero Γ 0 upd₁ act τ z₁ f 1 hfb,
      integral_coord_zero Γ 0 upd₂ act τ z₁ f 1 hfb]
  | succ a ih =>
    set H : ((n : Iic a) → Stage Z ℕ I J) → Stage Z ℕ I J → ℝ :=
      fun p y => F (ext p y) * G κ cap (a + 1) (ext p y) with hH
    have hHb : ∀ p y, |H p y| ≤ 1 := by
      intro p y
      have h1 := hF (ext p y); have h2 := G_01 κ cap (a + 1) (ext p y)
      rw [abs_le]; constructor <;> nlinarith
    have he : (fun ω : Play Z ℕ I J => F (Preorder.frestrictLe (a + 1) ω) *
        G κ cap (a + 1) (Preorder.frestrictLe (a + 1) ω)) =
        fun ω => H (Preorder.frestrictLe a ω) (ω (a + 1)) := by
      funext ω; rw [frestrictLe_succ]
    rw [he, integral_step Γ 0 upd₁ act τ z₁ a H 1 hHb,
      integral_step Γ 0 upd₂ act τ z₁ a H 1 hHb]
    have hHsplit : ∀ p y, H p y = G κ cap a p *
        (F (ext p y) * (if κ y.m ≤ cap (a + 2) then 1 else 0)) := by
      intro p y; simp only [hH, G_succ]; ring
    have hin : ∀ (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ) (ω : Play Z ℕ I J),
        ∫ y, H (Preorder.frestrictLe a ω) y
          ∂(Γ.stepPMF upd act τ (a + 1) (List.ofFn (fun i : Fin (a + 1) => ω i))
            (ω a)).toMeasure =
        inner Γ upd act τ κ cap a F (Preorder.frestrictLe a ω) *
          G κ cap a (Preorder.frestrictLe a ω) := by
      intro upd ω
      simp_rw [hHsplit]
      rw [integral_const_mul, mul_comm]
      rfl
    simp_rw [hin]
    have hI01 : ∀ upd p, 0 ≤ inner Γ upd act τ κ cap a F p ∧ inner Γ upd act τ κ cap a F p ≤ 1 := by
      intro upd p
      have hb : ∀ y, 0 ≤ F (ext p y) * (if κ y.m ≤ cap (a + 2) then (1 : ℝ) else 0) ∧
          F (ext p y) * (if κ y.m ≤ cap (a + 2) then (1 : ℝ) else 0) ≤ 1 := by
        intro y
        have := hF (ext p y)
        split_ifs <;> constructor <;> linarith
      constructor
      · exact integral_nonneg fun y => (hb y).1
      · have := abs_integral_le ((Γ.stepPMF upd act τ (a + 1) (StochasticGame.histOf p)
            (p ⟨a, Finset.mem_Iic.2 le_rfl⟩)).toMeasure) _ 1
          (fun y => abs_le.2 ⟨by linarith [(hb y).1], (hb y).2⟩)
        exact (abs_le.1 this).2
    have h1 := ih (inner Γ upd₁ act τ κ cap a F) (hI01 upd₁)
    refine h1.trans ?_
    refine integral_mono
      (integrable_prefix _ a (fun p => inner Γ upd₁ act τ κ cap a F p * G κ cap a p) 1
        fun p => ?_)
      (integrable_prefix _ a (fun p => inner Γ upd₂ act τ κ cap a F p * G κ cap a p) 1
        fun p => ?_) fun ω => ?_
    · have := hI01 upd₁ p; have := G_01 κ cap a p
      rw [abs_le]; constructor <;> nlinarith
    · have := hI01 upd₂ p; have := G_01 κ cap a p
      rw [abs_le]; constructor <;> nlinarith
    · have hG := G_01 κ cap a (Preorder.frestrictLe a ω)
      refine mul_le_mul_of_nonneg_right ?_ hG.1
      unfold inner
      refine hstep (a + 1) _ _ _ (fun y => ?_) (fun y hy => ?_)
      · have := hF (ext (Preorder.frestrictLe a ω) y)
        split_ifs <;> constructor <;> linarith
      · rw [if_neg (by have : a + 1 + 1 = a + 2 := rfl; rw [this] at hy; omega), mul_zero]
theorem step_compare (Γ : StochasticGame Z I J) (upd₁ upd₂ : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (κ cap : ℕ → ℕ) (enc : ℕ → Z → ℕ)
    (hκ : ∀ k z, κ (enc k z) = k)
    (hupd : ∀ t z m a b z', ∃ L : PMF ℕ, upd₁ t z m a b z' = L.map (fun k => enc k z') ∧
      upd₂ t z m a b z' = L.map (fun k => enc (min k (cap (t + 1))) z'))
    (t : ℕ) (h : List (Stage Z ℕ I J)) (cur : Stage Z ℕ I J) (f : Stage Z ℕ I J → ℝ)
    (hf01 : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (hf0 : ∀ y, cap (t + 1) < κ y.m → f y = 0) :
    ∫ y, f y ∂(Γ.stepPMF upd₁ act τ t h cur).toMeasure ≤
      ∫ y, f y ∂(Γ.stepPMF upd₂ act τ t h cur).toMeasure := by
  letI : MeasurableSpace Z := ⊤
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSpace J := ⊤
  haveI : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  have hf : ∀ y, |f y| ≤ 1 := fun y => abs_le.2 ⟨by linarith [(hf01 y).1], (hf01 y).2⟩
  set W : Z → ℕ → PMF (Stage Z ℕ I J) := fun z' m' =>
    (act (t + 1) z' m').bind fun a => (τ (h, z', m')).map fun b => Stage.mk z' m' a b with hW
  set w : Z → ℕ → ℝ := fun z' m' => ∫ y, f y ∂(W z' m').toMeasure with hw
  have hw01 : ∀ z' m', 0 ≤ w z' m' ∧ w z' m' ≤ 1 := by
    intro z' m'
    constructor
    · exact integral_nonneg fun y => (hf01 y).1
    · exact (abs_le.1 (abs_integral_le _ f 1 hf)).2
  have hwb : ∀ z' m', |w z' m'| ≤ 1 := fun z' m' =>
    abs_le.2 ⟨by linarith [(hw01 z' m').1], (hw01 z' m').2⟩
  have hw0 : ∀ z' m', cap (t + 1) < κ m' → w z' m' = 0 := by
    intro z' m' hm
    simp only [hw, hW]
    rw [integral_pmf_bind _ _ f 1 hf]
    have : ∀ a, ∫ y, f y ∂((τ (h, z', m')).map fun b => Stage.mk z' m' a b).toMeasure = 0 := by
      intro a
      rw [integral_pmf_map]
      have h0 : ∀ b, f (Stage.mk z' m' a b) = 0 := fun b => hf0 _ hm
      simp only [h0, integral_zero]
    simp only [this, integral_zero]
  have hexp : ∀ upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ,
      ∫ y, f y ∂(Γ.stepPMF upd act τ t h cur).toMeasure =
        ∫ z', ∫ m', w z' m' ∂(upd t cur.z cur.m cur.i cur.j z').toMeasure
          ∂(Γ.p cur.z cur.i cur.j).toMeasure := by
    intro upd
    unfold StochasticGame.stepPMF
    rw [integral_pmf_bind _ _ f 1 hf]
    congr 1; funext z'
    rw [integral_pmf_bind _ _ f 1 hf]
  rw [hexp upd₁, hexp upd₂]
  have hz : ∀ (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ) z',
      |∫ m', w z' m' ∂(upd t cur.z cur.m cur.i cur.j z').toMeasure| ≤ 1 :=
    fun upd z' => abs_integral_le _ _ 1 (hwb z')
  refine integral_mono (int_bdd _ _ 1 (hz upd₁)) (int_bdd _ _ 1 (hz upd₂)) fun z' => ?_
  obtain ⟨L, hL1, hL2⟩ := hupd t cur.z cur.m cur.i cur.j z'
  simp only [hL1, hL2, integral_pmf_map]
  refine integral_mono (int_bdd _ _ 1 fun k => hwb _ _) (int_bdd _ _ 1 fun k => hwb _ _)
    fun k => ?_
  by_cases hk : k ≤ cap (t + 1)
  · simp only [min_eq_left hk, le_refl]
  · rw [hw0 z' (enc k z') (by rw [hκ]; omega)]
    exact (hw01 _ _).1
lemma step_support (Γ : StochasticGame Z I J) (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (t : ℕ) (h : List (Stage Z ℕ I J))
    (cur y : Stage Z ℕ I J) (hy : y ∈ (Γ.stepPMF upd act τ t h cur).support) :
    ∃ z', y.m ∈ (upd t cur.z cur.m cur.i cur.j z').support := by
  unfold StochasticGame.stepPMF at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨z', -, hy⟩ := hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨m', hm', hy⟩ := hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨a, -, hy⟩ := hy
  rw [PMF.support_map] at hy
  obtain ⟨b, -, rfl⟩ := hy
  exact ⟨z', hm'⟩
lemma init_support (m₁ : ℕ) (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z)
    (y : Stage Z ℕ I J) (hy : y ∈ (StochasticGame.initPMF m₁ act τ z₁).support) : y.m = m₁ := by
  unfold StochasticGame.initPMF at hy
  rw [PMF.mem_support_bind_iff] at hy
  obtain ⟨a, -, hy⟩ := hy
  rw [PMF.support_map] at hy
  obtain ⟨b, -, rfl⟩ := hy
  rfl
theorem ae_step (Γ : StochasticGame Z I J) (m₁ : ℕ) (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z) (a : ℕ)
    (Q : ((n : Iic a) → Stage Z ℕ I J) → Stage Z ℕ I J → Prop)
    (hQ : ∀ p y, y ∈ (Γ.stepPMF upd act τ (a + 1) (StochasticGame.histOf p)
      (p ⟨a, Finset.mem_Iic.2 le_rfl⟩)).support → Q p y) :
    ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), Q (Preorder.frestrictLe a ω) (ω (a + 1)) := by
  classical
  set F : ((n : Iic a) → Stage Z ℕ I J) → Stage Z ℕ I J → ℝ :=
    fun p y => if Q p y then 0 else 1 with hFdef
  have hF : ∀ p y, |F p y| ≤ 1 := by intro p y; simp only [hFdef]; split_ifs <;> simp
  have h1 := integral_step Γ m₁ upd act τ z₁ a F 1 hF
  have hin : ∀ ω : Play Z ℕ I J, ∫ y, F (Preorder.frestrictLe a ω) y
      ∂(Γ.stepPMF upd act τ (a + 1) (List.ofFn (fun i : Fin (a + 1) => ω i)) (ω a)).toMeasure
        = 0 := by
    intro ω
    rw [integral_pmf_countable _ _ 1 (hF _)]
    refine (tsum_congr fun y => ?_).trans tsum_zero
    by_cases hy : y ∈ (Γ.stepPMF upd act τ (a + 1) (List.ofFn (fun i : Fin (a + 1) => ω i))
        (ω a)).support
    · have := hQ (Preorder.frestrictLe a ω) y hy
      simp [hFdef, this]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hy]; simp
  simp_rw [hin, integral_zero] at h1
  have hφ : Measurable (fun ω : Play Z ℕ I J => (Preorder.frestrictLe a ω, ω (a + 1))) := by
    fun_prop
  have hint : Integrable (fun ω : Play Z ℕ I J => F (Preorder.frestrictLe a ω) (ω (a + 1)))
      (Γ.playMeasure m₁ upd act τ z₁) :=
    Integrable.of_bound ((measurable_of_countable (Function.uncurry F)).comp hφ).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact hF _ _)
  have hnn : 0 ≤ fun ω : Play Z ℕ I J => F (Preorder.frestrictLe a ω) (ω (a + 1)) := by
    intro ω; simp only [hFdef, Pi.zero_apply]; split_ifs <;> norm_num
  have := (integral_eq_zero_iff_of_nonneg hnn hint).1 h1
  filter_upwards [this] with ω hω
  by_contra hq
  simp [hFdef, hq] at hω
theorem ae_zero (Γ : StochasticGame Z I J) (m₁ : ℕ) (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z) :
    ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), (ω 0).m = m₁ := by
  classical
  set f : Stage Z ℕ I J → ℝ := fun y => if y.m = m₁ then 0 else 1 with hfdef
  have hf : ∀ y, |f y| ≤ 1 := by intro y; simp only [hfdef]; split_ifs <;> simp
  have h1 := integral_coord_zero Γ m₁ upd act τ z₁ f 1 hf
  have h0 : ∫ y, f y ∂(StochasticGame.initPMF m₁ act τ z₁).toMeasure = 0 := by
    rw [integral_pmf_countable _ _ 1 hf]
    refine (tsum_congr fun y => ?_).trans tsum_zero
    by_cases hy : y ∈ (StochasticGame.initPMF m₁ act τ z₁).support
    · simp [hfdef, init_support m₁ act τ z₁ y hy]
    · rw [(PMF.apply_eq_zero_iff _ _).2 hy]; simp
  rw [h0] at h1
  have hint : Integrable (fun ω : Play Z ℕ I J => f (ω 0)) (Γ.playMeasure m₁ upd act τ z₁) :=
    Integrable.of_bound ((measurable_of_countable f).comp (measurable_pi_apply 0)).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hf _)
  have hnn : 0 ≤ fun ω : Play Z ℕ I J => f (ω 0) := by
    intro ω; simp only [hfdef, Pi.zero_apply]; split_ifs <;> norm_num
  have := (integral_eq_zero_iff_of_nonneg hnn hint).1 h1
  filter_upwards [this] with ω hω
  by_contra hq
  simp [hfdef, hq] at hω
theorem ae_level_le (Γ : StochasticGame Z I J) (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z) (κ : ℕ → ℕ) (m₁ : ℕ)
    (hm₁ : κ m₁ = 0)
    (hupd : ∀ t z m a b z' m', m' ∈ (upd t z m a b z').support → κ m' ≤ κ m + 1) :
    ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), ∀ t, 1 ≤ t → κ (memAt ω t) ≤ t - 1 := by
  have h0 := ae_zero Γ m₁ upd act τ z₁
  have hs : ∀ a : ℕ, ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁),
      κ (ω (a + 1)).m ≤ κ (ω a).m + 1 := by
    intro a
    exact ae_step Γ m₁ upd act τ z₁ a
      (fun p y => κ y.m ≤ κ (p ⟨a, Finset.mem_Iic.2 le_rfl⟩).m + 1) (fun p y hy => by
        obtain ⟨z', hz'⟩ := step_support Γ upd act τ _ _ _ y hy
        exact hupd _ _ _ _ _ _ _ hz')
  filter_upwards [h0, ae_all_iff.2 hs] with ω h0 hs
  have : ∀ a, κ (ω a).m ≤ a := by
    intro a
    induction a with
    | zero => rw [h0, hm₁]
    | succ a ih => have := hs a; omega
  intro t ht
  exact this (t - 1)
theorem ae_level_cap (Γ : StochasticGame Z I J) (upd : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z) (κ cap : ℕ → ℕ) (m₁ : ℕ)
    (hupd : ∀ t z m a b z' m', m' ∈ (upd t z m a b z').support → κ m' ≤ cap (t + 1)) :
    ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), (ω 0).m = m₁ ∧ ∀ a, κ (ω (a + 1)).m ≤ cap (a + 2) := by
  have h0 := ae_zero Γ m₁ upd act τ z₁
  have hs : ∀ a : ℕ, ∀ᵐ ω ∂(Γ.playMeasure m₁ upd act τ z₁), κ (ω (a + 1)).m ≤ cap (a + 2) := by
    intro a
    exact ae_step Γ m₁ upd act τ z₁ a (fun _ y => κ y.m ≤ cap (a + 2)) (fun p y hy => by
        obtain ⟨z', hz'⟩ := step_support Γ upd act τ _ _ _ y hy
        exact hupd _ _ _ _ _ _ _ hz')
  filter_upwards [h0, ae_all_iff.2 hs] with ω h0 hs
  exact ⟨h0, hs⟩
lemma levelLaw_support (ε M : ℝ) (k : ℕ) (d : ℝ) (k' : ℕ) (h : k' ∈ (levelLaw ε M k d).support) :
    k' ≤ k + 1 := by
  unfold levelLaw at h
  split_ifs at h with h1 h2
  · rw [PMF.support_map] at h; obtain ⟨u, -, rfl⟩ := h; cases u <;> simp <;> omega
  · rw [PMF.support_map] at h; obtain ⟨u, -, rfl⟩ := h; cases u <;> simp <;> omega
  · rw [PMF.support_pure] at h; simp only [Set.mem_singleton_iff] at h; omega
end COR1
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace COR1
open InfraAux Infra
lemma rpow_K0 (γ : ℝ) (hγ : 1 < γ) (n : ℕ) (hn : 1 ≤ n) :
    γ ^ (4 / Real.log γ * Real.log n) = (n : ℝ) ^ 4 := by
  have hl : 0 < Real.log γ := Real.log_pos hγ
  rw [Real.rpow_def_of_pos (by linarith)]
  have : Real.log γ * (4 / Real.log γ * Real.log n) = ((4 : ℕ) : ℝ) * Real.log n := by
    field_simp; push_cast; ring
  rw [this, Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]
lemma pow_ge_of_le (γ : ℝ) (hγ : 1 < γ) (x : ℝ) (k : ℕ) (hk : x ≤ k) : γ ^ x ≤ γ ^ k := by
  rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hγ.le hk
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J]
def toPlay {a : ℕ} (p : (n : Iic a) → Stage Z ℕ I J) : Play Z ℕ I J :=
  fun i => p ⟨min i a, Finset.mem_Iic.2 (min_le_right _ _)⟩
lemma avg_toPlay (Γ : StochasticGame Z I J) (ω : Play Z ℕ I J) (n : ℕ) :
    avgPayoff Γ (toPlay (Preorder.frestrictLe (n - 1) ω)) n = avgPayoff Γ ω n := by
  unfold avgPayoff stagePayoff
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have : min (t - 1) (n - 1) = t - 1 :=
    min_eq_left (by have := (Finset.mem_Icc.1 ht).2; omega)
  simp only [toPlay, Preorder.frestrictLe_apply, this]
lemma avg01 (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (ω : Play Z ℕ I J) (n : ℕ) : 0 ≤ avgPayoff Γ ω n ∧ avgPayoff Γ ω n ≤ 1 := by
  unfold avgPayoff stagePayoff
  have h0 : 0 ≤ ∑ t ∈ Icc 1 n, Γ.r (ω (t - 1)).z (ω (t - 1)).i (ω (t - 1)).j :=
    Finset.sum_nonneg fun t _ => (hr _ _ _).1
  have h1 : ∑ t ∈ Icc 1 n, Γ.r (ω (t - 1)).z (ω (t - 1)).i (ω (t - 1)).j ≤ n := by
    calc _ ≤ ∑ t ∈ Icc 1 n, (1 : ℝ) := Finset.sum_le_sum fun t _ => (hr _ _ _).2
      _ = n := by simp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    constructor
    · positivity
    · rw [one_div, inv_mul_le_iff₀ hn']; linarith
theorem gamma_compare (Γ : StochasticGame Z I J) (hr : ∀ z a b, 0 ≤ Γ.r z a b ∧ Γ.r z a b ≤ 1)
    (upd₁ upd₂ : ℕ → Z → ℕ → I → J → Z → PMF ℕ)
    (act : MemStrategy Z I ℕ) (τ : P2Strategy Z ℕ I J) (z₁ : Z) (κ cap : ℕ → ℕ)
    (hstep : ∀ t h cur (f : Stage Z ℕ I J → ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      (∀ y, cap (t + 1) < κ y.m → f y = 0) →
      ∫ y, f y ∂(Γ.stepPMF upd₁ act τ t h cur).toMeasure ≤
        ∫ y, f y ∂(Γ.stepPMF upd₂ act τ t h cur).toMeasure)
    (n : ℕ) (hn : 1 ≤ n) :
    gammaN Γ (Γ.playMeasure 0 upd₁ act τ z₁) n -
        ∑ t ∈ Icc 1 n, (Γ.playMeasure 0 upd₁ act τ z₁).real {ω | cap t < κ (memAt ω t)} ≤
      gammaN Γ (Γ.playMeasure 0 upd₂ act τ z₁) n := by
  set P₁ := Γ.playMeasure 0 upd₁ act τ z₁ with hP₁
  set P₂ := Γ.playMeasure 0 upd₂ act τ z₁ with hP₂
  set a := n - 1 with ha
  set F : ((k : Iic a) → Stage Z ℕ I J) → ℝ := fun p => avgPayoff Γ (toPlay p) n with hF
  have hF01 : ∀ p, 0 ≤ F p ∧ F p ≤ 1 := fun p => avg01 Γ hr _ n
  have hγ : ∀ P : Measure (Play Z ℕ I J), gammaN Γ P n = ∫ ω, F (Preorder.frestrictLe a ω) ∂P := by
    intro P; unfold gammaN; congr 1; funext ω; exact (avg_toPlay Γ ω n).symm
  have hdom := dominate Γ upd₁ upd₂ act τ z₁ κ cap hstep a F hF01
  have hiF : ∀ (P : Measure (Play Z ℕ I J)) [IsFiniteMeasure P],
      Integrable (fun ω => F (Preorder.frestrictLe a ω)) P := fun P _ =>
    integrable_prefix P a F 1 (fun p => abs_le.2 ⟨by linarith [(hF01 p).1], (hF01 p).2⟩)
  have hiFG : ∀ (P : Measure (Play Z ℕ I J)) [IsFiniteMeasure P],
      Integrable (fun ω => F (Preorder.frestrictLe a ω) *
        G κ cap a (Preorder.frestrictLe a ω)) P := fun P _ =>
    integrable_prefix P a (fun p => F p * G κ cap a p) 1 (fun p => by
      have := hF01 p; have := G_01 κ cap a p
      rw [abs_le]; constructor <;> nlinarith)
  have hiG : Integrable (fun ω => 1 - G κ cap a (Preorder.frestrictLe a ω)) P₁ :=
    integrable_prefix P₁ a (fun p => 1 - G κ cap a p) 1 (fun p => by
      have := G_01 κ cap a p
      rw [abs_le]; constructor <;> linarith)
  have s1 : ∫ ω, F (Preorder.frestrictLe a ω) * G κ cap a (Preorder.frestrictLe a ω) ∂P₂ ≤
      gammaN Γ P₂ n := by
    rw [hγ]
    exact integral_mono (hiFG P₂) (hiF P₂) fun ω => by
      have := hF01 (Preorder.frestrictLe a ω); have := G_01 κ cap a (Preorder.frestrictLe a ω)
      nlinarith
  have s2 : gammaN Γ P₁ n - ∫ ω, (1 - G κ cap a (Preorder.frestrictLe a ω)) ∂P₁ ≤
      ∫ ω, F (Preorder.frestrictLe a ω) * G κ cap a (Preorder.frestrictLe a ω) ∂P₁ := by
    rw [hγ, ← integral_sub (hiF P₁) hiG]
    exact integral_mono ((hiF P₁).sub hiG) (hiFG P₁) fun ω => by
      have := hF01 (Preorder.frestrictLe a ω); have := G_01 κ cap a (Preorder.frestrictLe a ω)
      simp only; nlinarith
  have hmeas : ∀ t, MeasurableSet {ω : Play Z ℕ I J | cap t < κ (memAt ω t)} := fun t => by
    have hm : Measurable (fun ω : Play Z ℕ I J => ω (t - 1)) := measurable_pi_apply _
    exact hm (MeasurableSet.of_discrete (s := {s : Stage Z ℕ I J | cap t < κ s.m}))
  have hind : ∀ t, Integrable (({ω : Play Z ℕ I J | cap t < κ (memAt ω t)} : Set _).indicator
      (1 : Play Z ℕ I J → ℝ)) P₁ := fun t => (integrable_const (1 : ℝ)).indicator (hmeas t)
  have s3 : ∫ ω, (1 - G κ cap a (Preorder.frestrictLe a ω)) ∂P₁ ≤
      ∑ t ∈ Icc 1 n, P₁.real {ω | cap t < κ (memAt ω t)} := by
    have : ∑ t ∈ Icc 1 n, P₁.real {ω | cap t < κ (memAt ω t)} =
        ∫ ω, ∑ t ∈ Icc 1 n, ({ω : Play Z ℕ I J | cap t < κ (memAt ω t)} : Set _).indicator
          (1 : Play Z ℕ I J → ℝ) ω ∂P₁ := by
      rw [integral_finset_sum _ (fun t _ => hind t)]
      exact Finset.sum_congr rfl fun t _ => (integral_indicator_one (hmeas t)).symm
    rw [this]
    refine integral_mono hiG (integrable_finset_sum _ fun t _ => hind t) fun ω => ?_
    have hnn : ∀ t, 0 ≤ ({ω : Play Z ℕ I J | cap t < κ (memAt ω t)} : Set _).indicator
        (1 : Play Z ℕ I J → ℝ) ω := fun t => Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hg : goodPre κ cap a (Preorder.frestrictLe a ω)
    · have : G κ cap a (Preorder.frestrictLe a ω) = 1 := by unfold G; rw [if_pos hg]
      simp only [this, sub_self]
      exact Finset.sum_nonneg fun t _ => hnn t
    · have : G κ cap a (Preorder.frestrictLe a ω) = 0 := by unfold G; rw [if_neg hg]
      simp only [this, sub_zero]
      unfold goodPre at hg; push Not at hg
      obtain ⟨i, hi⟩ := hg
      have hia := Finset.mem_Iic.1 i.2
      have hmem : i.1 + 1 ∈ Icc 1 n := Finset.mem_Icc.2 ⟨by omega, by omega⟩
      refine le_trans ?_ (Finset.single_le_sum (f := fun t =>
        ({ω : Play Z ℕ I J | cap t < κ (memAt ω t)} : Set _).indicator
          (1 : Play Z ℕ I J → ℝ) ω) (fun t _ => hnn t) hmem)
      rw [Set.indicator_of_mem]
      · rfl
      · show cap (i.1 + 1) < κ (memAt ω (i.1 + 1))
        simp only [memAt, Nat.add_sub_cancel]; exact hi
  linarith
theorem tail_sum (P : Measure (Play Z ℕ I J)) [IsProbabilityMeasure P] (γ M : ℝ) (hγ : 1 < γ)
    (hM : 1 ≤ M) (κ : ℕ → ℕ)
    (hGM : ∀ i k : ℕ, 1 ≤ i → P {ω | k ≤ κ (memAt ω i)} ≤
      ENNReal.ofReal ((M + 2 * ((i : ℝ) - 1)) / (γ ^ k * M)))
    (hsupp : ∀ᵐ ω ∂P, ∀ t, 1 ≤ t → κ (memAt ω t) ≤ t - 1) (n : ℕ) :
    ∑ t ∈ Icc 1 n, P.real {ω | ⌊4 / Real.log γ * Real.log (t : ℝ)⌋₊ < κ (memAt ω t)} ≤
      2 * Real.log γ := by
  have hl : 0 < Real.log γ := Real.log_pos hγ
  set K₁ := 4 / Real.log γ with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  have hterm : ∀ t ∈ Icc 1 n, P.real {ω | ⌊K₁ * Real.log (t : ℝ)⌋₊ < κ (memAt ω t)} ≤
      Real.log γ * ((t : ℝ) ^ 2)⁻¹ := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    set c := ⌊K₁ * Real.log (t : ℝ)⌋₊ with hc
    by_cases hct : c + 2 ≤ t
    · have htR : (2 : ℝ) ≤ t := by exact_mod_cast (show 2 ≤ t by omega)
      have hcx : K₁ * Real.log t < c + 1 := Nat.lt_floor_add_one _
      have hcR : (c : ℝ) + 2 ≤ t := by exact_mod_cast hct
      have hlb := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < t by linarith)
      have hK₁t : K₁ < t := by
        have h1 : K₁ * (1 - (t : ℝ)⁻¹) < t - 1 := by
          have : K₁ * (1 - (t : ℝ)⁻¹) ≤ K₁ * Real.log t :=
            mul_le_mul_of_nonneg_left hlb hK₁0.le
          linarith
        have : K₁ * (1 - (t : ℝ)⁻¹) = K₁ * (t - 1) / t := by field_simp
        rw [this, div_lt_iff₀ (by linarith)] at h1
        nlinarith
      have hP := hGM t (c + 1) ht1
      have hset : {ω : Play Z ℕ I J | c < κ (memAt ω t)} = {ω | c + 1 ≤ κ (memAt ω t)} := rfl
      have hpow : (t : ℝ) ^ 4 ≤ γ ^ (c + 1) := by
        rw [← rpow_K0 γ hγ t ht1]; exact pow_ge_of_le γ hγ _ _ (by push_cast; linarith)
      have hlt : 4 < Real.log γ * t := by
        rw [hK₁, div_lt_iff₀ hl] at hK₁t; linarith
      have hb : (M + 2 * ((t : ℝ) - 1)) / (γ ^ (c + 1) * M) ≤ Real.log γ * ((t : ℝ) ^ 2)⁻¹ := by
        have hMpos : 0 < M := by linarith
        have hgpos : 0 < γ ^ (c + 1) := by positivity
        rw [div_le_iff₀ (by positivity)]
        have e1 : Real.log γ * ((t : ℝ) ^ 2)⁻¹ * ((t : ℝ) ^ 4 * M) ≤
            Real.log γ * ((t : ℝ) ^ 2)⁻¹ * (γ ^ (c + 1) * M) := by gcongr
        have e2 : Real.log γ * ((t : ℝ) ^ 2)⁻¹ * ((t : ℝ) ^ 4 * M) =
            Real.log γ * t * t * M := by field_simp
        have e3 : 4 * (t * M) < Real.log γ * t * (t * M) :=
          mul_lt_mul_of_pos_right hlt (by positivity)
        nlinarith
      rw [measureReal_def, hset]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) (hP.trans (ENNReal.ofReal_le_ofReal hb))
    · have hz : P {ω | c < κ (memAt ω t)} = 0 := by
        rw [ae_iff] at hsupp
        refine measure_mono_null (fun ω hω => ?_) hsupp
        show ¬ (∀ t, 1 ≤ t → κ (memAt ω t) ≤ t - 1)
        intro h
        have h1 := h t ht1
        have h2 : c < κ (memAt ω t) := hω
        omega
      rw [measureReal_def, hz, ENNReal.toReal_zero]; positivity
  calc ∑ t ∈ Icc 1 n, P.real {ω | ⌊K₁ * Real.log (t : ℝ)⌋₊ < κ (memAt ω t)}
      ≤ ∑ t ∈ Icc 1 n, Real.log γ * ((t : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hterm
    _ = Real.log γ * ∑ t ∈ Icc 1 n, ((t : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ Real.log γ * 2 := by
        gcongr
        have : Icc 1 n = Ioo 0 (n + 1) := by ext x; simp; omega
        rw [this]
        have := sum_Ioo_inv_sq_le (α := ℝ) 0 (n + 1)
        simpa using this
    _ = 2 * Real.log γ := by ring
end COR1
end StochGameMemory


open MeasureTheory ProbabilityTheory Filter Finset Topology
namespace StochGameMemory
namespace COR1
open T1 (normGame discValue_normGame)
variable {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
lemma gammaN_norm (Γ : StochasticGame Z I J) (c R : ℝ) (hR : 0 < R) {Mem : Type*}
    (P : Measure (Play Z Mem I J)) [IsProbabilityMeasure P] (B : ℝ)
    (hB : ∀ z a b, |(normGame Γ c R).r z a b| ≤ B) (n : ℕ) (hn : 1 ≤ n) :
    gammaN Γ P n = R * gammaN (normGame Γ c R) P n + c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hpt : ∀ ω : Play Z Mem I J, avgPayoff Γ ω n = R * avgPayoff (normGame Γ c R) ω n + c := by
    intro ω
    unfold avgPayoff stagePayoff
    have h1 : ∀ t ∈ Icc 1 n, Γ.r (ω (t - 1)).z (ω (t - 1)).i (ω (t - 1)).j
        = R * (normGame Γ c R).r (ω (t - 1)).z (ω (t - 1)).i (ω (t - 1)).j + c := by
      intro t _; simp only [normGame]; field_simp; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    field_simp
  have hint : Integrable (fun ω => avgPayoff (normGame Γ c R) ω n) P := by
    unfold avgPayoff
    refine Integrable.const_mul (integrable_finset_sum _ fun t _ => ?_) _
    refine Integrable.of_bound ?_ B (Eventually.of_forall fun ω => ?_)
    · exact ((Measurable.of_discrete (f := fun s : Stage Z Mem I J =>
        (normGame Γ c R).r s.z s.i s.j)).comp (measurable_pi_apply (t - 1))).aestronglyMeasurable
    · rw [Real.norm_eq_abs]; exact hB _ _ _
  unfold gammaN
  simp_rw [hpt]
  rw [integral_add (hint.const_mul R) (integrable_const c), integral_const_mul, integral_const]
  simp
lemma playMeasure_normGame (Γ : StochasticGame Z I J) (c R : ℝ) {Mem : Type*} [Countable Mem]
    (m₁ : Mem) (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) :
    (normGame Γ c R).playMeasure m₁ upd act τ z₁ = Γ.playMeasure m₁ upd act τ z₁ := rfl
lemma lamLog_mem (s : ℝ) (hs : 4 ≤ s) : 0 < lamLog s ∧ lamLog s < 1 := by
  have hl : 1 < Real.log s := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]; linarith [Real.exp_one_lt_d9]
  unfold lamLog
  constructor
  · positivity
  · rw [div_lt_one (by positivity)]; nlinarith
lemma sOf_ge (ε M : ℝ) (hε : 0 < ε) (hM : 0 ≤ M) (k : ℕ) : M ≤ sOf ε M k := by
  unfold sOf gammaEps
  have : (1 : ℝ) ≤ (1 + ε / 9) ^ k := one_le_pow₀ (by linarith [div_pos hε (by norm_num : (0:ℝ) < 9)])
  nlinarith
lemma mem_bound_arith (N : ℝ) (hN : 0 < N) (K₁ l c k m : ℝ) (hl : 1 / 2 < l)
    (hc : c ≤ K₁ * l) (hk : k ≤ c) (hm : m ≤ N * (k + 1)) : m ≤ N * (K₁ + 2) * l := by
  have h1 : N * (k + 1) ≤ N * (K₁ * l + 2 * l) := mul_le_mul_of_nonneg_left (by linarith) hN.le
  have h2 : N * (K₁ + 2) * l = N * (K₁ * l + 2 * l) := by ring
  linarith
set_option maxHeartbeats 1000000 in
theorem main
    (Γ : StochasticGame Z I J) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σm : MemoryProcess Z I J ℕ) (σα : StationaryMemStrategy Z I ℕ) (K nε : ℝ),
        0 < K ∧ 0 < nε ∧ (ε < 1 → K ≤ C / ε) ∧
        ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z),
          (∀ n : ℕ, nε ≤ n →
            Γ.limValue z₁ - ε ≤ gammaN Γ (Γ.strictPlayMeasure 0 σm σα.toStrategy τ z₁) n) ∧
          (∀ᵐ ω ∂(Γ.strictPlayMeasure 0 σm σα.toStrategy τ z₁),
            ∀ n : ℕ, 1 ≤ n → ((memAt ω n : ℕ) : ℝ) ≤ K * Real.log n) := by
  classical
  set rmin : ℝ := (Finset.univ : Finset (Z × I × J)).inf' Finset.univ_nonempty
    (fun x => Γ.r x.1 x.2.1 x.2.2) with hrmin_def
  set rmax : ℝ := (Finset.univ : Finset (Z × I × J)).sup' Finset.univ_nonempty
    (fun x => Γ.r x.1 x.2.1 x.2.2) with hrmax_def
  have hlo : ∀ z a b, rmin ≤ Γ.r z a b := fun z a b =>
    Finset.inf'_le (fun x : Z × I × J => Γ.r x.1 x.2.1 x.2.2) (Finset.mem_univ (z, a, b))
  have hhi : ∀ z a b, Γ.r z a b ≤ rmax := fun z a b =>
    Finset.le_sup' (fun x : Z × I × J => Γ.r x.1 x.2.1 x.2.2) (Finset.mem_univ (z, a, b))
  set R : ℝ := max (rmax - rmin) 1 with hR_def
  have hR1 : 1 ≤ R := le_max_right _ _
  have hR : 0 < R := by linarith
  set Γ' := normGame Γ rmin R with hΓ'
  have hr' : ∀ z a b, 0 ≤ Γ'.r z a b ∧ Γ'.r z a b ≤ 1 := by
    intro z a b
    show 0 ≤ (Γ.r z a b - rmin) / R ∧ (Γ.r z a b - rmin) / R ≤ 1
    constructor
    · exact div_nonneg (by linarith [hlo z a b]) hR.le
    · rw [div_le_one hR]; linarith [hhi z a b, le_max_left (rmax - rmin) 1]
  have hv01' : ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ z, 0 ≤ Γ'.discValue lam z ∧ Γ'.discValue lam z ≤ 1 := by
    intro lam h0 h1 z
    have hs := discValue_spec Γ' lam h0 h1.le
    exact ⟨hs.2.2.2.1 0 (fun z a b => (hr' z a b).1) z, hs.2.2.2.2 1 (fun z a b => (hr' z a b).2) z⟩
  set N := Fintype.card Z with hN_def
  have hN : 0 < N := Fintype.card_pos
  set e := Fintype.equivFin Z with he
  refine ⟨N * (640 * R + 2), by positivity, ?_⟩
  intro ε hε
  set ε' := min (ε / (2 * R)) (1 / 8) with hε'_def
  have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'1 : ε' < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'R : 2 * R * ε' ≤ ε := by
    have := min_le_left (ε / (2 * R)) (1 / 8)
    rw [← hε'_def, le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨β, C, lam₁, hβ, hC, hlam₁, hhol⟩ := discValue_holder_at_zero Γ
  set V : Z → ℝ := fun z => (Γ.limValue z - rmin) / R with hV
  have hlam1' : 0 < min lam₁ 1 := lt_min hlam₁ one_pos
  have hw : ∀ lam : ℝ, 0 < lam → lam < min lam₁ 1 → ∀ z,
      |(fun lam z => Γ'.discValue lam z) lam z - V z| ≤ C * lam ^ β := by
    intro lam h0 h1 z
    show |Γ'.discValue lam z - V z| ≤ C * lam ^ β
    rw [hΓ', discValue_normGame Γ rmin R hR lam h0 (h1.trans_le (min_le_right _ _)).le z]
    have : (Γ.discValue lam z - rmin) / R - V z = (Γ.discValue lam z - Γ.limValue z) / R := by
      simp only [hV]; ring
    rw [this, abs_div, abs_of_pos hR, div_le_iff₀ hR]
    have h := hhol lam h0 (h1.trans_le (min_le_left _ _)) z
    have : 0 ≤ C * lam ^ β := by positivity
    nlinarith
  have hV0 : ∀ z, 0 ≤ V z := by
    intro z
    simp only [hV]
    apply div_nonneg _ hR.le
    by_contra hneg
    push Not at hneg
    have hδ : 0 < rmin - Γ.limValue z := by linarith
    have ht : Tendsto (fun lam : ℝ => C * lam ^ β) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun lam : ℝ => lam ^ β) (𝓝 0) (𝓝 0) := by
        have := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).tendsto
        rwa [Real.zero_rpow hβ.ne'] at this
      have := h0.const_mul C
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), C * lam ^ β < rmin - Γ.limValue z ∧
        lam ∈ Set.Ioo 0 (min lam₁ 1) :=
      (ht.eventually (gt_mem_nhds hδ)).and (Ioo_mem_nhdsGT hlam1')
    obtain ⟨lam, h1, h2, h3⟩ := hev.exists
    have hh := hhol lam h2 (h3.trans_le (min_le_left _ _)) z
    have hge := (discValue_spec Γ lam h2 (h3.le.trans (min_le_right _ _))).2.2.2.1 rmin hlo z
    have := (abs_le.1 hh).2
    linarith
  obtain ⟨M₁, hM₁0, hM₁⟩ := lamLog_value_conditions (fun lam z => Γ'.discValue lam z) V β C
    (min lam₁ 1) hβ hC hlam1' hw ε' hε'0 hε'1
  obtain ⟨M₀, hM₀0, hGA⟩ := general_payoff_bound Γ' hr' hv01' ε' hε'0 hε'1
  set M := max (max M₀ M₁) 4 with hM_def
  have hM4 : 4 ≤ M := le_max_right _ _
  have hMM₀ : M₀ ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hMM₁ : M₁ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hxex : ∀ lam : ℝ, ∃ x : Z → PMF I, 0 < lam → lam < 1 → Γ'.IsDiscOptimalStationary lam x := by
    intro lam
    by_cases h : 0 < lam ∧ lam < 1
    · obtain ⟨x, hx⟩ := (discValue_spec Γ' lam h.1 h.2.le).2.2.1
      exact ⟨x, fun _ _ => hx⟩
    · exact ⟨fun _ => PMF.pure (Classical.arbitrary I), fun h0 h1 => absurd ⟨h0, h1⟩ h⟩
  choose x hx using hxex
  let enc : ℕ → Z → ℕ := fun k z => 1 + k * N + ((e z : Fin N) : ℕ)
  let κ : ℕ → ℕ := fun m => if m = 0 then 0 else (m - 1) / N
  let zh : ℕ → Z := fun m => e.symm ⟨(m - 1) % N, Nat.mod_lt _ hN⟩
  let xhat : Z → ℕ → I → J → ℝ := fun _ m a b => if m = 0 then 1 else Γ'.r (zh m) a b
  have henc0 : ∀ k z, enc k z ≠ 0 := fun k z => by simp [enc]
  have hencsub : ∀ k z, enc k z - 1 = ((e z : Fin N) : ℕ) + k * N := fun k z => by
    simp only [enc]; omega
  have hκenc : ∀ k z, κ (enc k z) = k := by
    intro k z
    simp only [κ, henc0 k z, if_false, hencsub]
    rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (e z).isLt, zero_add]
  have hzh : ∀ k z, zh (enc k z) = z := by
    intro k z
    simp only [zh, hencsub]
    have : (⟨(((e z : Fin N) : ℕ) + k * N) % N, Nat.mod_lt _ hN⟩ : Fin N) = e z := by
      ext; simp only [Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt (e z).isLt
    rw [this, Equiv.symm_apply_apply]
  have hκ0 : κ 0 = 0 := by simp [κ]
  have hmem : ∀ m : ℕ, (m : ℝ) ≤ N * ((κ m : ℝ) + 1) := by
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · have h1 := Nat.lt_mul_div_succ (m - 1) hN
      have h2 : m ≤ N * ((m - 1) / N + 1) := by omega
      simp only [κ, hm, if_false]
      exact_mod_cast h2
  have hx01 : ∀ z m a b, 0 ≤ xhat z m a b ∧ xhat z m a b ≤ 1 := by
    intro z m a b
    by_cases hm : m = 0
    · simp [xhat, hm]
    · simp only [xhat, hm, if_false]; exact hr' _ _ _
  have hxenc : ∀ k z a b, xhat z (enc k z) a b = Γ'.r z a b := by
    intro k z a b; simp only [xhat, henc0 k z, if_false, hzh]
  have hxm1 : ∀ z a b, Γ'.r z a b ≤ xhat z 0 a b := by
    intro z a b; simp only [xhat, if_true]; exact (hr' z a b).2
  have hγ' : 1 < gammaEps ε' := by unfold gammaEps; linarith [div_pos hε'0 (by norm_num : (0:ℝ) < 9)]
  have hlogγ : 0 < Real.log (gammaEps ε') := Real.log_pos hγ'
  have hK₁ : 0 < 4 / Real.log (gammaEps ε') := div_pos (by norm_num) hlogγ
  let cap : ℕ → ℕ := fun t => ⌊4 / Real.log (gammaEps ε') * Real.log (t : ℝ)⌋₊
  let σm : MemoryProcess Z I J ℕ := fun t m a b z' =>
    (levelLaw ε' M (κ m) (xhat z' m a b - Γ'.discValue (lamLog (sOf ε' M (κ m))) z' + ε' / 2)).map
      (fun k' => enc (min k' (cap (t + 1))) z')
  let σα : StationaryMemStrategy Z I ℕ := fun z m => x (lamLog (sOf ε' M (κ m))) z
  set nε : ℝ := max (72 / (ε' ^ 2 * lamLog M)) 1 with hnε_def
  have hlamM := lamLog_mem M hM4
  refine ⟨σm, σα, N * (4 / Real.log (gammaEps ε') + 2), nε,
    mul_pos (Nat.cast_pos.2 hN) (add_pos hK₁ two_pos),
    lt_of_lt_of_le one_pos (le_max_right _ _), ?_, ?_⟩
  · 
    intro hε1
    have hlb : ε' / 10 ≤ Real.log (gammaEps ε') := by
      have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < gammaEps ε')
      have : ε' / 10 ≤ 1 - (gammaEps ε')⁻¹ := by
        unfold gammaEps
        rw [show (1 : ℝ) - (1 + ε' / 9)⁻¹ = ε' / (9 + ε') by field_simp; ring]
        exact div_le_div_of_nonneg_left hε'0.le (by linarith) (by linarith)
      linarith
    have hε16 : ε ≤ 16 * R * ε' := by
      rcases min_choice (ε / (2 * R)) (1 / 8) with h | h
      · rw [← hε'_def] at h; rw [h]; field_simp; nlinarith
      · rw [← hε'_def] at h; rw [h]; nlinarith
    have h4 : 4 / Real.log (gammaEps ε') ≤ 640 * R / ε := by
      calc 4 / Real.log (gammaEps ε') ≤ 4 / (ε' / 10) := by gcongr
        _ = 40 / ε' := by field_simp; norm_num
        _ ≤ 640 * R / ε := by
          rw [div_le_div_iff₀ hε'0 hε]; nlinarith
    rw [le_div_iff₀ hε]
    have hNr : (0 : ℝ) ≤ N := by positivity
    have h5 : 4 / Real.log (gammaEps ε') * ε ≤ 640 * R := by
      rwa [le_div_iff₀ hε] at h4
    nlinarith
  intro τ z₁
  set upd₁ := Γ'.encUpdate ε' M lamLog κ enc xhat with hupd₁
  set act := StochasticGame.encAct ε' M lamLog κ x with hact
  set upd₂ : ℕ → Z → ℕ → I → J → Z → PMF ℕ := fun t _ m a b z' => σm t m a b z' with hupd₂
  have hP₂ : Γ.strictPlayMeasure 0 σm σα.toStrategy τ z₁ = Γ'.playMeasure 0 upd₂ act τ z₁ := by
    rw [hΓ', playMeasure_normGame]; rfl
  rw [hP₂]
  set P₁ := Γ'.playMeasure 0 upd₁ act τ z₁ with hP₁
  set P₂ := Γ'.playMeasure 0 upd₂ act τ z₁ with hP₂'
  haveI : IsProbabilityMeasure P₁ := Infra.isProbabilityMeasure_playMeasure _ _ _ _ _ _
  haveI : IsProbabilityMeasure P₂ := Infra.isProbabilityMeasure_playMeasure _ _ _ _ _ _
  have hdrift : ∀ z m a b z', xhat z m a b -
      Γ'.discValue (lamLog (sOf ε' M (κ m))) z' + ε' / 2 ≤ 2 := by
    intro z m a b z'
    have hs := lamLog_mem (sOf ε' M (κ m)) (hM4.trans (sOf_ge ε' M hε'0 (by linarith) _))
    have := (hv01' _ hs.1 hs.2 z').1
    linarith [(hx01 z m a b).2]
  have hGM := (general_memory_bound Γ' ε' M hε'0 (by linarith) lamLog κ enc xhat hκenc hdrift 0 hκ0
    act τ z₁ P₁ rfl).2
  have hupd : ∀ t z m a b z', ∃ L : PMF ℕ, upd₁ t z m a b z' = L.map (fun k => enc k z') ∧
      upd₂ t z m a b z' = L.map (fun k => enc (min k (cap (t + 1))) z') :=
    fun t z m a b z' => ⟨_, rfl, rfl⟩
  have hstep : ∀ t h cur (f : Stage Z ℕ I J → ℝ), (∀ y, 0 ≤ f y ∧ f y ≤ 1) →
      (∀ y, cap (t + 1) < κ y.m → f y = 0) →
      ∫ y, f y ∂(Γ'.stepPMF upd₁ act τ t h cur).toMeasure ≤
        ∫ y, f y ∂(Γ'.stepPMF upd₂ act τ t h cur).toMeasure :=
    fun t h cur f hf01 hf0 => step_compare Γ' upd₁ upd₂ act τ κ cap enc hκenc hupd t h cur f hf01 hf0
  have hsupp₁ : ∀ᵐ ω ∂P₁, ∀ t, 1 ≤ t → κ (memAt ω t) ≤ t - 1 :=
    ae_level_le Γ' upd₁ act τ z₁ κ 0 hκ0 (fun t z m a b z' m' hm' => by
      change m' ∈ ((levelLaw ε' M (κ m) (xhat z m a b -
          Γ'.discValue (lamLog (sOf ε' M (κ m))) z' + ε' / 2)).map (fun k => enc k z')).support at hm'
      rw [PMF.support_map] at hm'
      obtain ⟨k', hk', rfl⟩ := hm'
      rw [hκenc]
      exact levelLaw_support _ _ _ _ _ hk')
  have hsupp₂ := ae_level_cap Γ' upd₂ act τ z₁ κ cap 0 (fun t z m a b z' m' hm' => by
      change m' ∈ ((levelLaw ε' M (κ m) (xhat z' m a b -
          Γ'.discValue (lamLog (sOf ε' M (κ m))) z' + ε' / 2)).map
            (fun k => enc (min k (cap (t + 1))) z')).support at hm'
      rw [PMF.support_map] at hm'
      obtain ⟨k', -, rfl⟩ := hm'
      rw [hκenc]
      exact min_le_right _ _)
  refine ⟨?_, ?_⟩
  · intro n hn
    have hn1' : (1 : ℝ) ≤ n := (le_max_right _ _).trans hn
    have hn1 : 1 ≤ n := by exact_mod_cast hn1'
    obtain ⟨h23, h24, h22⟩ := hGA M hMM₀ (hM₁ M hMM₁).1 V hV0 (hM₁ M hMM₁).2 x
      (fun lam h0 h1 => hx lam h0 h1) κ enc xhat 0 hκenc hκ0 hx01 hxenc hxm1 τ z₁ P₁ rfl n hn1
    have hnbig : 72 / (ε' ^ 2 * lamLog M) ≤ n := (le_max_left _ _).trans hn
    have h9 : 9 / (n * ε' * lamLog M) ≤ ε' / 8 := by
      have hn0 : (0:ℝ) < n := by linarith
      rw [div_le_iff₀ (mul_pos (mul_pos hn0 hε'0) hlamM.1)]
      rw [div_le_iff₀ (mul_pos (pow_pos hε'0 2) hlamM.1)] at hnbig
      nlinarith
    have hg1 : V z₁ - ε' ≤ gammaN Γ' P₁ n := by linarith
    have hgc := gamma_compare Γ' hr' upd₁ upd₂ act τ z₁ κ cap hstep n hn1
    have htail : ∑ t ∈ Icc 1 n, P₁.real {ω | cap t < κ (memAt ω t)} ≤
        2 * Real.log (gammaEps ε') :=
      tail_sum P₁ (gammaEps ε') M hγ' (by linarith) κ hGM hsupp₁ n
    have hlog9 : Real.log (gammaEps ε') ≤ ε' / 9 := by
      have := Real.log_le_sub_one_of_pos (show 0 < gammaEps ε' by linarith)
      unfold gammaEps at this ⊢; linarith
    have hg2 : V z₁ - ε' - 2 * (ε' / 9) ≤ gammaN Γ' P₂ n := by linarith
    have hg := gammaN_norm Γ rmin R hR P₂ 1 (fun z a b => by
      rw [abs_le]; exact ⟨by linarith [(hr' z a b).1], (hr' z a b).2⟩) n hn1
    rw [hg]
    have : Γ.limValue z₁ = R * V z₁ + rmin := by simp only [hV]; field_simp; ring
    rw [this]
    have h3 := mul_le_mul_of_nonneg_left hg2 hR.le
    have hRε : 0 ≤ R * ε' := by positivity
    have h4 : R * (V z₁ - ε' - 2 * (ε' / 9)) = R * V z₁ - (11 / 9) * (R * ε') := by ring
    rw [h4] at h3
    linarith
  · filter_upwards [hsupp₂] with ω hω
    obtain ⟨h0, hs⟩ := hω
    intro n hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 1 := by omega
      subst this
      simp [memAt, h0]
    · obtain ⟨a, rfl⟩ : ∃ a, n = a + 2 := ⟨n - 2, by omega⟩
      have hm : memAt ω (a + 2) = (ω (a + 1)).m := rfl
      have hκc := hs a
      have hn2 : (2 : ℝ) ≤ ((a + 2 : ℕ) : ℝ) := by push_cast; linarith [(a.cast_nonneg : (0:ℝ) ≤ a)]
      have hlog2 : 1 / 2 < Real.log ((a + 2 : ℕ) : ℝ) := by
        have := Real.log_two_gt_d9
        have : Real.log 2 ≤ Real.log ((a + 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) hn2
        linarith
      have hcap : (cap (a + 2) : ℝ) ≤ 4 / Real.log (gammaEps ε') * Real.log ((a + 2 : ℕ) : ℝ) :=
        Nat.floor_le (by positivity)
      have hκR : (κ (ω (a + 1)).m : ℝ) ≤ cap (a + 2) := by exact_mod_cast hκc
      have h1 := hmem (ω (a + 1)).m
      rw [hm]
      have hNr : (0 : ℝ) < N := by exact_mod_cast hN
      exact mem_bound_arith _ hNr _ _ _ _ _ hlog2 hcap hκR h1
end COR1
end StochGameMemory


open MeasureTheory ProbabilityTheory Filter StochGameMemory
theorem solution
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε →
      ∃ (σm : MemoryProcess Z I J ℕ) (σα : StationaryMemStrategy Z I ℕ) (K nε : ℝ),
        0 < K ∧ 0 < nε ∧ (ε < 1 → K ≤ C / ε) ∧
        ∀ (τ : P2Strategy Z ℕ I J) (z₁ : Z),
          (∀ n : ℕ, nε ≤ n →
            Γ.limValue z₁ - ε ≤ gammaN Γ (Γ.strictPlayMeasure 0 σm σα.toStrategy τ z₁) n) ∧
          (∀ᵐ ω ∂(Γ.strictPlayMeasure 0 σm σα.toStrategy τ z₁),
            ∀ n : ℕ, 1 ≤ n → ((memAt ω n : ℕ) : ℝ) ≤ K * Real.log n) :=
  StochGameMemory.COR1.main Γ
