-- Prove2me | solution 1 for StochGameMemory.pure_mixture_gamma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:37:41.188475+00:00
-- url     : https://prove2.me/submissions/64a6cc7c-8a84-466c-95c1-9616b4088e49

import Mathlib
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
namespace Kuhn
open Classical StochasticGame Infra InfraAux
variable {Z I J Mem : Type*} [Fintype Z] [Fintype I] [Fintype J] [Countable Mem]
def consL {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (L : List (Stage Z Mem I J)) : Prop :=
  ∀ s (hs : s < L.length), (L.get ⟨s, hs⟩).j = τs i (s + 1) (L.get ⟨s, hs⟩).z (L.get ⟨s, hs⟩).m
noncomputable def tauMix {k : ℕ} (hk : 0 < k) (τs : Fin k → ℕ → Z → Mem → J) :
    P2Strategy Z Mem I J :=
  fun h => if hC : (univ.filter (fun i => consL τs i h.1)).Nonempty then
      (PMF.uniformOfFinset _ hC).map (fun i => τs i (h.1.length + 1) h.2.1 h.2.2)
    else PMF.pure (τs ⟨0, hk⟩ (h.1.length + 1) h.2.1 h.2.2)
noncomputable def pureS {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) :
    P2Strategy Z Mem I J :=
  fun h => PMF.pure (τs i (h.1.length + 1) h.2.1 h.2.2)
noncomputable def Cset {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) : Finset (Fin k) :=
  univ.filter (fun i => ∀ j : Iic a, (p j).j = τs i (j.1 + 1) (p j).z (p j).m)
noncomputable def wt {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) : ℝ :=
  if i ∈ Cset τs a p then (k : ℝ) / (Cset τs a p).card else 0
def extP {a : ℕ} (p : (n : Iic a) → Stage Z Mem I J) (y : Stage Z Mem I J) :
    (n : Iic (a + 1)) → Stage Z Mem I J :=
  fun j => if h : j.1 ≤ a then p ⟨j.1, mem_Iic.2 h⟩ else y
lemma frestrict_succ (ω : Play Z Mem I J) (a : ℕ) :
    Preorder.frestrictLe (a + 1) ω = extP (Preorder.frestrictLe a ω) (ω (a + 1)) := by
  funext j
  simp only [extP, Preorder.frestrictLe_apply]
  split_ifs with h
  · rfl
  · have := mem_Iic.1 j.2
    have : j.1 = a + 1 := by omega
    rw [this]
lemma frestrict_zero (ω : Play Z Mem I J) :
    Preorder.frestrictLe 0 ω = fun _ => ω 0 := by
  funext j
  have : j.1 = 0 := by have := mem_Iic.1 j.2; omega
  simp [Preorder.frestrictLe_apply, this]
lemma wt_nonneg {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (a : ℕ) (p : (n : Iic a) → Stage Z Mem I J) :
    0 ≤ wt τs i a p := by
  unfold wt; split_ifs <;> positivity
lemma wt_le {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (a : ℕ) (p : (n : Iic a) → Stage Z Mem I J) :
    wt τs i a p ≤ k := by
  unfold wt; split_ifs with h
  · have : (1 : ℝ) ≤ (Cset τs a p).card := by
      exact_mod_cast Finset.card_pos.2 ⟨i, h⟩
    rw [div_le_iff₀ (by linarith)]; nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  · positivity
lemma Cset_succ {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) (y : Stage Z Mem I J) :
    Cset τs (a + 1) (extP p y) = (Cset τs a p).filter (fun i => y.j = τs i (a + 2) y.z y.m) := by
  ext i
  simp only [Cset, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · have := h ⟨j.1, mem_Iic.2 (by have := mem_Iic.1 j.2; omega)⟩
      simpa [extP, mem_Iic.1 j.2] using this
    · have := h ⟨a + 1, mem_Iic.2 le_rfl⟩
      simpa [extP] using this
  · rintro ⟨h1, h2⟩ j
    by_cases hj : j.1 ≤ a
    · have := h1 ⟨j.1, mem_Iic.2 hj⟩
      simpa [extP, hj] using this
    · have : j.1 = a + 1 := by have := mem_Iic.1 j.2; omega
      have hj' : ¬ (a + 1 ≤ a) := by omega
      simp only [extP, this, hj', dif_neg, not_false_eq_true]
      exact h2
lemma consL_ofFn {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) :
    consL τs i (List.ofFn (fun j : Fin (a + 1) => p ⟨j.1, mem_Iic.2 (Nat.lt_succ_iff.mp j.2)⟩)) ↔
      i ∈ Cset τs a p := by
  simp only [consL, Cset, mem_filter, mem_univ, true_and, List.length_ofFn, List.get_ofFn]
  constructor
  · intro h j
    exact h j.1 (Nat.lt_succ_iff.mpr (mem_Iic.1 j.2))
  · intro h s hs
    exact h ⟨s, _⟩
lemma consL_nil {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) :
    consL τs i ([] : List (Stage Z Mem I J)) := by
  intro s hs; simp at hs
lemma sum_pure {β : Type*} [Fintype β] (c : β) (X : β → ℝ) :
    ∑ b, (PMF.pure c b).toReal * X b = X c := by
  rw [Finset.sum_eq_single c]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp
lemma sum_mix {k : ℕ} {β : Type*} [Fintype β] (C : Finset (Fin k)) (hC : C.Nonempty)
    (g : Fin k → β) (X : β → ℝ) :
    ∑ b, (((PMF.uniformOfFinset C hC).map g) b).toReal * X b =
      (1 / (C.card : ℝ)) * ∑ i ∈ C, X (g i) := by
  have hmap : ∀ b, (((PMF.uniformOfFinset C hC).map g) b).toReal =
      ∑ i ∈ C, if g i = b then (1 / (C.card : ℝ)) else 0 := by
    intro b
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · rw [← Finset.sum_subset (Finset.subset_univ C)]
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [PMF.uniformOfFinset_apply_of_mem (hs := hC) hi]
        by_cases h : g i = b
        · simp [h, eq_comm]
        · simp [h, Ne.symm h]
      · intro i _ hi
        rw [PMF.uniformOfFinset_apply_of_notMem (hs := hC) hi]; simp
    · intro i _; split_ifs <;> simp [PMF.uniformOfFinset_apply]; split_ifs <;> simp [hC.ne_empty]
  simp_rw [hmap, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_eq]; simp
def hlist {a : ℕ} (p : (n : Iic a) → Stage Z Mem I J) : List (Stage Z Mem I J) :=
  List.ofFn (fun j : Fin (a + 1) => p ⟨j.1, mem_Iic.2 (Nat.lt_succ_iff.mp j.2)⟩)
lemma hlist_length {a : ℕ} (p : (n : Iic a) → Stage Z Mem I J) : (hlist p).length = a + 1 := by
  simp [hlist]
lemma filter_cons_eq {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) :
    univ.filter (fun i => consL τs i (hlist p)) = Cset τs a p := by
  ext i; simp only [mem_filter, mem_univ, true_and]; exact consL_ofFn τs i a p
lemma wt_succ_zero {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) (hi : i ∉ Cset τs a p) (y : Stage Z Mem I J) :
    wt τs i (a + 1) (extP p y) = 0 := by
  unfold wt; rw [if_neg]; rw [Cset_succ]; intro h; exact hi (mem_filter.1 h).1
lemma inner_eq {k : ℕ} (hk : 0 < k) (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) (z' : Z) (m' : Mem) (a' : I) (F' : Stage Z Mem I J → ℝ) :
    (∑ b, (pureS τs i (hlist p, z', m') b).toReal * F' (Stage.mk z' m' a' b)) * wt τs i a p =
      ∑ b, (tauMix hk τs (hlist p, z', m') b).toReal *
        (F' (Stage.mk z' m' a' b) * wt τs i (a + 1) (extP p (Stage.mk z' m' a' b))) := by
  by_cases hi : i ∈ Cset τs a p
  · set C := Cset τs a p with hCdef
    have hC : (univ.filter (fun i => consL τs i (hlist p))).Nonempty := by
      rw [filter_cons_eq]; exact ⟨i, hi⟩
    have hpure : pureS τs i (hlist p, z', m') = PMF.pure (τs i (a + 2) z' m') := by
      simp [pureS, hlist_length]
    have hmix : tauMix hk τs (hlist p, z', m') =
        (PMF.uniformOfFinset _ hC).map (fun i => τs i (a + 2) z' m') := by
      simp only [tauMix, dif_pos hC, hlist_length]
    rw [hpure, sum_pure, hmix, sum_mix]
    set g : Fin k → J := fun i => τs i (a + 2) z' m' with hg
    have hfil : univ.filter (fun i => consL τs i (hlist p)) = C := filter_cons_eq τs a p
    rw [hfil]
    have hterm : ∀ i' ∈ C, F' (Stage.mk z' m' a' (g i')) *
        wt τs i (a + 1) (extP p (Stage.mk z' m' a' (g i'))) =
        if g i' = g i then F' (Stage.mk z' m' a' (g i)) *
          ((k : ℝ) / (C.filter (fun i'' => g i' = g i'')).card) else 0 := by
      intro i' _
      have hF : (Cset τs a p).filter (fun i'' => (Stage.mk z' m' a' (g i')).j =
          τs i'' (a + 2) (Stage.mk z' m' a' (g i')).z (Stage.mk z' m' a' (g i')).m) =
          C.filter (fun i'' => g i' = g i'') := rfl
      have hm : i ∈ C.filter (fun i'' => g i' = g i'') ↔ g i' = g i := by
        simp [mem_filter, hi, eq_comm]
      unfold wt; rw [Cset_succ, hF]
      by_cases h : g i' = g i
      · rw [if_pos (hm.2 h), if_pos h, h]
      · rw [if_neg (fun h' => h (hm.1 h')), if_neg h, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hcount : ∀ c : ℝ, ∑ i' ∈ C, (if g i' = g i then c else 0) =
        ((C.filter (fun i' => g i' = g i)).card : ℝ) * c := by
      intro c; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hcongr : ∑ i' ∈ C, (if g i' = g i then F' (Stage.mk z' m' a' (g i)) *
          ((k : ℝ) / (C.filter (fun i'' => g i' = g i'')).card) else 0) =
        ∑ i' ∈ C, (if g i' = g i then F' (Stage.mk z' m' a' (g i)) *
          ((k : ℝ) / (C.filter (fun i'' => g i = g i'')).card) else 0) := by
      refine Finset.sum_congr rfl (fun i' _ => ?_)
      split_ifs with h
      · rw [h]
      · rfl
    rw [hcongr, hcount]
    have hD : (C.filter (fun i'' => g i = g i'')) = C.filter (fun i' => g i' = g i) := by
      ext j; simp [eq_comm]
    rw [hD]
    have hpos : (0 : ℝ) < (C.filter (fun i' => g i' = g i)).card := by
      exact_mod_cast Finset.card_pos.2 ⟨i, by simp [mem_filter, hi]⟩
    unfold wt; rw [if_pos hi]
    field_simp
    rfl
  · have h0 : wt τs i a p = 0 := by unfold wt; rw [if_neg hi]
    rw [h0, mul_zero]
    symm
    refine Finset.sum_eq_zero (fun b _ => ?_)
    rw [wt_succ_zero τs i a p hi, mul_zero, mul_zero]
lemma base_eq {k : ℕ} (hk : 0 < k) (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (z₁ : Z) (m₁ : Mem)
    (a' : I) (F : Stage Z Mem I J → ℝ) :
    ∑ b, (pureS τs i (([] : List (Stage Z Mem I J)), z₁, m₁) b).toReal * F (Stage.mk z₁ m₁ a' b) =
      ∑ b, (tauMix hk τs (([] : List (Stage Z Mem I J)), z₁, m₁) b).toReal *
        (F (Stage.mk z₁ m₁ a' b) * wt τs i 0 (fun _ => Stage.mk z₁ m₁ a' b)) := by
  have hC : (univ.filter (fun i => consL τs i ([] : List (Stage Z Mem I J)))).Nonempty :=
    ⟨i, by simp [consL_nil]⟩
  have hfil : univ.filter (fun i => consL τs i ([] : List (Stage Z Mem I J))) = univ := by
    ext j; simp [consL_nil]
  have hpure : pureS τs i (([] : List (Stage Z Mem I J)), z₁, m₁) = PMF.pure (τs i 1 z₁ m₁) := by
    simp [pureS]
  have hmix : tauMix hk τs (([] : List (Stage Z Mem I J)), z₁, m₁) =
      (PMF.uniformOfFinset _ hC).map (fun i => τs i 1 z₁ m₁) := by
    simp only [tauMix, dif_pos hC, List.length_nil]
  rw [hpure, sum_pure, hmix, sum_mix, hfil]
  set g : Fin k → J := fun i => τs i 1 z₁ m₁ with hg
  have hterm : ∀ i' ∈ (univ : Finset (Fin k)), F (Stage.mk z₁ m₁ a' (g i')) *
      wt τs i 0 (fun _ => Stage.mk z₁ m₁ a' (g i')) =
      if g i' = g i then F (Stage.mk z₁ m₁ a' (g i)) *
        ((k : ℝ) / ((univ : Finset (Fin k)).filter (fun i' => g i' = g i)).card) else 0 := by
    intro i' _
    have hF : Cset τs 0 (fun _ => Stage.mk z₁ m₁ a' (g i')) =
        (univ : Finset (Fin k)).filter (fun i'' => g i' = g i'') := by
      ext j; simp only [Cset, mem_filter, mem_univ, true_and]
      constructor
      · intro h; exact h ⟨0, by simp⟩
      · intro h jj
        have : jj.1 = 0 := by have := mem_Iic.1 jj.2; omega
        rw [this]; exact h
    have hm : i ∈ (univ : Finset (Fin k)).filter (fun i'' => g i' = g i'') ↔ g i' = g i := by
      simp [mem_filter, eq_comm]
    have hD : (univ : Finset (Fin k)).filter (fun i'' => g i = g i'') =
        (univ : Finset (Fin k)).filter (fun i' => g i' = g i) := by ext j; simp [eq_comm]
    unfold wt; rw [hF]
    by_cases h : g i' = g i
    · rw [if_pos (hm.2 h), if_pos h, h, hD]
    · rw [if_neg (fun h' => h (hm.1 h')), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℝ) < ((univ : Finset (Fin k)).filter (fun i' => g i' = g i)).card := by
    exact_mod_cast Finset.card_pos.2 ⟨i, by simp⟩
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  simp only [Finset.card_univ, Fintype.card_fin]
  field_simp
  rfl
lemma bound_wt {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (i : Fin k) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) (x C : ℝ) (hx : |x| ≤ C) :
    |x * wt τs i a p| ≤ |C| * k := by
  rw [abs_mul, abs_of_nonneg (wt_nonneg τs i a p)]
  exact mul_le_mul (hx.trans (le_abs_self C)) (wt_le τs i a p) (wt_nonneg τs i a p) (abs_nonneg C)
theorem claim (Γ : StochasticGame Z I J) (m₁ : Mem) (σm : MemoryProcess Z I J Mem)
    (σα : MemStrategy Z I Mem) (z₁ : Z) {k : ℕ} (hk : 0 < k) (τs : Fin k → ℕ → Z → Mem → J)
    (i : Fin k) : ∀ (a : ℕ) (F : ((n : Iic a) → Stage Z Mem I J) → ℝ) (C : ℝ),
      (∀ p, |F p| ≤ C) →
      ∫ ω, F (Preorder.frestrictLe a ω)
          ∂(Γ.playMeasure m₁ (fun t _ m a b z' => σm t m a b z') σα (pureS τs i) z₁) =
        ∫ ω, F (Preorder.frestrictLe a ω) * wt τs i a (Preorder.frestrictLe a ω)
          ∂(Γ.playMeasure m₁ (fun t _ m a b z' => σm t m a b z') σα (tauMix hk τs) z₁) := by
  intro a
  induction a with
  | zero =>
    intro F C hF
    simp_rw [frestrict_zero]
    rw [integral_coord_zero (f := fun y => F (fun _ => y)) (C := C) (hf := fun y => hF _),
      integral_coord_zero (f := fun y => F (fun _ => y) * wt τs i 0 (fun _ => y)) (C := |C| * k)
        (hf := fun y => bound_wt τs i 0 _ _ C (hF _)),
      integral_initPMF (f := fun y => F (fun _ => y)) (C := C) (hf := fun y => hF _),
      integral_initPMF (f := fun y => F (fun _ => y) * wt τs i 0 (fun _ => y)) (C := |C| * k)
        (hf := fun y => bound_wt τs i 0 _ _ C (hF _))]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    congr 1
    exact base_eq hk τs i z₁ m₁ a' (fun y => F (fun _ => y))
  | succ a ih =>
    intro F C hF
    simp_rw [frestrict_succ]
    set U : ℕ → Z → Mem → I → J → Z → PMF Mem := fun t _ m a b z' => σm t m a b z' with hU
    rw [integral_step Γ m₁ U σα (pureS τs i) z₁ a (fun p y => F (extP p y)) C (fun p y => hF _),
      integral_step Γ m₁ U σα (tauMix hk τs) z₁ a
        (fun p y => F (extP p y) * wt τs i (a + 1) (extP p y)) (|C| * k)
        (fun p y => bound_wt τs i _ _ _ C (hF _))]
    let H : ((n : Iic a) → Stage Z Mem I J) → ℝ := fun p =>
      ∫ y, F (extP p y) ∂(Γ.stepPMF U σα (pureS τs i) (a + 1) (hlist p) (p ⟨a, mem_Iic.2 le_rfl⟩)).toMeasure
    have hH : ∀ p, |H p| ≤ C := fun p => abs_integral_le _ _ C (fun y => hF _)
    have e1 := ih H C hH
    refine e1.trans ?_
    congr 1; funext ω
    set p := Preorder.frestrictLe a ω with hp
    show H p * wt τs i a p = ∫ y, F (extP p y) * wt τs i (a + 1) (extP p y)
      ∂(Γ.stepPMF U σα (tauMix hk τs) (a + 1) (hlist p) (p ⟨a, mem_Iic.2 le_rfl⟩)).toMeasure
    simp only [H]
    rw [integral_stepPMF (f := fun y => F (extP p y)) (C := C) (hf := fun y => hF _),
      integral_stepPMF (f := fun y => F (extP p y) * wt τs i (a + 1) (extP p y)) (C := |C| * k)
        (hf := fun y => bound_wt τs i _ _ _ C (hF _))]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun z' _ => ?_)
    rw [mul_assoc]; congr 1
    rw [← tsum_mul_right]
    congr 1; funext m'
    rw [mul_assoc]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [mul_assoc]; congr 1
    exact inner_eq hk τs i a p z' m' a' (fun y => F (extP p y))
lemma sum_wt_le {k : ℕ} (τs : Fin k → ℕ → Z → Mem → J) (a : ℕ)
    (p : (n : Iic a) → Stage Z Mem I J) : ∑ i, wt τs i a p ≤ k := by
  simp only [wt]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Cset τs a p).card with h | h
  · rw [h]; simp
  · have : ((Cset τs a p).card : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    rw [mul_div_cancel₀ _ this]
theorem gamma_mix (Γ : StochasticGame Z I J) (m₁ : Mem) (σm : MemoryProcess Z I J Mem)
    (σα : MemStrategy Z I Mem) (z₁ : Z) {k : ℕ} (hk : 0 < k) (τs : Fin k → ℕ → Z → Mem → J)
    (n : ℕ) :
    gammaN Γ (Γ.strictPlayMeasure m₁ σm σα (tauMix hk τs) z₁) n =
      (1 / (k : ℝ)) * ∑ i, gammaN Γ (Γ.strictPlayMeasure m₁ σm σα (pureS τs i) z₁) n := by
  set R : ℝ := ∑ x : Z × I × J, |Γ.r x.1 x.2.1 x.2.2| with hR
  let G : ((t : Iic n) → Stage Z Mem I J) → ℝ := fun p =>
    (1 / (n : ℝ)) * ∑ t ∈ Icc 1 n,
      Γ.r (p ⟨min (t - 1) n, mem_Iic.2 (min_le_right _ _)⟩).z
        (p ⟨min (t - 1) n, mem_Iic.2 (min_le_right _ _)⟩).i
        (p ⟨min (t - 1) n, mem_Iic.2 (min_le_right _ _)⟩).j
  have hG : ∀ ω : Play Z Mem I J, avgPayoff Γ ω n = G (Preorder.frestrictLe n ω) := by
    intro ω
    simp only [avgPayoff, G, stagePayoff]
    congr 1
    refine Finset.sum_congr rfl (fun t ht => ?_)
    have : min (t - 1) n = t - 1 := min_eq_left (by have := (mem_Icc.1 ht).2; omega)
    simp only [Preorder.frestrictLe_apply, this]
  have hrB : ∀ z a b, |Γ.r z a b| ≤ R := fun z a b =>
    Finset.single_le_sum (f := fun x : Z × I × J => |Γ.r x.1 x.2.1 x.2.2|)
      (fun _ _ => abs_nonneg _) (mem_univ (z, a, b))
  have hGb : ∀ p, |G p| ≤ n * R := by
    intro p
    simp only [G]
    rw [abs_mul]
    have h1 : |1 / (n : ℝ)| ≤ 1 := by
      rcases Nat.eq_zero_or_pos n with h | h
      · simp [h]
      · rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast h)]
        exact_mod_cast h
    have h2 : |∑ t ∈ Icc 1 n, Γ.r (p ⟨min (t - 1) n, mem_Iic.2 (min_le_right _ _)⟩).z
        (p ⟨min (t - 1) n, mem_Iic.2 (min_le_right _ _)⟩).i
        (p ⟨min (t - 1) n, mem_Iic.2 (min_le_right _ _)⟩).j| ≤ n * R :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun t _ => hrB _ _ _).trans (le_of_eq (by simp)))
    calc _ ≤ 1 * (n * R) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = n * R := one_mul _
  set U : ℕ → Z → Mem → I → J → Z → PMF Mem := fun t _ m a b z' => σm t m a b z' with hU
  set Pm := Γ.playMeasure m₁ U σα (tauMix hk τs) z₁ with hPm
  have hc : ∀ i, ∫ ω, G (Preorder.frestrictLe n ω) ∂(Γ.playMeasure m₁ U σα (pureS τs i) z₁) =
      ∫ ω, G (Preorder.frestrictLe n ω) * wt τs i n (Preorder.frestrictLe n ω) ∂Pm :=
    fun i => claim Γ m₁ σm σα z₁ hk τs i n G (n * R) hGb
  have hint : ∀ i, Integrable (fun ω => G (Preorder.frestrictLe n ω) *
      wt τs i n (Preorder.frestrictLe n ω)) Pm := fun i =>
    integrable_prefix Pm n (fun p => G p * wt τs i n p) _ (fun p => bound_wt τs i n p _ _ (hGb p))
  have hintw : ∀ i, Integrable (fun ω => wt τs i n (Preorder.frestrictLe n ω)) Pm := fun i =>
    integrable_prefix Pm n (fun p => wt τs i n p) k (fun p => by
      rw [abs_of_nonneg (wt_nonneg τs i n p)]; exact wt_le τs i n p)
  have h1 : ∀ i, ∫ ω, wt τs i n (Preorder.frestrictLe n ω) ∂Pm = 1 := by
    intro i
    have := claim Γ m₁ σm σα z₁ hk τs i n (fun _ => 1) 1 (by simp)
    simp only [one_mul] at this
    rw [← this]
    simp
  have hSum : ∫ ω, ∑ i, wt τs i n (Preorder.frestrictLe n ω) ∂Pm = k := by
    rw [integral_finset_sum _ (fun i _ => hintw i)]
    simp [h1]
  have hae : (fun ω => (k : ℝ) - ∑ i, wt τs i n (Preorder.frestrictLe n ω)) =ᵐ[Pm] 0 := by
    refine (integral_eq_zero_iff_of_nonneg (fun ω => sub_nonneg.2 (sum_wt_le τs n _))
      ((integrable_const _).sub (integrable_finset_sum _ (fun i _ => hintw i)))).1 ?_
    rw [integral_sub (integrable_const _) (integrable_finset_sum _ (fun i _ => hintw i)), hSum]
    simp
  simp only [gammaN, StochasticGame.strictPlayMeasure]
  simp_rw [hG]
  rw [← hU, ← hPm]
  simp_rw [hc]
  rw [← integral_finset_sum _ (fun i _ => hint i)]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  calc ∫ ω, G (Preorder.frestrictLe n ω) ∂Pm
      = (1 / (k : ℝ)) * ∫ ω, G (Preorder.frestrictLe n ω) * k ∂Pm := by
        rw [integral_mul_const]; field_simp
    _ = _ := by
        congr 1
        refine integral_congr_ae ?_
        filter_upwards [hae] with ω hω
        simp only [Pi.zero_apply] at hω
        rw [← Finset.mul_sum]
        congr 1
        linarith
end Kuhn
end StochGameMemory
theorem solution
    {Z I J Mem : Type*} [Fintype Z] [Fintype I] [Fintype J] [Countable Mem]
    (Γ : StochGameMemory.StochasticGame Z I J) (m₁ : Mem) (σm : StochGameMemory.MemoryProcess Z I J Mem)
    (σα : StochGameMemory.MemStrategy Z I Mem) (z₁ : Z) (k : ℕ) (hk : 0 < k) (τs : Fin k → ℕ → Z → Mem → J) :
    ∃ τ : StochGameMemory.P2Strategy Z Mem I J, ∀ n : ℕ,
      StochGameMemory.gammaN Γ (Γ.strictPlayMeasure m₁ σm σα τ z₁) n =
        (1 / (k : ℝ)) * ∑ i, StochGameMemory.gammaN Γ (Γ.strictPlayMeasure m₁ σm σα
          (fun h => PMF.pure (τs i (h.1.length + 1) h.2.1 h.2.2)) z₁) n :=
  ⟨StochGameMemory.Kuhn.tauMix hk τs, fun n => StochGameMemory.Kuhn.gamma_mix Γ m₁ σm σα z₁ hk τs n⟩
