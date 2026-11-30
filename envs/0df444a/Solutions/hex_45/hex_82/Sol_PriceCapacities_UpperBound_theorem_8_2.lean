-- Prove2me | solution 1 for PriceCapacities.UpperBound.theorem_8_2
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T23:33:53.449502+00:00
-- url     : https://prove2.me/submissions/3774f3b2-c81b-485c-af25-9a90a82d664c

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_33.hex_08.Thm_PriceCapacities_UpperBound_Support_lemma_7_2
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_7_2)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_4_2)
end CapCoreset
namespace CapCoreset.RefClustering

theorem selected_spec {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (j : Fin A.κ) :
    (∀ s, 0 ≤ A.t j s) ∧ (∀ s, IsBalancedPair (A.part j) (A.rz j)
        (wsum (A.part j) (A.rz j) / mass (A.part j)) (A.B j s)) ∧
      ∑ s, A.t j s = mass (A.part j) ∧
      ∑ s, (A.t j s / mass (A.part j)) • A.B j s = (mass (A.part j))⁻¹ • A.part j := by
  change IsDecomposition (A.part j) (A.rz j) (A.selected j)
  apply Classical.epsilon_spec
  obtain ⟨l, t, B, h⟩ := lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)
  exact ⟨⟨l, t, B⟩, h⟩

end CapCoreset.RefClustering
section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

section wsum

lemma wsum_eq_sum_of_subset (W : WSet X) (f : X → ℝ) {s : Finset X}
    (hs : W.support ⊆ s) : wsum W f = ∑ x ∈ s, W x * f x := by
  unfold wsum
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wsum_zero (f : X → ℝ) : wsum (0 : WSet X) f = 0 := by simp [wsum]

lemma wsum_add (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ + W₂) f = wsum W₁ f + wsum W₂ f := by
  classical
  have h1 := wsum_eq_sum_of_subset (W₁ + W₂) f
    (s := W₁.support ∪ W₂.support) Finsupp.support_add
  have h2 := wsum_eq_sum_of_subset W₁ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_left
  have h3 := wsum_eq_sum_of_subset W₂ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_mul]

lemma wsum_smul (a : ℝ) (W : WSet X) (f : X → ℝ) :
    wsum (a • W) f = a * wsum W f := by
  classical
  rw [wsum_eq_sum_of_subset (a • W) f (s := W.support) Finsupp.support_smul, wsum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

lemma mass_add (W₁ W₂ : WSet X) : mass (W₁ + W₂) = mass W₁ + mass W₂ := wsum_add _ _ _

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

lemma mass_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) :
    mass (∑ a ∈ s, W a) = ∑ a ∈ s, mass (W a) := wsum_finset_sum _ _ _

end wsum

lemma wsum_fsub (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x - g x) = wsum W f - wsum W g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

lemma wsum_fsmul (W : WSet X) (c : ℝ) (f : X → ℝ) :
    wsum W (fun x => c * f x) = c * wsum W f := by
  simp [wsum, Finset.mul_sum, mul_left_comm]

lemma wsum_const (W : WSet X) (c : ℝ) : wsum W (fun _ => c) = c * mass W := by
  simp [wsum, mass, Finset.mul_sum, mul_comm]

lemma wsum_mono {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_eq_sum (W : WSet X) : mass W = ∑ x ∈ W.support, W x := by
  simp [mass, wsum]

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

noncomputable def dualObj (W : WSet X) (D : X → ι → ℝ) (h β : ι → ℝ) : ℝ :=
  wsum W (dualF D β) - ∑ i, h i * β i

lemma mem_tight {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι} :
    i ∈ tight D β x ↔ D x i + β i = dualF D β x := by
  classical simp [tight]

lemma dualF_le (D : X → ι → ℝ) (β : ι → ℝ) (x : X) (i : ι) :
    dualF D β x ≤ D x i + β i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma assignL_le {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι}
    (hi : i ∈ tight D β x) : assignL D β x ≤ D x i :=
  Finset.inf'_le _ hi

lemma exists_assignL (D : X → ι → ℝ) (β : ι → ℝ) (x : X) :
    ∃ i ∈ tight D β x, assignL D β x = D x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' (tight_nonempty D β x) fun i => D x i
  exact ⟨i, hi, h⟩

lemma assignL_nonneg {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) (β : ι → ℝ) (x : X) :
    0 ≤ assignL D β x := by
  obtain ⟨i, -, h⟩ := exists_assignL D β x
  rw [h]; exact hD x i

end CapCoreset
end

section
namespace CapCoreset

open Finset
open scoped Pointwise

variable {X : Type*} {ι : Type*} [Fintype ι]

section feasibility

lemma IsAssignment.eq_zero_of_notMem {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) {x : X} (hx : x ∉ W.support) (i : ι) : a x i = 0 := by
  have hrow := ha.row x
  rw [Finsupp.notMem_support_iff.mp hx] at hrow
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ha.nonneg x j).mp hrow i
    (Finset.mem_univ i)

lemma eq_zero_of_mass_eq_zero {W : WSet X} (hW : IsNonneg W) (hm : mass W = 0) (x : X) :
    W x = 0 := by
  by_cases hx : x ∈ W.support
  · rw [mass_eq_sum] at hm
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hW y).mp hm x hx
  · exact Finsupp.notMem_support_iff.mp hx

lemma exists_assignment {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h) :
    ∃ a, IsAssignment W h a := by
  refine ⟨fun x i => W x * h i / mass W, ?_, ?_, ?_⟩
  · intro x i; exact div_nonneg (mul_nonneg (hW x) (hh.1 i)) (mass_nonneg hW)
  · intro x
    by_cases hm : mass W = 0
    · simp [eq_zero_of_mass_eq_zero hW hm x]
    · rw [← Finset.sum_div, ← Finset.mul_sum, hh.2]; field_simp
  · intro i
    by_cases hm : mass W = 0
    · have : h i = 0 := by
        have := Finset.single_le_sum (fun j _ => hh.1 j) (Finset.mem_univ i)
        rw [hh.2, hm] at this
        exact le_antisymm this (hh.1 i)
      simp [this]
    · rw [← Finset.sum_div, ← Finset.sum_mul, ← mass_eq_sum]; field_simp

end feasibility

section weak

variable [Nonempty ι]

lemma assignCost_sub_dualObj {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    assignCost W D a - dualObj W D h β =
      ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) := by
  have h1 : wsum W (dualF D β) = ∑ x ∈ W.support, ∑ i, a x i * dualF D β x := by
    unfold wsum; refine sum_congr rfl fun x _ => ?_; rw [← ha.row x, Finset.sum_mul]
  have h2 : ∑ i, h i * β i = ∑ x ∈ W.support, ∑ i, a x i * β i := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [← ha.col i, Finset.sum_mul]
  unfold dualObj assignCost
  rw [h1, h2]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

lemma weak_duality {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    dualObj W D h β ≤ assignCost W D a := by
  have := assignCost_sub_dualObj ha D β
  have hnn : 0 ≤ ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha.nonneg x i) (by linarith [dualF_le D β x i])
  linarith

lemma capCost_bddBelow (W : WSet X) (D : X → ι → ℝ) (h : ι → ℝ) :
    BddBelow (assignCost W D '' {a | IsAssignment W h a}) :=
  ⟨dualObj W D h 0, by rintro _ ⟨a, ha, rfl⟩; exact weak_duality ha D 0⟩

lemma capCost_le {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ} (ha : IsAssignment W h a)
    (D : X → ι → ℝ) : capCost W D h ≤ assignCost W D a :=
  csInf_le (capCost_bddBelow W D h) ⟨a, ha, rfl⟩

lemma dualObj_le_capCost {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) (β : ι → ℝ) : dualObj W D h β ≤ capCost W D h := by
  obtain ⟨a, ha⟩ := exists_assignment hW hh
  exact le_csInf ⟨_, a, ha, rfl⟩ (by rintro _ ⟨a', ha', rfl⟩; exact weak_duality ha' D β)

end weak

section primal

def restrictSet (W : WSet X) (h : ι → ℝ) : Set (W.support → ι → ℝ) :=
  {b | (∀ x i, 0 ≤ b x i) ∧ (∀ x, ∑ i, b x i = W x) ∧ (∀ i, ∑ x, b x i = h i)}

open Classical in

noncomputable def extendZero (W : WSet X) (b : W.support → ι → ℝ) : X → ι → ℝ :=
  fun x i => if hx : x ∈ W.support then b ⟨x, hx⟩ i else 0

lemma isAssignment_extendZero {W : WSet X} {h : ι → ℝ} {b : W.support → ι → ℝ}
    (hb : b ∈ restrictSet W h) : IsAssignment W h (extendZero W b) := by
  obtain ⟨h0, h1, h2⟩ := hb
  refine ⟨fun x i => ?_, fun x => ?_, fun i => ?_⟩
  · unfold extendZero
    by_cases hx : x ∈ W.support
    · rw [dif_pos hx]; exact h0 _ _
    · rw [dif_neg hx]
  · unfold extendZero
    by_cases hx : x ∈ W.support
    · simp only [dif_pos hx]; exact h1 ⟨x, hx⟩
    · simp only [dif_neg hx, Finset.sum_const_zero]
      exact (Finsupp.notMem_support_iff.mp hx).symm
  · rw [← h2 i, ← Finset.sum_coe_sort W.support]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [extendZero, dif_pos x.2]

lemma assignCost_extendZero (W : WSet X) (D : X → ι → ℝ) (b : W.support → ι → ℝ) :
    assignCost W D (extendZero W b) = ∑ x : W.support, ∑ i, b x i * D x i := by
  unfold assignCost
  rw [← Finset.sum_coe_sort W.support]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [extendZero, dif_pos x.2]

lemma restrict_mem {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ} (ha : IsAssignment W h a) :
    (fun (x : W.support) i => a x i) ∈ restrictSet W h := by
  refine ⟨fun x i => ha.nonneg x i, fun x => ha.row x, fun i => ?_⟩
  rw [← ha.col i, ← Finset.sum_coe_sort W.support]

lemma isCompact_restrictSet {W : WSet X} (hW : IsNonneg W) (h : ι → ℝ) :
    IsCompact (restrictSet W h) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have c1 : IsClosed {b : W.support → ι → ℝ | ∀ x i, 0 ≤ b x i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply x))
    have c2 : IsClosed {b : W.support → ι → ℝ | ∀ x, ∑ i, b x i = W x} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply x))
        continuous_const
    have c3 : IsClosed {b : W.support → ι → ℝ | ∀ i, ∑ x, b x i = h i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun x _ => (continuous_apply i).comp (continuous_apply x))
        continuous_const
    exact c1.inter (c2.inter c3)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨mass W, fun b hb => ?_⟩
    obtain ⟨h0, h1, -⟩ := hb
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (mass_nonneg hW)).mpr fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (mass_nonneg hW)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x i)]
    calc b x i ≤ ∑ j, b x j := Finset.single_le_sum (fun j _ => h0 x j) (Finset.mem_univ i)
      _ = W x := h1 x
      _ ≤ mass W := by
        rw [mass_eq_sum]
        exact Finset.single_le_sum (fun y _ => hW y) x.2

theorem exists_optimal_assignment {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ}
    (hh : IsLoad W h) (D : X → ι → ℝ) :
    ∃ a, IsAssignment W h a ∧ ∀ a', IsAssignment W h a' →
      assignCost W D a ≤ assignCost W D a' := by
  obtain ⟨a0, ha0⟩ := exists_assignment hW hh
  have hne : (restrictSet W h).Nonempty := ⟨_, restrict_mem ha0⟩
  have hcont : Continuous fun (b : W.support → ι → ℝ) => ∑ x : W.support, ∑ i, b x i * D x i :=
    by fun_prop
  obtain ⟨b, hb, hmin⟩ := (isCompact_restrictSet hW h).exists_isMinOn hne hcont.continuousOn
  refine ⟨extendZero W b, isAssignment_extendZero hb, fun a' ha' => ?_⟩
  rw [assignCost_extendZero]
  have := hmin (restrict_mem ha')
  simp only [Set.mem_setOf_eq] at this
  refine this.trans (le_of_eq ?_)
  unfold assignCost
  rw [← Finset.sum_coe_sort W.support]

theorem capCost_attained {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ}
    (hh : IsLoad W h) (D : X → ι → ℝ) [Nonempty ι] :
    ∃ a, IsAssignment W h a ∧ assignCost W D a = capCost W D h := by
  obtain ⟨a, ha, hmin⟩ := exists_optimal_assignment hW hh D
  refine ⟨a, ha, le_antisymm ?_ (capCost_le ha D)⟩
  exact le_csInf ⟨_, a, ha, rfl⟩ (by rintro _ ⟨a', ha', rfl⟩; exact hmin a' ha')

end primal

section strong

variable [Nonempty ι]

noncomputable def phiMap (W : WSet X) (D : X → ι → ℝ) :
    (W.support → ι → ℝ) →ₗ[ℝ] (W.support → ℝ) × (ι → ℝ) × ℝ where
  toFun b := (fun x => ∑ i, b x i, fun i => ∑ x, b x i, ∑ x, ∑ i, b x i * D x i)
  map_add' b c := by
    ext <;> simp [Finset.sum_add_distrib, add_mul]
  map_smul' r b := by
    ext <;> simp [Finset.mul_sum, mul_assoc]

lemma linear_decomp {σ : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (f : ((σ → ℝ) × (ι → ℝ) × ℝ) →ₗ[ℝ] ℝ) (r : σ → ℝ) (c : ι → ℝ) (s : ℝ) :
    f (r, c, s) = ∑ x, r x * f (Pi.single x 1, 0, 0) + ∑ i, c i * f (0, Pi.single i 1, 0) +
      s * f (0, 0, 1) := by
  have : ((r, c, s) : (σ → ℝ) × (ι → ℝ) × ℝ) =
      ∑ x, r x • ((Pi.single x 1 : σ → ℝ), (0 : ι → ℝ), (0 : ℝ)) +
      ∑ i, c i • ((0 : σ → ℝ), (Pi.single i 1 : ι → ℝ), (0 : ℝ)) +
      s • ((0 : σ → ℝ), (0 : ι → ℝ), (1 : ℝ)) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [this]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]

theorem exists_dual_near {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ β, capCost W D h - δ < dualObj W D h β := by
  classical
  by_cases hm : mass W = 0
  · refine ⟨0, ?_⟩
    have hW0 : W = 0 := Finsupp.ext fun x => eq_zero_of_mass_eq_zero hW hm x
    obtain ⟨a, ha⟩ := exists_assignment hW hh
    have h1 : capCost W D h ≤ 0 := by
      calc capCost W D h ≤ assignCost W D a := capCost_le ha D
        _ = 0 := by simp [assignCost, hW0]
    have h2 : dualObj W D h 0 = 0 := by simp [dualObj, hW0]
    linarith
  have hmpos : 0 < mass W := lt_of_le_of_ne (mass_nonneg hW) (Ne.symm hm)
  set V := capCost W D h with hV
  set m := mass W with hmdef
  let Φ := phiMap W D
  let A0 : Set (W.support → ι → ℝ) := {b | (∀ x i, 0 ≤ b x i) ∧ ∑ x, ∑ i, b x i = m}
  let R : Set ((W.support → ℝ) × (ι → ℝ) × ℝ) := {p | p.1 = 0 ∧ p.2.1 = 0 ∧ 0 ≤ p.2.2}
  let K := Φ '' A0 + R
  let p : (W.support → ℝ) × (ι → ℝ) × ℝ := (fun x => W x, h, V - δ)
  have hA0c : IsCompact A0 := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have c1 : IsClosed {b : W.support → ι → ℝ | ∀ x i, 0 ≤ b x i} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun x => isClosed_iInter fun i =>
          isClosed_le continuous_const (by fun_prop)
      have c2 : IsClosed {b : W.support → ι → ℝ | ∑ x, ∑ i, b x i = m} :=
        isClosed_eq (by fun_prop) continuous_const
      exact c1.inter c2
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨m, fun b hb => ?_⟩
      obtain ⟨h0, h1⟩ := hb
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg hmpos.le).mpr fun x => ?_
      refine (pi_norm_le_iff_of_nonneg hmpos.le).mpr fun i => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (h0 x i), ← h1]
      calc b x i ≤ ∑ j, b x j := Finset.single_le_sum (fun j _ => h0 x j) (Finset.mem_univ i)
        _ ≤ ∑ y, ∑ j, b y j := Finset.single_le_sum (f := fun y => ∑ j, b y j)
            (fun y _ => Finset.sum_nonneg fun j _ => h0 y j) (Finset.mem_univ x)
  have hA0conv : Convex ℝ A0 := by
    intro b hb c hc s t hs ht hst
    refine ⟨fun x i => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg hs (hb.1 x i)) (mul_nonneg ht (hc.1 x i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hb.2, hc.2]
      rw [← add_mul, hst, one_mul]
  have hRc : IsClosed R := by
    have e1 : IsClosed {p : (W.support → ℝ) × (ι → ℝ) × ℝ | p.1 = 0} :=
      isClosed_eq continuous_fst continuous_const
    have e2 : IsClosed {p : (W.support → ℝ) × (ι → ℝ) × ℝ | p.2.1 = 0} :=
      isClosed_eq (continuous_fst.comp continuous_snd) continuous_const
    have e3 : IsClosed {p : (W.support → ℝ) × (ι → ℝ) × ℝ | 0 ≤ p.2.2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    exact e1.inter (e2.inter e3)
  have hRconv : Convex ℝ R := by
    rintro ⟨a1, b1, c1⟩ ⟨ha1, hb1, hc1⟩ ⟨a2, b2, c2⟩ ⟨ha2, hb2, hc2⟩ s t hs ht _
    simp only at ha1 hb1 hc1 ha2 hb2 hc2
    subst ha1 hb1 ha2 hb2
    refine ⟨by simp, by simp, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    positivity
  have hΦc : Continuous Φ := LinearMap.continuous_of_finiteDimensional Φ
  have hKc : IsClosed K := IsClosed.add_left_of_isCompact hRc (hA0c.image hΦc)
  have hKconv : Convex ℝ K := (hA0conv.linear_image Φ).add hRconv
  have hpK : p ∉ K := by
    rintro ⟨q, ⟨b, hb, rfl⟩, r, hr, hpq⟩
    obtain ⟨r1, r2, r3⟩ := r
    obtain ⟨hr1, hr2, hr3⟩ := hr
    simp only at hr1 hr2 hr3
    subst hr1 hr2
    simp only [Φ, phiMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero, p,
      Prod.mk.injEq] at hpq
    obtain ⟨hrow, hcol, hcost⟩ := hpq
    have hb' : b ∈ restrictSet W h :=
      ⟨hb.1, fun x => congrFun hrow x, fun i => congrFun hcol i⟩
    have := capCost_le (isAssignment_extendZero hb') D
    rw [assignCost_extendZero] at this
    linarith
  obtain ⟨f, u, hfp, hfK⟩ := geometric_hahn_banach_point_closed hKconv hKc hpK
  set U : W.support → ℝ := fun x => f (Pi.single x 1, 0, 0) with hU
  set Wt : ι → ℝ := fun i => f (0, Pi.single i 1, 0) with hWt
  set lam := f (0, 0, 1) with hlam
  have hdec : ∀ r c s, f (r, c, s) = ∑ x, r x * U x + ∑ i, c i * Wt i + s * lam :=
    fun r c s => linear_decomp f.toLinearMap r c s
  have hΦ : ∀ b s, f (Φ b + (0, 0, s)) =
      ∑ x, ∑ i, b x i * (U x + Wt i + lam * D x i) + s * lam := by
    intro b s
    simp only [Φ, phiMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_add_mk, add_zero]
    rw [hdec]
    have e1 : ∑ x, (∑ i, b x i) * U x = ∑ x, ∑ i, b x i * U x := by
      simp [Finset.sum_mul]
    have e2 : ∑ i, (∑ x, b x i) * Wt i = ∑ x, ∑ i, b x i * Wt i := by
      rw [Finset.sum_comm]; simp [Finset.sum_mul]
    have e3 : (∑ x, ∑ i, b x i * D x i + s) * lam =
        ∑ x, ∑ i, b x i * (lam * D x i) + s * lam := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2, e3]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  have hmemK : ∀ b ∈ A0, ∀ s : ℝ, 0 ≤ s → Φ b + (0, 0, s) ∈ K := fun b hb s hs =>
    ⟨Φ b, ⟨b, hb, rfl⟩, (0, 0, s), ⟨rfl, rfl, hs⟩, rfl⟩

  let vert : W.support → ι → (W.support → ι → ℝ) := fun x i y j =>
    if y = x then (if j = i then m else 0) else 0
  have hvertA : ∀ x i, vert x i ∈ A0 := by
    intro x i
    refine ⟨fun y j => ?_, ?_⟩
    · simp only [vert]; split_ifs <;> first | exact hmpos.le | exact le_rfl
    · simp [vert]
  have hvert : ∀ x i, u < m * (U x + Wt i + lam * D x i) := by
    intro x i
    have := hfK _ (hmemK _ (hvertA x i) 0 le_rfl)
    rw [hΦ] at this
    simpa [vert, ite_mul] using this
  have hfp' : f p = ∑ x : W.support, W x * U x + ∑ i, h i * Wt i + (V - δ) * lam := hdec _ _ _

  have hlam0 : 0 ≤ lam := by
    by_contra hneg
    replace hneg := lt_of_not_ge hneg
    obtain ⟨x0⟩ : Nonempty W.support := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      apply hm
      rw [hmdef, mass_eq_sum, ← Finset.sum_coe_sort W.support]
      exact Finset.sum_of_isEmpty _
    obtain ⟨i0⟩ := ‹Nonempty ι›
    set c0 := ∑ x, ∑ i, vert x0 i0 x i * (U x + Wt i + lam * D x i)
    have hs : 0 ≤ (|c0| + |u| + 1) / (-lam) := by
      apply div_nonneg (by positivity) (by linarith)
    have := hfK _ (hmemK _ (hvertA x0 i0) _ hs)
    rw [hΦ] at this
    have e : (|c0| + |u| + 1) / (-lam) * lam = -(|c0| + |u| + 1) := by
      have hl : lam ≠ 0 := hneg.ne
      rw [div_mul_eq_mul_div, mul_div_assoc, div_neg, div_self hl, mul_neg, mul_one]
    rw [e] at this
    linarith [le_abs_self c0, neg_abs_le u]

  obtain ⟨a0, ha0⟩ := exists_assignment hW hh
  have hb0 := restrict_mem ha0
  set b0 : W.support → ι → ℝ := fun x i => a0 x i
  have hsumW : ∑ x : W.support, W x = m := by
    rw [hmdef, mass_eq_sum, ← Finset.sum_coe_sort W.support]
  have hb0A : b0 ∈ A0 := by
    refine ⟨hb0.1, ?_⟩
    simp only [b0]
    rw [← hsumW]
    exact Finset.sum_congr rfl fun x _ => hb0.2.1 x
  have hrowcol : ∑ x, ∑ i, b0 x i * (U x + Wt i) =
      ∑ x : W.support, W x * U x + ∑ i, h i * Wt i := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun x _ => by rw [← Finset.sum_mul, hb0.2.1 x]
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hb0.2.2 i]
  rcases hlam0.lt_or_eq with hlpos | hlzero
  ·
    refine ⟨fun i => Wt i / lam, ?_⟩
    have hf : ∀ x : W.support, (u / m - U x) / lam ≤ dualF D (fun i => Wt i / lam) x := by
      intro x
      apply Finset.le_inf'
      intro i _
      have h1 := hvert x i
      rw [div_le_iff₀ hlpos, add_mul, div_mul_cancel₀ _ hlpos.ne']
      have h2 : u / m < U x + Wt i + lam * D x i := by rwa [div_lt_iff₀ hmpos, mul_comm]
      nlinarith
    have hws : (u - ∑ x : W.support, W x * U x) / lam ≤ wsum W (dualF D fun i => Wt i / lam) := by
      unfold wsum
      rw [← Finset.sum_coe_sort W.support]
      calc (u - ∑ x : W.support, W x * U x) / lam
          = ∑ x : W.support, W x * ((u / m - U x) / lam) := by
            have e : ∀ x : W.support, W x * ((u / m - U x) / lam) =
                (u / m / lam) * W x - (W x * U x) / lam := fun x => by ring
            simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, hsumW]
            field_simp
        _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x) (hW x)
    unfold dualObj
    have hhb : ∑ i, h i * (Wt i / lam) = (∑ i, h i * Wt i) / lam := by
      rw [Finset.sum_div]; simp [mul_div_assoc]
    rw [hhb]
    have key : V - δ < (u - ∑ x : W.support, W x * U x - ∑ i, h i * Wt i) / lam := by
      rw [lt_div_iff₀ hlpos]; linarith
    have : (u - ∑ x : W.support, W x * U x - ∑ i, h i * Wt i) / lam =
        (u - ∑ x : W.support, W x * U x) / lam - (∑ i, h i * Wt i) / lam := by ring
    linarith
  ·
    exfalso
    have hfb := hΦ b0 0
    rw [← hlzero] at hvert hfp'
    have hlow : u ≤ ∑ x, ∑ i, b0 x i * (U x + Wt i) := by
      have : ∑ x, ∑ i, b0 x i * (u / m) ≤ ∑ x, ∑ i, b0 x i * (U x + Wt i) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left
            (by have := hvert x i; rw [div_le_iff₀ hmpos]; simp at this; linarith)
            (hb0.1 x i)
      calc u = ∑ x, ∑ i, b0 x i * (u / m) := by
              simp only [← Finset.sum_mul, hb0A.2]; field_simp
        _ ≤ _ := this
    rw [hrowcol] at hlow
    simp only [mul_zero, add_zero] at hfp'
    linarith

theorem exists_dual_optimal {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) : ∃ β, dualObj W D h β = capCost W D h := by
  classical
  set B : ℝ := 2 * ∑ x ∈ W.support, ∑ i, |D x i| with hB
  have hB0 : 0 ≤ B := by
    rw [hB]; exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hDB : ∀ x ∈ W.support, ∀ i j, D x j - D x i ≤ B := by
    intro x hx i j
    have hsx : ∀ l, |D x l| ≤ ∑ x ∈ W.support, ∑ i, |D x i| := fun l =>
      (Finset.single_le_sum (f := fun l => |D x l|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans
        (Finset.single_le_sum (f := fun x => ∑ i, |D x i|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hx)
    have := hsx i; have := hsx j
    linarith [le_abs_self (D x j), neg_abs_le (D x i)]

  have hclamp : ∀ β : ι → ℝ, ∃ β' ∈ Set.Icc (0 : ι → ℝ) (fun _ => B),
      dualObj W D h β ≤ dualObj W D h β' := by
    intro β
    set m := Finset.univ.inf' Finset.univ_nonempty β with hm
    obtain ⟨j0, -, hj0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) β
    have hβm : ∀ i, m ≤ β i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
    refine ⟨fun i => min (β i) (m + B) - m, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩
    · simp only [Pi.zero_apply, sub_nonneg]; exact le_min (hβm i) (by linarith)
    · simp only; linarith [min_le_right (β i) (m + B)]
    · have hf : ∀ x ∈ W.support,
          dualF D (fun i => min (β i) (m + B) - m) x = dualF D β x - m := by
        intro x hx
        apply le_antisymm
        · obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
            (fun i => D x i + β i)
          calc dualF D (fun i => min (β i) (m + B) - m) x
              ≤ D x i0 + (min (β i0) (m + B) - m) := dualF_le _ _ x i0
            _ ≤ D x i0 + β i0 - m := by linarith [min_le_left (β i0) (m + B)]
            _ = dualF D β x - m := by rw [dualF, hi0]
        · apply Finset.le_inf'
          intro i _
          show dualF D β x - m ≤ D x i + (min (β i) (m + B) - m)
          rcases le_total (β i) (m + B) with hle | hle
          · rw [min_eq_left hle]; linarith [dualF_le D β x i]
          · rw [min_eq_right hle]
            have := dualF_le D β x j0
            have := hDB x hx i j0
            rw [← hj0] at *
            linarith
      unfold dualObj
      have hw : wsum W (dualF D fun i => min (β i) (m + B) - m) =
          wsum W (dualF D β) - m * mass W := by
        rw [← wsum_const, ← wsum_fsub]
        exact Finset.sum_congr rfl fun x hx => by rw [hf x hx]
      have hs : ∑ i, h i * (min (β i) (m + B) - m) ≤ ∑ i, h i * β i - m * mass W := by
        rw [← hh.2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i _ => by
          have := min_le_left (β i) (m + B)
          nlinarith [hh.1 i]
      rw [hw]; linarith
  have hcont : Continuous fun β => dualObj W D h β := by
    unfold dualObj wsum dualF
    refine Continuous.sub (continuous_finsetSum _ fun x _ => continuous_const.mul ?_)
      (by fun_prop)
    exact Continuous.finset_inf'_apply _ fun i _ => by fun_prop
  obtain ⟨βs, hβs, hmax⟩ := (isCompact_Icc (a := (0 : ι → ℝ)) (b := fun _ => B)).exists_isMaxOn
    ⟨0, le_rfl, fun _ => hB0⟩ hcont.continuousOn
  refine ⟨βs, le_antisymm (dualObj_le_capCost hW hh D βs) ?_⟩
  refine le_of_forall_pos_lt_add fun δ hδ => ?_
  obtain ⟨β, hβ⟩ := exists_dual_near hW hh D hδ
  obtain ⟨β', hβ', hle⟩ := hclamp β
  have := hmax hβ'
  simp only [Set.mem_setOf_eq] at this
  linarith

theorem strong_duality {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) :
    ∃ a β, IsAssignment W h a ∧ assignCost W D a = capCost W D h ∧
      dualObj W D h β = capCost W D h := by
  obtain ⟨a, ha, hac⟩ := capCost_attained hW hh D
  obtain ⟨β, hβ⟩ := exists_dual_optimal hW hh D
  exact ⟨a, β, ha, hac, hβ⟩

theorem complementary_slackness {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) {D : X → ι → ℝ} {β : ι → ℝ}
    (hopt : assignCost W D a = dualObj W D h β) {x : X} {i : ι} (hai : 0 < a x i) :
    i ∈ tight D β x := by
  have hx : x ∈ W.support := by
    by_contra hx; exact hai.ne' (ha.eq_zero_of_notMem hx i)
  have h0 := assignCost_sub_dualObj ha D β
  rw [hopt, sub_self] at h0
  have hterm : ∀ x ∈ W.support, ∀ i, 0 ≤ a x i * (D x i + β i - dualF D β x) :=
    fun x _ i => mul_nonneg (ha.nonneg x i) (by linarith [dualF_le D β x i])
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun x hx =>
    Finset.sum_nonneg fun i _ => hterm x hx i).mp h0.symm x hx
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm x hx i).mp h1 i
    (Finset.mem_univ i)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd h3 hai.ne'
  · exact mem_tight.mpr (by linarith)

theorem wsum_assignL_le {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) {D : X → ι → ℝ} {β : ι → ℝ}
    (hopt : assignCost W D a = dualObj W D h β) :
    wsum W (assignL D β) ≤ assignCost W D a := by
  unfold wsum assignCost
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← ha.row x, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (ha.nonneg x i).lt_or_eq with hpos | hzero
  · exact mul_le_mul_of_nonneg_left
      (assignL_le (complementary_slackness ha hopt hpos)) hpos.le
  · rw [← hzero]; simp

end strong

end CapCoreset
end

section
namespace CapCoreset

open Finset

section analysis

variable {V g : ℝ → ℝ} {K : ℝ}

lemma step_bound (hK : 0 ≤ K)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      V t + (s - t) * g t ≤ V s)
    (hg : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), |g t| ≤ K / Real.sqrt t)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    |V b - V a| ≤ (b - a) * (K / Real.sqrt a) := by
  have hamem : a ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha.le, hab.trans hb⟩
  have hbmem : b ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ha.le.trans hab, hb⟩
  have h1 := hsub b hbmem a hamem
  have h2 := hsub a hamem b hbmem
  have hga := hg a ⟨ha, hab.trans hb⟩
  have hgb := hg b ⟨ha.trans_le hab, hb⟩
  have hsq : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have hKb : K / Real.sqrt b ≤ K / Real.sqrt a :=
    div_le_div_of_nonneg_left hK (Real.sqrt_pos.2 ha) hsq
  have hba : 0 ≤ b - a := sub_nonneg.2 hab
  have e1 := mul_le_mul_of_nonneg_left (neg_abs_le (g a)) hba
  have e2 := mul_le_mul_of_nonneg_left hga hba
  have e3 := mul_le_mul_of_nonneg_left (le_abs_self (g b)) hba
  have e4 := mul_le_mul_of_nonneg_left hgb hba
  have e5 := mul_le_mul_of_nonneg_left hKb hba
  rw [abs_le]; constructor <;> nlinarith

lemma telescope_bound (hK : 0 ≤ K)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      V t + (s - t) * g t ≤ V s)
    (hg : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), |g t| ≤ K / Real.sqrt t)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    |V (1 / 2) - V ((Real.sqrt (1 / 2) * ρ ^ N) ^ 2)| ≤
      K * (1 + ρ⁻¹) * (Real.sqrt (1 / 2) - Real.sqrt (1 / 2) * ρ ^ N) := by
  set c := Real.sqrt (1 / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hcsq : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  induction N with
  | zero => simp [hcsq]
  | succ N ih =>
    set y := c * ρ ^ N with hy
    have hy0 : 0 < y := mul_pos hc0 (pow_pos hρ0 N)
    have hyN1 : c * ρ ^ (N + 1) = y * ρ := by rw [hy, pow_succ]; ring
    rw [hyN1]
    have hρN : ρ ^ N ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
    have hyle : y ^ 2 ≤ 1 / 2 := by
      rw [← hcsq, hy, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg c) (pow_le_one₀ (pow_nonneg hρ0.le N) hρN)
    have ha : 0 < (y * ρ) ^ 2 := by positivity
    have hab : (y * ρ) ^ 2 ≤ y ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg y) (by nlinarith)
    have hstep := step_bound hK hsub hg ha hab hyle
    rw [Real.sqrt_sq (by positivity)] at hstep
    have heq : (y ^ 2 - (y * ρ) ^ 2) * (K / (y * ρ)) = K * (1 + ρ⁻¹) * (y - y * ρ) := by
      field_simp; ring
    rw [heq] at hstep
    calc |V (1 / 2) - V ((y * ρ) ^ 2)|
        ≤ |V (1 / 2) - V (y ^ 2)| + |V (y ^ 2) - V ((y * ρ) ^ 2)| := abs_sub_le _ _ _
      _ ≤ K * (1 + ρ⁻¹) * (c - y) + K * (1 + ρ⁻¹) * (y - y * ρ) := add_le_add ih hstep
      _ = K * (1 + ρ⁻¹) * (c - y * ρ) := by ring

lemma half_interval_bound (hK : 0 ≤ K)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      V t + (s - t) * g t ≤ V s)
    (hg : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 2), |g t| ≤ K / Real.sqrt t) :
    |V (1 / 2) - V 0| ≤ 2 * Real.sqrt (1 / 2) * K := by
  set c := Real.sqrt (1 / 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by norm_num)
  have hcsq : c ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hc1 : c ≤ 1 := by nlinarith
  refine le_of_forall_pos_lt_add fun η hη => ?_
  set e := η / (2 * (K + 1)) with he
  have he0 : 0 < e := div_pos hη (by positivity)
  have hKe : K * e < η / 2 := by
    rw [he, mul_div_assoc']
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set ρ := (1 + e)⁻¹ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hρinv : ρ⁻¹ = 1 + e := by rw [hρ, inv_inv]
  set G := |g 0| + K + 1 with hG
  have hG0 : 0 < G := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hη (by positivity : (0 : ℝ) < 2 * G)) hρ1
  set s := c * ρ ^ N with hs
  have hs0 : 0 < s := mul_pos hc0 (pow_pos hρ0 N)
  have hρN : ρ ^ N ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hs1 : s ≤ ρ ^ N := by rw [hs]; exact mul_le_of_le_one_left (by positivity) hc1
  have hsle1 : s ≤ 1 := hs1.trans hρN
  have htel := telescope_bound hK hsub hg hρ0 hρ1 N
  rw [← hs] at htel

  have hsq_le : s ^ 2 ≤ 1 / 2 := by
    rw [← hcsq, hs, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg c) (pow_le_one₀ (pow_nonneg hρ0.le N) hρN)
  have hmem0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hmems : s ^ 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨sq_nonneg _, hsq_le⟩
  have t1 := hsub (s ^ 2) hmems 0 hmem0
  have t2 := hsub 0 hmem0 (s ^ 2) hmems
  have hgs := hg (s ^ 2) ⟨by positivity, hsq_le⟩
  rw [Real.sqrt_sq hs0.le] at hgs
  have hgs' : s ^ 2 * g (s ^ 2) ≤ K * s := by
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hgs) (sq_nonneg s)
    calc s ^ 2 * g (s ^ 2) ≤ s ^ 2 * (K / s) := this
      _ = K * s := by field_simp
  have hg0 := mul_le_mul_of_nonneg_left (neg_abs_le (g 0)) (sq_nonneg s)
  have hss : s ^ 2 ≤ s := by nlinarith
  have k1 : s ^ 2 * |g 0| ≤ s * |g 0| := mul_le_mul_of_nonneg_right hss (abs_nonneg _)
  have k2 : s * |g 0| ≤ s * G := mul_le_mul_of_nonneg_left (by linarith) hs0.le
  have k3 : K * s ≤ s * G := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (g 0)]) hs0.le
  have htail : |V (s ^ 2) - V 0| ≤ s * G := by
    rw [abs_le]; constructor
    · simp only [sub_zero] at t1
      have : s ^ 2 * -|g 0| ≤ s ^ 2 * g 0 := hg0
      nlinarith
    · simp only [zero_sub, neg_mul] at t2
      linarith
  have hsG : s * G < η / 2 := by
    calc s * G ≤ ρ ^ N * G := mul_le_mul_of_nonneg_right hs1 hG0.le
      _ < η / (2 * G) * G := mul_lt_mul_of_pos_right hN hG0
      _ = η / 2 := by field_simp
  have hmain : K * (1 + ρ⁻¹) * (c - s) ≤ 2 * c * K + η / 2 := by
    rw [hρinv]
    have : K * (1 + (1 + e)) * (c - s) ≤ K * (2 + e) * c := by
      have : 0 ≤ K * (2 + e) := by positivity
      nlinarith
    nlinarith
  calc |V (1 / 2) - V 0| ≤ |V (1 / 2) - V (s ^ 2)| + |V (s ^ 2) - V 0| := abs_sub_le _ _ _
    _ ≤ K * (1 + ρ⁻¹) * (c - s) + s * G := add_le_add htel htail
    _ < 2 * c * K + η := by linarith

theorem subgradient_integral_bound (hK : 0 ≤ K)
    (hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, V t + (s - t) * g t ≤ V s)
    (hg : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g t| ≤ K / Real.sqrt (min t (1 - t))) :
    |V 1 - V 0| ≤ 4 * Real.sqrt (1 / 2) * K := by
  have hIcc : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
  have hIcc' : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have A := half_interval_bound (V := V) (g := g) hK
    (fun s hs t ht => hsub s (hIcc s hs) t (hIcc t ht))
    (fun t ht => by
      have := hg t ⟨ht.1, by linarith [ht.2]⟩
      rwa [min_eq_left (by linarith [ht.2])] at this)
  have B := half_interval_bound (V := fun t => V (1 - t)) (g := fun t => -g (1 - t)) hK
    (fun s hs t ht => by
      have := hsub (1 - s) (hIcc' s hs) (1 - t) (hIcc' t ht)
      linarith)
    (fun t ht => by
      have := hg (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
      rw [min_eq_right (by linarith [ht.2]), sub_sub_cancel] at this
      simpa only [abs_neg] using this)
  have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have B' : |V (1 / 2) - V 1| ≤ 2 * Real.sqrt (1 / 2) * K := by
    simpa only [e, sub_zero] using B
  calc |V 1 - V 0| ≤ |V 1 - V (1 / 2)| + |V (1 / 2) - V 0| := abs_sub_le _ _ _
    _ = |V (1 / 2) - V 1| + |V (1 / 2) - V 0| := by rw [abs_sub_comm (V 1)]
    _ ≤ 2 * Real.sqrt (1 / 2) * K + 2 * Real.sqrt (1 / 2) * K := add_le_add B' A
    _ = 4 * Real.sqrt (1 / 2) * K := by ring

end analysis

section transfer

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

lemma uncCost_le_capCost {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) : uncCost W D ≤ capCost W D h := by
  have := dualObj_le_capCost hW hh D 0
  simpa [dualObj, uncCost] using this

noncomputable def interp (P Q : WSet X) (t : ℝ) : WSet X := (1 - t) • P + t • Q

lemma wsum_interp (P Q : WSet X) (t : ℝ) (f : X → ℝ) :
    wsum (interp P Q t) f = (1 - t) * wsum P f + t * wsum Q f := by
  simp [interp, wsum_add, wsum_smul]

lemma dualObj_interp (P Q : WSet X) (D : X → ι → ℝ) (h β : ι → ℝ) (t : ℝ) :
    dualObj (interp P Q t) D h β = (1 - t) * dualObj P D h β + t * dualObj Q D h β := by
  simp only [dualObj, wsum_interp]; ring

theorem transfer_lemma {P Q : WSet X} (hP : IsNonneg P) (hQ : IsNonneg Q)
    (hmass : mass Q = mass P) {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i)
    {h : ι → ℝ} (hh : IsLoad P h) {OPT ε : ℝ} (hOPT : 0 < OPT)
    (hOPTle : OPT ≤ uncCost P D) (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (h12 : ∀ β, |wsum Q (dualF D β) - wsum P (dualF D β)| ≤
      ε * Real.sqrt (OPT * (OPT + wsum P (assignL D β) + wsum Q (assignL D β)))) :
    |capCost Q D h - capCost P D h| ≤ 8 * ε * capCost P D h := by
  classical
  have hhQ : IsLoad Q h := ⟨hh.1, hh.2.trans hmass.symm⟩
  have hnn : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsNonneg (interp P Q t) := by
    intro t ht x
    simp only [interp, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith [ht.2]) (hP x)) (mul_nonneg ht.1 (hQ x))
  have hload : ∀ t, IsLoad (interp P Q t) h := by
    intro t
    refine ⟨hh.1, ?_⟩
    rw [hh.2]
    show mass P = wsum (interp P Q t) (fun _ => 1)
    rw [wsum_interp]
    change mass P = (1 - t) * mass P + t * mass Q
    rw [hmass]; ring
  set Vf : ℝ → ℝ := fun t => capCost (interp P Q t) D h with hVf
  have hV0 : Vf 0 = capCost P D h := by simp [hVf, interp]
  have hV1 : Vf 1 = capCost Q D h := by simp [hVf, interp]

  have hex : ∀ t, t ∈ Set.Icc (0 : ℝ) 1 → ∃ p : (X → ι → ℝ) × (ι → ℝ),
      IsAssignment (interp P Q t) h p.1 ∧ assignCost (interp P Q t) D p.1 = Vf t ∧
        dualObj (interp P Q t) D h p.2 = Vf t := by
    intro t ht
    obtain ⟨a, β, ha, hac, hβ⟩ := strong_duality (hnn t ht) (hload t) D
    exact ⟨(a, β), ha, hac, hβ⟩
  choose! opt hopt using hex
  set g : ℝ → ℝ := fun t =>
    wsum Q (dualF D (opt t).2) - wsum P (dualF D (opt t).2) with hg

  have hsub : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Vf t + (s - t) * g t ≤ Vf s := by
    intro s hs t ht
    have h1 := dualObj_le_capCost (hnn s hs) (hload s) D (opt t).2
    have h2 := (hopt t ht).2.2
    rw [dualObj_interp] at h1 h2
    simp only [hg, dualObj] at h1 h2 ⊢
    nlinarith
  have hV0nn : 0 ≤ Vf 0 := by
    rw [hV0]
    obtain ⟨a, ha, hac⟩ := capCost_attained hP hh D
    rw [← hac]
    exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha.nonneg x i) (hD x i)
  set M := max (Vf 0) (Vf 1) with hM
  have hOPTV : OPT ≤ Vf 0 := hV0 ▸ hOPTle.trans (uncCost_le_capCost hP hh D)
  have hOPTM : OPT ≤ M := hOPTV.trans (le_max_left _ _)
  have hM0 : 0 ≤ M := hOPT.le.trans hOPTM

  have hVM : ∀ t ∈ Set.Icc (0 : ℝ) 1, Vf t ≤ M := by
    intro t ht
    have h2 := (hopt t ht).2.2
    rw [dualObj_interp] at h2
    have hP' := dualObj_le_capCost hP hh D (opt t).2
    have hQ' := dualObj_le_capCost hQ hhQ D (opt t).2
    rw [← hV0] at hP'; rw [← hV1] at hQ'
    have := le_max_left (Vf 0) (Vf 1); have := le_max_right (Vf 0) (Vf 1)
    nlinarith [ht.1, ht.2]

  set K := ε * Real.sqrt (OPT * (OPT + M)) with hK
  have hK0 : 0 ≤ K := mul_nonneg hε.le (Real.sqrt_nonneg _)
  have hgb : ∀ t ∈ Set.Ioo (0 : ℝ) 1, |g t| ≤ K / Real.sqrt (min t (1 - t)) := by
    intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    obtain ⟨ha, hac, hβ⟩ := hopt t htI
    set β := (opt t).2
    have hiii := wsum_assignL_le ha (hac.trans hβ.symm)
    rw [hac, wsum_interp] at hiii
    set lP := wsum P (assignL D β)
    set lQ := wsum Q (assignL D β)
    have hlP : 0 ≤ lP := wsum_nonneg hP fun x _ => assignL_nonneg hD β x
    have hlQ : 0 ≤ lQ := wsum_nonneg hQ fun x _ => assignL_nonneg hD β x
    set s := min t (1 - t) with hs
    have hs0 : 0 < s := lt_min ht.1 (by linarith [ht.2])
    have hs1 : s ≤ 1 := (min_le_left _ _).trans ht.2.le
    have hst : s ≤ t := min_le_left _ _
    have hs1t : s ≤ 1 - t := min_le_right _ _
    have hsl : s * (lP + lQ) ≤ M := by
      have := hVM t htI
      nlinarith [mul_le_mul_of_nonneg_right hst hlQ, mul_le_mul_of_nonneg_right hs1t hlP]
    have hl : OPT + lP + lQ ≤ (OPT + M) / s := by
      rw [le_div_iff₀ hs0]; nlinarith
    calc |g t| ≤ ε * Real.sqrt (OPT * (OPT + lP + lQ)) := h12 β
      _ ≤ ε * Real.sqrt (OPT * (OPT + M) / s) := by
          gcongr
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_left hl hOPT.le
      _ = K / Real.sqrt s := by
          rw [Real.sqrt_div (by positivity), hK, mul_div_assoc]
  have hmain := subgradient_integral_bound hK0 hsub hgb

  have hKM : Real.sqrt (1 / 2) * Real.sqrt (OPT * (OPT + M)) ≤ M := by
    rw [← Real.sqrt_mul (by norm_num)]
    calc Real.sqrt (1 / 2 * (OPT * (OPT + M))) ≤ Real.sqrt (M ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq hM0
  have h4 : |Vf 1 - Vf 0| ≤ 4 * ε * M := by
    calc |Vf 1 - Vf 0| ≤ 4 * Real.sqrt (1 / 2) * K := hmain
      _ = 4 * ε * (Real.sqrt (1 / 2) * Real.sqrt (OPT * (OPT + M))) := by rw [hK]; ring
      _ ≤ 4 * ε * M := by gcongr
  rw [← hV0, ← hV1]
  rcases le_total (Vf 1) (Vf 0) with h10 | h01
  · rw [max_eq_left h10] at hM
    rw [hM] at h4
    nlinarith
  · rw [max_eq_right h01] at hM
    rw [hM] at h4
    rw [abs_of_nonneg (by linarith)] at h4 ⊢
    have hpos : 0 ≤ (Vf 1 - Vf 0) * (1 / 2 - 4 * ε) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith

end transfer

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def optUnc (k : ℕ) [NeZero k] (P : WSet X) : ℝ :=
  ⨅ C : Fin k → X, uncCost P (powCost 1 C)

lemma uncCost_nonneg {k : ℕ} [NeZero k] {P : WSet X} (hP : IsNonneg P) (C : Fin k → X) :
    0 ≤ uncCost P (powCost 1 C) :=
  wsum_nonneg hP fun x _ => by
    apply Finset.le_inf'
    intro i _
    simp [powCost, dist_nonneg]

lemma optUnc_le {k : ℕ} [NeZero k] {P : WSet X} (hP : IsNonneg P) (C : Fin k → X) :
    optUnc k P ≤ uncCost P (powCost 1 C) :=
  ciInf_le ⟨0, by rintro _ ⟨C', rfl⟩; exact uncCost_nonneg hP C'⟩ C

theorem coreset_of_dual_error {k : ℕ} [NeZero k] {P Q : WSet X} (hP : IsNonneg P)
    (hQ : IsNonneg Q) (hmass : mass Q = mass P) (hOPT : 0 < optUnc k P) {ε : ℝ}
    (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (h12 : ∀ (C : Fin k → X) (β : Fin k → ℝ),
      |wsum Q (dualF (powCost 1 C) β) - wsum P (dualF (powCost 1 C) β)| ≤
        ε * Real.sqrt (optUnc k P * (optUnc k P + wsum P (assignL (powCost 1 C) β) +
          wsum Q (assignL (powCost 1 C) β)))) :
    IsCapCoreset k 1 (8 * ε) P Q := by
  refine ⟨hQ, hmass, fun C h hh => ?_⟩
  exact transfer_lemma hP hQ hmass (fun x i => by simp [powCost, dist_nonneg]) hh hOPT
    (optUnc_le hP C) hε hε8 (h12 C)

theorem markov_finite {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω) {a : ℝ} (ha : 0 < a) :
    ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Z ω), p ω ≤ (∑ ω, p ω * Z ω) / a := by
  classical
  rw [le_div_iff₀ ha, Finset.sum_mul]
  calc ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Z ω), p ω * a
      ≤ ∑ ω ∈ Finset.univ.filter (fun ω => a ≤ Z ω), p ω * Z ω :=
        Finset.sum_le_sum fun ω hω =>
          mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 (hp ω)
    _ ≤ ∑ ω, p ω * Z ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun ω _ _ => mul_nonneg (hp ω) (hZ ω)

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*}

noncomputable def expect {L m : ℕ} (p : Fin L → ℝ) (F : (Fin m → Fin L) → WSet X) :
    WSet X :=
  ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) • F ω

lemma prod_sum_single {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1) (g : Fin L → ℝ)
    (b0 : Fin m) :
    ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) * g (ω b0) = ∑ i, p i * g i := by
  classical
  have : ∀ ω : Fin m → Fin L, (∏ b, p (ω b)) * g (ω b0) =
      ∏ b, p (ω b) * (if b = b0 then g (ω b) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ b0]
    simp
  simp_rw [this]
  have hpu := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin L)))
    (fun b i => p i * if b = b0 then g i else 1)
  rw [Fintype.piFinset_univ] at hpu
  rw [← hpu]
  have e : ∀ b, ∑ i, p i * (if b = b0 then g i else 1) =
      if b = b0 then ∑ i, p i * g i else 1 := by
    intro b; split_ifs <;> simp [hp]
  simp_rw [e]
  rw [Finset.prod_ite_eq' Finset.univ b0]
  simp

lemma prod_sum_one {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1) :
    ∑ ω : Fin m → Fin L, ∏ b, p (ω b) = 1 := by
  have hpu := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin L)))
    (fun _ i => p i)
  rw [Fintype.piFinset_univ] at hpu
  rw [← hpu]
  simp [hp]

lemma expect_sum_draws {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1)
    (G : Fin L → WSet X) :
    expect (m := m) p (fun ω => ∑ b, G (ω b)) = (m : ℝ) • ∑ i, p i • G i := by
  classical
  ext x
  simp only [expect, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [prod_sum_single p hp (fun i => G i x)]
  simp [Finset.mul_sum]

theorem prop_4_3 (C : WSet X) (hC : IsNonneg C) (hn : 0 < mass C) (r : X → ℝ)
    {L : ℕ} (t : Fin L → ℝ) (B : Fin L → WSet X) (ht : ∀ s, 0 ≤ t s)
    (hB : ∀ s, IsBalancedPair C r (wsum C r / mass C) (B s))
    (hsum : ∑ s, t s = mass C) (hdec : ∑ s, t s • B s = C) {m : ℕ} (hm : 0 < m) :
    (∀ ω : Fin m → Fin L,
        IsNonneg (clusterSample C B ω) ∧
        mass (clusterSample C B ω) = mass C ∧
        wsum (clusterSample C B ω) r = wsum C r ∧
        (clusterSample C B ω).support ⊆ C.support ∧
        (clusterSample C B ω).support.card ≤ 2 * m) ∧
      expect (fun s => t s / mass C) (clusterSample (m := m) C B) = C := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun ω => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg hn.le hm'.le)
      (Finset.sum_nonneg fun b _ => (hB (ω b)).nonneg x)
  · rw [clusterSample, mass_smul, mass_finset_sum]
    simp only [(hB _).mass_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp
  · rw [clusterSample, wsum_smul, wsum_finset_sum]
    simp only [(hB _).cost_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · intro x hx
    by_contra hxC
    apply Finsupp.mem_support_iff.mp hx
    simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun b _ => Finsupp.notMem_support_iff.mp
      fun h => hxC ((hB (ω b)).supp_sub h), mul_zero]
  · calc (clusterSample C B ω).support.card
        ≤ (Finset.univ.biUnion fun b => (B (ω b)).support).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_biUnion]
          by_contra hno
          push Not at hno
          apply Finsupp.mem_support_iff.mp hx
          simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
            Finset.sum_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero fun b _ => Finsupp.notMem_support_iff.mp (hno b
            (Finset.mem_univ b)), mul_zero]
      _ ≤ ∑ b, (B (ω b)).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin m, 2 := Finset.sum_le_sum fun b _ => (hB (ω b)).card_le
      _ = 2 * m := by simp [mul_comm]
  · have hp : ∑ s, t s / mass C = 1 := by rw [← Finset.sum_div, hsum, div_self hn.ne']
    have : expect (fun s => t s / mass C) (clusterSample (m := m) C B) =
        (mass C / m) • expect (m := m) (fun s => t s / mass C) (fun ω => ∑ b, B (ω b)) := by
      simp only [expect, clusterSample, Finset.smul_sum, smul_smul, mul_comm]
    rw [this, expect_sum_draws _ hp, smul_smul]
    have e : mass C / m * m = mass C := by field_simp
    rw [e, Finset.smul_sum]
    conv_rhs => rw [← hdec]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1; field_simp

theorem budget_sum_le {k : ℕ} (Φ : Fin k → ℝ) (hΦ : ∀ j, 0 ≤ Φ j) (hS : 0 < ∑ j, Φ j)
    {T : ℝ} (hT : 0 ≤ T) :
    (∑ j, (⌈T * Φ j / ∑ i, Φ i⌉₊ : ℝ)) ≤ T + k := by
  calc (∑ j, (⌈T * Φ j / ∑ i, Φ i⌉₊ : ℝ)) ≤ ∑ j, (T * Φ j / ∑ i, Φ i + 1) :=
        Finset.sum_le_sum fun j _ =>
          (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hT (hΦ j)) hS.le)).le
    _ = T + k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        field_simp
        simp

theorem claim_5_1 {L m : ℕ} (p : Fin L → ℝ) (Qω : (Fin m → Fin L) → WSet X)
    (f : X → ℝ) :
    ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) * wsum (Qω ω) f = wsum (expect p Qω) f := by
  rw [expect, wsum_finset_sum]
  simp [wsum_smul]

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

section lipschitz

variable [PseudoMetricSpace X]

theorem dualF_lipschitz (C : ι → X) (β : ι → ℝ) (x y : X) :
    |dualF (powCost 1 C) β x - dualF (powCost 1 C) β y| ≤ dist x y := by
  have key : ∀ x y : X, dualF (powCost 1 C) β x ≤ dualF (powCost 1 C) β y + dist x y := by
    intro x y
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
      (fun i => powCost 1 C y i + β i)
    have h1 := dualF_le (powCost 1 C) β x i
    have h2 : dualF (powCost 1 C) β y = powCost 1 C y i + β i := hi
    simp only [powCost, pow_one] at h1 h2 ⊢
    have := dist_triangle x y (C i)
    linarith
  rw [abs_le]; constructor
  · have := key y x; rw [dist_comm] at this; linarith
  · linarith [key x y]

theorem pair_diff_le {R R' : WSet X} (hR : IsNonneg R) (hR' : IsNonneg R')
    (hm : mass R = mass R') (f : X → ℝ) (hf : ∀ x y, |f x - f y| ≤ dist x y) (a : X) :
    |wsum R f - wsum R' f| ≤ wsum R (fun x => dist x a) + wsum R' (fun x => dist x a) := by
  have e : wsum R f - wsum R' f =
      wsum R (fun x => f x - f a) - wsum R' (fun x => f x - f a) := by
    rw [wsum_fsub, wsum_fsub, wsum_const, wsum_const, hm]; ring
  have b1 : |wsum R (fun x => f x - f a)| ≤ wsum R (fun x => dist x a) := by
    rw [abs_le]; constructor
    · have hneg : wsum R (fun x => -dist x a) = - wsum R (fun x => dist x a) := by
        have := wsum_fsmul R (-1) (fun x => dist x a); simpa using this
      rw [← hneg]
      exact wsum_mono hR fun x _ => by have := hf x a; rw [abs_le] at this; linarith
    · exact wsum_mono hR fun x _ => (le_abs_self _).trans (hf x a)
  have b2 : |wsum R' (fun x => f x - f a)| ≤ wsum R' (fun x => dist x a) := by
    rw [abs_le]; constructor
    · have hneg : wsum R' (fun x => -dist x a) = - wsum R' (fun x => dist x a) := by
        have := wsum_fsmul R' (-1) (fun x => dist x a); simpa using this
      rw [← hneg]
      exact wsum_mono hR' fun x _ => by have := hf x a; rw [abs_le] at this; linarith
    · exact wsum_mono hR' fun x _ => (le_abs_self _).trans (hf x a)
  rw [e]
  exact (abs_sub _ _).trans (add_le_add b1 b2)

end lipschitz

lemma sgn_mul_self (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

end PD83

section proj
variable {d : ℕ}

end proj

lemma euc_norm_sq {J : Type*} [Fintype J] (x : EuclideanSpace ℝ J) : ‖x‖ ^ 2 = ∑ s, x s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

lemma grid_net (D : ℕ) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ G : Finset (EuclideanSpace ℝ (Fin D)), (G.card : ℝ) ≤ (2 * R * (D + 1) / α + 3) ^ D ∧
      ∀ y : EuclideanSpace ℝ (Fin D), ‖y‖ ≤ R → ∃ u ∈ G, ‖y - u‖ ≤ α := by
  classical
  set δ : ℝ := α / (D + 1) with hδ
  have hD1 : (0 : ℝ) < D + 1 := by positivity
  have hδ0 : 0 < δ := div_pos hα hD1
  set n : ℕ := ⌈R / δ⌉₊ with hn
  let pt : (Fin D → Fin (2 * n + 1)) → EuclideanSpace ℝ (Fin D) :=
    fun j => WithLp.toLp 2 (fun i => δ * (((j i : ℕ) : ℝ) - n))
  refine ⟨(univ : Finset (Fin D → Fin (2 * n + 1))).image pt, ?_, ?_⟩
  · have h1 : (((univ : Finset (Fin D → Fin (2 * n + 1))).image pt).card : ℝ) ≤
        ((2 * n + 1 : ℕ) : ℝ) ^ D := by
      have := Finset.card_image_le (s := (univ : Finset (Fin D → Fin (2 * n + 1)))) (f := pt)
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
      exact_mod_cast this
    refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ D)
    have hc : (n : ℝ) < R / δ + 1 := Nat.ceil_lt_add_one (div_nonneg hR hδ0.le)
    have e : R / δ = R * (D + 1) / α := by rw [hδ]; field_simp
    push_cast
    rw [e] at hc
    have : 2 * R * (D + 1) / α = 2 * (R * (D + 1) / α) := by ring
    linarith
  · intro y hy
    have hyi : ∀ i, |y i| ≤ R := by
      intro i
      have h1 : y i ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [euc_norm_sq]
        exact Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
      have h2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hy 2
      exact abs_le_of_sq_le_sq' (h1.trans h2) hR |> fun h => abs_le.mpr h
    have hRn : R / δ ≤ n := Nat.le_ceil _
    have hfl : ∀ i, -(n : ℤ) ≤ ⌊y i / δ⌋ ∧ ⌊y i / δ⌋ ≤ n := by
      intro i
      have hb := abs_le.mp (hyi i)
      have h1 : -(R / δ) ≤ y i / δ := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right hb.1 hδ0.le
      have h2 : y i / δ ≤ R / δ := div_le_div_of_nonneg_right hb.2 hδ0.le
      constructor
      · rw [Int.le_floor]; push_cast; linarith
      · have := Int.floor_le (y i / δ)
        have : (⌊y i / δ⌋ : ℝ) ≤ n := by linarith
        exact_mod_cast this
    let j : Fin D → Fin (2 * n + 1) := fun i =>
      ⟨(⌊y i / δ⌋ + n).toNat, by have := hfl i; omega⟩
    refine ⟨pt j, Finset.mem_image_of_mem _ (mem_univ _), ?_⟩
    have hpt : ∀ i, (pt j) i = δ * ⌊y i / δ⌋ := by
      intro i
      show δ * ((((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) - n) = _
      have h0 : 0 ≤ ⌊y i / δ⌋ + n := by have := hfl i; omega
      have : (((⌊y i / δ⌋ + n).toNat : ℕ) : ℝ) = ((⌊y i / δ⌋ + n : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      rw [this]; push_cast; ring
    have herr : ∀ i, (y i - (pt j) i) ^ 2 ≤ δ ^ 2 := by
      intro i
      rw [hpt]
      have h1 := Int.floor_le (y i / δ)
      have h2 := Int.lt_floor_add_one (y i / δ)
      have e1 : y i = δ * (y i / δ) := by field_simp
      have a1 : 0 ≤ y i - δ * ⌊y i / δ⌋ := by
        have := mul_le_mul_of_nonneg_left h1 hδ0.le; linarith
      have a2 : y i - δ * ⌊y i / δ⌋ ≤ δ := by
        have := mul_le_mul_of_nonneg_left h2.le hδ0.le; nlinarith
      exact pow_le_pow_left₀ a1 a2 2
    have hsq : ‖y - pt j‖ ^ 2 ≤ α ^ 2 := by
      rw [euc_norm_sq]
      calc ∑ s, (y - pt j) s ^ 2 ≤ ∑ _s : Fin D, δ ^ 2 :=
            Finset.sum_le_sum fun s _ => by simpa using herr s
        _ = D * δ ^ 2 := by simp
        _ ≤ α ^ 2 := by
          rw [hδ, div_pow]
          have : (D : ℝ) ≤ (D + 1) ^ 2 := by nlinarith
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg α]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hα.le two_ne_zero).mp hsq

lemma subspace_net {J : Type*} [Fintype J] (V : Submodule ℝ (J → ℝ)) {D : ℕ}
    (hD : Module.finrank ℝ V ≤ D) {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ), (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ D ∧
      ∀ v ∈ V, ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 := by
  classical
  let e : (J → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ J := (WithLp.linearEquiv 2 ℝ (J → ℝ)).symm
  have he : ∀ x, ‖e x‖ ^ 2 = ∑ s, x s ^ 2 := fun x => by rw [euc_norm_sq]; rfl
  let V' : Submodule ℝ (EuclideanSpace ℝ J) := V.map (e : (J → ℝ) →ₗ[ℝ] _)
  have hD' : Module.finrank ℝ V' = Module.finrank ℝ V := LinearEquiv.finrank_map_eq e V
  let b := stdOrthonormalBasis ℝ V'
  obtain ⟨G, hG, hGnet⟩ := grid_net (Module.finrank ℝ V') hR hα
  refine ⟨G.image (fun y => e.symm ((b.repr.symm y : V') : EuclideanSpace ℝ J)), ?_, ?_⟩
  · refine (Nat.cast_le.mpr Finset.card_image_le).trans (hG.trans ?_)
    have hVN : Module.finrank ℝ V ≤ Fintype.card J := by
      have := Submodule.finrank_le V; rwa [Module.finrank_fintype_fun_eq_card] at this
    have hb1 : (1 : ℝ) ≤ 2 * R * (Fintype.card J + 1) / α + 3 := by
      have : 0 ≤ 2 * R * (Fintype.card J + 1) / α := by positivity
      linarith
    calc (2 * R * (Module.finrank ℝ V' + 1) / α + 3) ^ Module.finrank ℝ V'
        ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ Module.finrank ℝ V' := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : (Module.finrank ℝ V' : ℝ) ≤ Fintype.card J := by rw [hD']; exact_mod_cast hVN
          have : 2 * R * (Module.finrank ℝ V' + 1) ≤ 2 * R * (Fintype.card J + 1) := by
            have := mul_le_mul_of_nonneg_left (show (Module.finrank ℝ V' : ℝ) + 1 ≤ Fintype.card J + 1 by
              linarith) (show 0 ≤ 2 * R by linarith)
            linarith
          have := div_le_div_of_nonneg_right this hα.le
          linarith
      _ ≤ _ := pow_le_pow_right₀ hb1 (by rw [hD']; exact hD)
  · intro v hv hvR
    let w : V' := ⟨e v, Submodule.mem_map_of_mem hv⟩
    have hw : ‖b.repr w‖ ≤ R := by
      rw [LinearIsometryEquiv.norm_map]
      have h1 : ‖w‖ ^ 2 ≤ R ^ 2 := by
        show ‖e v‖ ^ 2 ≤ R ^ 2
        rw [he]; exact hvR
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp h1
    obtain ⟨u, hu, hyu⟩ := hGnet _ hw
    refine ⟨_, Finset.mem_image_of_mem _ hu, ?_⟩
    have h2 : ∑ s, (v s - (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) s) ^ 2 =
        ‖b.repr w - u‖ ^ 2 := by
      have : ‖b.repr w - u‖ = ‖w - b.repr.symm u‖ := by
        rw [← LinearIsometryEquiv.norm_map b.repr.symm, map_sub,
          LinearIsometryEquiv.symm_apply_apply]
      have h3 : ‖w - b.repr.symm u‖ =
          ‖e v - ((b.repr.symm u : V') : EuclideanSpace ℝ J)‖ := rfl
      have hz : ((b.repr.symm u : V') : EuclideanSpace ℝ J) =
          e (e.symm ((b.repr.symm u : V') : EuclideanSpace ℝ J)) :=
        (e.apply_symm_apply _).symm
      rw [this, h3, hz, ← map_sub, he]
      rfl
    rw [h2]
    exact pow_le_pow_left₀ (norm_nonneg _) hyu 2

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma Φ_pos (j : Fin A.κ) : 0 < A.Φ j := A.cost_pos j

lemma Φtot_pos_of (j : Fin A.κ) : 0 < A.Φtot :=
  lt_of_lt_of_le (A.Φ_pos j)
    (Finset.single_le_sum (fun i _ => (A.Φ_pos i).le) (Finset.mem_univ j))

lemma sum_pair_wsum (T : ℝ) (ω : A.Ω T) (f : X → ℝ) :
    ∑ s, wsum (A.pair T ω s) f = wsum (A.sample T ω) f - wsum A.retained f := by
  rw [sample, wsum_add, wsum_finset_sum, Fintype.sum_sigma]
  simp only [pair, clusterSample, wsum_smul, wsum_finset_sum, Finset.mul_sum]
  ring

lemma pair_balanced (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    IsBalancedPair (A.part s.1) (A.rz s.1) (A.Φ s.1 / mass (A.part s.1))
      (A.B s.1 (ω s.1 s.2)) :=
  (A.selected_spec s.1).2.1 _

lemma pair_nonneg (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) : IsNonneg (A.pair T ω s) := fun x => by
  simp only [pair, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg (mass_nonneg (A.nonneg _)) (Nat.cast_nonneg _))
    ((A.pair_balanced T ω s).nonneg x)

lemma pair_mass (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    mass (A.pair T ω s) = mass (A.part s.1) / A.m T s.1 := by
  rw [pair, mass_smul, (A.pair_balanced T ω s).mass_eq, mul_one]

lemma pair_cost (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    wsum (A.pair T ω s) (fun x => dist x (A.center s.1) ^ z) = A.Φ s.1 / A.m T s.1 := by
  rw [pair, wsum_smul]
  change mass (A.part s.1) / A.m T s.1 * wsum _ (A.rz s.1) = _
  rw [(A.pair_balanced T ω s).cost_eq]
  have := A.mass_pos s.1
  field_simp

lemma m_pos (T : ℝ) (s : A.Pairs T) : 0 < (A.m T s.1 : ℝ) := by
  have := s.2.pos; exact_mod_cast this

lemma cost_div_m_le (T : ℝ) (hT : 0 < T) (j : Fin A.κ) (hm : 0 < (A.m T j : ℝ)) :
    A.Φ j / A.m T j ≤ A.Φtot / T := by
  have hΦ := A.Φ_pos j
  have hΦt := A.Φtot_pos_of j
  have hle : T * A.Φ j / A.Φtot ≤ A.m T j := Nat.le_ceil _
  rw [div_le_div_iff₀ hm hT]
  rw [div_le_iff₀ hΦt] at hle
  nlinarith

lemma sum_cost_div_m_le (T : ℝ) : ∑ s : A.Pairs T, A.Φ s.1 / A.m T s.1 ≤ A.Φtot := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (A.m T j) with h | h
  · rw [h]; simp; exact (A.Φ_pos j).le
  · have : (0 : ℝ) < A.m T j := by exact_mod_cast h
    rw [mul_div_cancel₀ _ this.ne']

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma card_pairs_le (T : ℝ) (hT : 0 ≤ T) : (Fintype.card (A.Pairs T) : ℝ) ≤ T + k := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  push_cast
  rcases Nat.eq_zero_or_pos A.κ with h0 | hpos
  · have : IsEmpty (Fin A.κ) := by rw [h0]; infer_instance
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  · have hΦt := A.Φtot_pos_of ⟨0, hpos⟩
    have h1 : ∀ j, (A.m T j : ℝ) ≤ T * A.Φ j / A.Φtot + 1 := fun j =>
      (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hT (A.Φ_pos j).le) hΦt.le)).le
    calc ∑ j, (A.m T j : ℝ) ≤ ∑ j, (T * A.Φ j / A.Φtot + 1) := Finset.sum_le_sum fun j _ => h1 j
      _ = T + A.κ := by
          rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
          have : ∑ j, A.Φ j = A.Φtot := rfl
          rw [this, mul_div_assoc, div_self hΦt.ne', mul_one]
          simp
      _ ≤ T + k := by
          have : (A.κ : ℝ) ≤ k := by exact_mod_cast A.hκ
          linarith

end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

end L72

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

end L94

namespace A94

end A94

end CapCoreset
end

section
namespace CapCoreset
open Finset

namespace T55

lemma sum_pi_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] (g : ∀ i, κ i → ℝ) :
    ∑ ω : (∀ i, κ i), ∏ i, g i (ω i) = ∏ i, ∑ w, g i w := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma marg_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (q : ∀ i, κ i → ℝ) (hq : ∀ i, ∑ w, q i w = 1) (j0 : ι) (F : κ j0 → ℝ) :
    ∑ ω : (∀ i, κ i), (∏ i, q i (ω i)) * F (ω j0) = ∑ w, q j0 w * F w := by
  set g : ∀ i, κ i → ℝ := Function.update q j0 (fun w => q j0 w * F w) with hg
  have h1 : ∀ ω : (∀ i, κ i), (∏ i, q i (ω i)) * F (ω j0) = ∏ i, g i (ω i) := by
    intro ω
    have : ∀ i, g i (ω i) = q i (ω i) * (if i = j0 then F (ω j0) else 1) := by
      intro i
      by_cases hi : i = j0
      · subst hi; simp [g]
      · simp [g, Function.update_of_ne hi, hi]
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_mul_distrib,
      Finset.prod_ite_eq']
    simp
  have h2 : ∀ i, ∑ w, g i w = if i = j0 then ∑ w, q j0 w * F w else 1 := by
    intro i
    by_cases hi : i = j0
    · subst hi; simp [g]
    · simp [g, Function.update_of_ne hi, hi, hq i]
  simp_rw [h1]
  rw [sum_pi_prod, Finset.prod_congr rfl (fun i _ => h2 i), Finset.prod_ite_eq']
  simp

lemma weighted_cs {ι : Type*} (s : Finset ι) (p a w : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hw : ∀ i ∈ s, 0 < w i) (hS : 0 < ∑ i ∈ s, p i * w i) :
    (∑ i ∈ s, p i * a i) ^ 2 ≤ (∑ i ∈ s, p i * w i) * ∑ i ∈ s, p i * (a i ^ 2 / w i) := by
  set S := ∑ i ∈ s, p i * w i
  set X := ∑ i ∈ s, p i * a i
  set c := X / S
  have h0 : 0 ≤ ∑ i ∈ s, p i * ((a i - c * w i) ^ 2 / w i) :=
    sum_nonneg fun i hi => mul_nonneg (hp i hi) (div_nonneg (sq_nonneg _) (hw i hi).le)
  have hexp : ∑ i ∈ s, p i * ((a i - c * w i) ^ 2 / w i) =
      ∑ i ∈ s, p i * (a i ^ 2 / w i) - 2 * c * X + c ^ 2 * S := by
    rw [show X = ∑ i ∈ s, p i * a i from rfl, show S = ∑ i ∈ s, p i * w i from rfl,
      mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := (hw i hi).ne'
    field_simp
    ring
  rw [hexp] at h0
  have hc : c * S = X := by simp only [c]; field_simp
  nlinarith

end T55

open T55 in

theorem dudley_fintype (hD : DudleyInequality) : ∃ C : ℝ, 0 < C ∧
    ∀ (J : Type) [Fintype J] [DecidableEq J] (V : Set (J → ℝ)) (R : ℝ), 0 < R →
      (∀ v ∈ V, ∑ s, v s ^ 2 ≤ R ^ 2) → ∀ (L : ℕ) (nets : ℕ → Finset (J → ℝ)),
      (∀ j ≤ L, IsNet V (R / 2 ^ j) (nets j)) →
      radSupSq V ≤ C * (Fintype.card J * (R / 2 ^ L) ^ 2 +
        (∑ j ∈ range (L + 1), R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))) ^ 2) := by
  obtain ⟨C, hC, hDud⟩ := hD
  refine ⟨C, hC, ?_⟩
  intro J _ _ V R hR hV L nets hnets
  classical
  let e : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  let tr : (J → ℝ) → (Fin (Fintype.card J) → ℝ) := fun v => v ∘ e.symm
  have hfull : ∀ j, ∃ M : Finset (J → ℝ), IsNet V (R / 2 ^ j) M ∧ (j ≤ L → M = nets j) := by
    intro j
    by_cases hj : j ≤ L
    · exact ⟨nets j, hnets j hj, fun _ => rfl⟩
    · obtain ⟨M, -, hM⟩ := subspace_net (⊤ : Submodule ℝ (J → ℝ)) (D := Fintype.card J)
        (by simp) hR.le (α := R / 2 ^ j) (by positivity)
      exact ⟨M, fun v hv => hM v trivial (hV v hv), fun h => absurd h hj⟩
  choose M hM hMeq using hfull
  set V' : Set (Fin (Fintype.card J) → ℝ) := tr '' V with hV'def
  have hV' : ∀ v ∈ V', ∑ i, v i ^ 2 ≤ R ^ 2 := by
    rintro _ ⟨v, hv, rfl⟩
    calc ∑ i, tr v i ^ 2 = ∑ s, v s ^ 2 := e.symm.sum_comp (fun s => v s ^ 2)
      _ ≤ R ^ 2 := hV v hv
  have hM' : ∀ j, IsNet V' (R / 2 ^ j) ((M j).image tr) := by
    rintro j _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, hvu⟩ := hM j v hv
    refine ⟨tr u, mem_image_of_mem _ hu, ?_⟩
    calc ∑ i, (tr v i - tr u i) ^ 2 = ∑ s, (v s - u s) ^ 2 :=
          e.symm.sum_comp (fun s => (v s - u s) ^ 2)
      _ ≤ _ := hvu
  have hmain := hDud (Fintype.card J) V' R hR hV' (fun j => (M j).image tr) hM' L
  have hrad : radSupSq V = radSupSq V' := by
    unfold radSupSq
    let E2 : (J → Bool) ≃ (Fin (Fintype.card J) → Bool) := e.arrowCongr (Equiv.refl Bool)
    have hcard : (Fintype.card (J → Bool) : ℝ) = Fintype.card (Fin (Fintype.card J) → Bool) := by
      exact_mod_cast Fintype.card_congr E2
    rw [hcard, ← E2.sum_comp]
    congr 1
    refine sum_congr rfl fun σ _ => ?_
    rw [hV'def, Set.image_image]
    congr 2
    funext v
    congr 1
    exact (e.symm.sum_comp (fun s => sgn (σ s) * v s)).symm
  have hterm : ∀ j ∈ range (L + 1),
      R / 2 ^ j * Real.sqrt (Real.log (2 * ((M j).image tr).card)) ≤
        R / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card)) := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hj)
    rw [← hMeq j hjL]
    have hc : (((M j).image tr).card : ℝ) ≤ (M j).card := by exact_mod_cast card_image_le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.sqrt_le_sqrt
    rcases Nat.eq_zero_or_pos ((M j).image tr).card with h0 | hpos
    · rw [h0, Nat.cast_zero, mul_zero, Real.log_zero]
      have : (2 : ℝ) * (M j).card = ((2 * (M j).card : ℕ) : ℝ) := by push_cast; ring
      rw [this]; exact Real.log_natCast_nonneg _
    · have : (0 : ℝ) < ((M j).image tr).card := by exact_mod_cast hpos
      exact Real.log_le_log (by positivity) (by linarith)
  have hS1 : 0 ≤ ∑ j ∈ range (L + 1),
      R / 2 ^ j * Real.sqrt (Real.log (2 * ((M j).image tr).card)) :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ hS1 (sum_le_sum hterm) 2
  rw [hrad]
  refine hmain.trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) hC.le

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma t_nonneg (j : Fin A.κ) (l : Fin (A.L j)) : 0 ≤ A.t j l :=
  (A.selected_spec j).1 l

lemma t_sum (j : Fin A.κ) : ∑ l, A.t j l = mass (A.part j) :=
  (A.selected_spec j).2.2.1

lemma dec_sum (j : Fin A.κ) : ∑ l, A.t j l • A.B j l = A.part j := by
  have h := (A.selected_spec j).2.2.2
  have hn := (A.mass_pos j).ne'
  have h2 := congrArg (fun W => mass (A.part j) • W) h
  simp only [smul_sum, smul_smul] at h2
  rw [mul_inv_cancel₀ hn, one_smul] at h2
  rw [← h2]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  change A.t j l = mass (A.part j) * (A.t j l / mass (A.part j))
  field_simp

lemma q_sum (T : ℝ) (j : Fin A.κ) :
    ∑ w : Fin (A.m T j) → Fin (A.L j), ∏ b, A.t j (w b) / mass (A.part j) = 1 :=
  prod_sum_one _ (by rw [← sum_div, A.t_sum, div_self (A.mass_pos j).ne'])

lemma prob_nonneg (T : ℝ) (ω : A.Ω T) : 0 ≤ A.prob T ω :=
  prod_nonneg fun j _ => prod_nonneg fun _ _ => div_nonneg (A.t_nonneg _ _) (A.mass_pos j).le

lemma sum_prob (T : ℝ) : ∑ ω, A.prob T ω = 1 := by
  calc ∑ ω, A.prob T ω = ∏ j, ∑ w : Fin (A.m T j) → Fin (A.L j),
        ∏ b, A.t j (w b) / mass (A.part j) :=
        T55.sum_pi_prod (fun j (w : Fin (A.m T j) → Fin (A.L j)) =>
          ∏ b, A.t j (w b) / mass (A.part j))
    _ = 1 := prod_eq_one fun j _ => A.q_sum T j

lemma marg_cluster (T : ℝ) (j0 : Fin A.κ) (F : (Fin (A.m T j0) → Fin (A.L j0)) → ℝ) :
    ∑ ω, A.prob T ω * F (ω j0) =
      ∑ w, (∏ b, A.t j0 (w b) / mass (A.part j0)) * F w :=
  T55.marg_pi (fun j (w : Fin (A.m T j) → Fin (A.L j)) => ∏ b, A.t j (w b) / mass (A.part j))
    (A.q_sum T) j0 F

lemma m_pos' {T : ℝ} (hT : 0 < T) (j : Fin A.κ) : 0 < A.m T j :=
  Nat.ceil_pos.2 (div_pos (mul_pos hT (A.Φ_pos j)) (A.Φtot_pos_of j))

lemma cluster_props {T : ℝ} (hT : 0 < T) (j : Fin A.κ) :
    (∀ ω : Fin (A.m T j) → Fin (A.L j),
        IsNonneg (clusterSample (A.part j) (A.B j) ω) ∧
        mass (clusterSample (A.part j) (A.B j) ω) = mass (A.part j) ∧
        wsum (clusterSample (A.part j) (A.B j) ω) (A.rz j) = wsum (A.part j) (A.rz j) ∧
        (clusterSample (A.part j) (A.B j) ω).support ⊆ (A.part j).support ∧
        (clusterSample (A.part j) (A.B j) ω).support.card ≤ 2 * A.m T j) ∧
      expect (fun s => A.t j s / mass (A.part j))
        (clusterSample (m := A.m T j) (A.part j) (A.B j)) = A.part j :=
  prop_4_3 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j) (A.t j) (A.B j) (A.t_nonneg j)
    (fun l => (A.selected_spec j).2.1 l) (A.t_sum j) (A.dec_sum j)
    (A.m_pos' hT j)

lemma sample_nonneg {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : IsNonneg (A.sample T ω) := fun x => by
  simp only [sample, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact add_nonneg (A.retained_nonneg x)
    (sum_nonneg fun j _ => ((A.cluster_props hT j).1 (ω j)).1 x)

lemma sample_mass {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : mass (A.sample T ω) = mass P := by
  conv_rhs => rw [← A.sum_eq]
  rw [sample, mass_add, mass_add, mass_finset_sum, mass_finset_sum]
  congr 1
  exact sum_congr rfl fun j _ => ((A.cluster_props hT j).1 (ω j)).2.1

lemma unbiased {T : ℝ} (hT : 0 < T) (g : X → ℝ) :
    ∑ ω, A.prob T ω * wsum (A.sample T ω) g = wsum P g := by
  have hc : ∀ j, ∑ w : Fin (A.m T j) → Fin (A.L j), (∏ b, A.t j (w b) / mass (A.part j)) *
      wsum (clusterSample (A.part j) (A.B j) w) g = wsum (A.part j) g := fun j => by
    rw [claim_5_1 (fun l => A.t j l / mass (A.part j)), (A.cluster_props hT j).2]
  calc ∑ ω, A.prob T ω * wsum (A.sample T ω) g
      = ∑ ω, (A.prob T ω * wsum A.retained g +
          ∑ j, A.prob T ω * wsum (clusterSample (A.part j) (A.B j) (ω j)) g) := by
        refine sum_congr rfl fun ω _ => ?_
        rw [sample, wsum_add, wsum_finset_sum, mul_add, mul_sum]
    _ = wsum A.retained g + ∑ j, wsum (A.part j) g := by
        rw [sum_add_distrib, ← sum_mul, A.sum_prob, one_mul, sum_comm]
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [A.marg_cluster T j (fun w => wsum (clusterSample (A.part j) (A.B j) w) g)]
        exact hc j
    _ = wsum P g := by
        conv_rhs => rw [← A.sum_eq]
        rw [wsum_add, wsum_finset_sum]

def sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) : A.Ω T :=
  fun j b => if σ ⟨j, b⟩ then ω j b else ω' j b

lemma sw_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    A.sw T σ (A.sw T σ ω ω') (A.sw T σ ω' ω) = ω := by
  funext j b
  simp only [sw]
  split_ifs <;> rfl

lemma pair_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) (s : A.Pairs T) :
    A.pair T (A.sw T σ ω ω') s = if σ s then A.pair T ω s else A.pair T ω' s := by
  obtain ⟨j, b⟩ := s
  by_cases h : σ ⟨j, b⟩ <;> simp [pair, sw, h]

lemma prob_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    A.prob T (A.sw T σ ω ω') * A.prob T (A.sw T σ ω' ω) = A.prob T ω * A.prob T ω' := by
  simp only [prob, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => prod_congr rfl fun b _ => ?_
  simp only [sw]
  split_ifs <;> ring

lemma wsum_sample_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) (g : X → ℝ) :
    wsum (A.sample T (A.sw T σ ω ω')) g + wsum (A.sample T (A.sw T σ ω' ω)) g =
      wsum (A.sample T ω) g + wsum (A.sample T ω') g := by
  have e := fun x => A.sum_pair_wsum T x g
  have h1 := e (A.sw T σ ω ω')
  have h2 := e (A.sw T σ ω' ω)
  have h3 := e ω
  have h4 := e ω'
  have hs : ∑ s, wsum (A.pair T (A.sw T σ ω ω') s) g + ∑ s, wsum (A.pair T (A.sw T σ ω' ω) s) g
      = ∑ s, wsum (A.pair T ω s) g + ∑ s, wsum (A.pair T ω' s) g := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [A.pair_sw, A.pair_sw]
    split_ifs <;> ring
  linarith

lemma errVec_sw {ι : Type*} [Fintype ι] [Nonempty ι] (T η : ℝ) (σ : A.Pairs T → Bool)
    (ω ω' : A.Ω T) (D : X → ι → ℝ) (β : ι → ℝ) (s : A.Pairs T) :
    A.errVec T η (A.sw T σ ω ω') (A.sw T σ ω' ω) D β s = sgn (σ s) * A.errVec T η ω ω' D β s := by
  have hden : A.Φtot + wsum (A.sample T (A.sw T σ ω ω')) (assignL D β) +
      wsum (A.sample T (A.sw T σ ω' ω)) (assignL D β) =
      A.Φtot + wsum (A.sample T ω) (assignL D β) + wsum (A.sample T ω') (assignL D β) := by
    rw [add_assoc, A.wsum_sample_sw, ← add_assoc]
  simp only [errVec]
  rw [hden, A.pair_sw, A.pair_sw]
  by_cases h : σ s <;> simp [h, sgn] <;> ring

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k 1 P αref)

lemma powCost_one_nonneg (C : Fin k → X) : ∀ x i, 0 ≤ powCost 1 C x i := fun x i => by
  simp [powCost, dist_nonneg]

lemma wsum_sample_assignL_nonneg {T : ℝ} (hT : 0 < T) (ω : A.Ω T) (C : Fin k → X)
    (β : Fin k → ℝ) : 0 ≤ wsum (A.sample T ω) (assignL (powCost 1 C) β) :=
  wsum_nonneg (A.sample_nonneg hT ω) fun x _ => assignL_nonneg (powCost_one_nonneg C) β x

lemma errVec_eq (T : ℝ) (ω ω' : A.Ω T) (C : Fin k → X) (β : Fin k → ℝ) (s : A.Pairs T) :
    A.errVec T 1 ω ω' (powCost 1 C) β s =
      (wsum (A.pair T ω s) (dualF (powCost 1 C) β) -
        wsum (A.pair T ω' s) (dualF (powCost 1 C) β)) /
      Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 C) β) +
        wsum (A.sample T ω') (assignL (powCost 1 C) β)) / T) := by
  simp only [errVec, one_pow, mul_one]

lemma errVec_sq_le {T : ℝ} (hT : 0 < T) (ω ω' : A.Ω T) (C : Fin k → X) (β : Fin k → ℝ) :
    ∑ s, (A.errVec T 1 ω ω' (powCost 1 C) β s) ^ 2 ≤ 4 := by
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp
  obtain ⟨s0⟩ := hne
  have hΦ := A.Φtot_pos_of s0.1
  have hS := A.wsum_sample_assignL_nonneg hT ω C β
  have hS' := A.wsum_sample_assignL_nonneg hT ω' C β
  have hDen : A.Φtot ^ 2 / T ≤ A.Φtot * (A.Φtot + wsum (A.sample T ω)
      (assignL (powCost 1 C) β) + wsum (A.sample T ω') (assignL (powCost 1 C) β)) / T := by
    apply div_le_div_of_nonneg_right _ hT.le
    nlinarith
  have hDen0 : 0 < A.Φtot * (A.Φtot + wsum (A.sample T ω)
      (assignL (powCost 1 C) β) + wsum (A.sample T ω') (assignL (powCost 1 C) β)) / T :=
    lt_of_lt_of_le (by positivity) hDen
  have hdiff : ∀ s, |wsum (A.pair T ω s) (dualF (powCost 1 C) β) -
      wsum (A.pair T ω' s) (dualF (powCost 1 C) β)| ≤ 2 * (A.Φ s.1 / A.m T s.1) := by
    intro s
    have h := pair_diff_le (A.pair_nonneg T ω s) (A.pair_nonneg T ω' s)
      (by rw [A.pair_mass, A.pair_mass]) _ (dualF_lipschitz C β) (A.center s.1)
    have hc := A.pair_cost T ω s
    have hc' := A.pair_cost T ω' s
    simp only [pow_one] at hc hc'
    rw [hc, hc'] at h
    linarith
  have hcs : ∀ s : A.Pairs T, A.Φ s.1 / A.m T s.1 ≤ A.Φtot / T :=
    fun s => A.cost_div_m_le T hT s.1 (A.m_pos T s)
  have hcs0 : ∀ s : A.Pairs T, 0 ≤ A.Φ s.1 / A.m T s.1 :=
    fun s => div_nonneg (A.Φ_pos s.1).le (A.m_pos T s).le
  have hsum := A.sum_cost_div_m_le T
  set Den := A.Φtot * (A.Φtot + wsum (A.sample T ω)
      (assignL (powCost 1 C) β) + wsum (A.sample T ω') (assignL (powCost 1 C) β)) / T
    with hDdef
  calc ∑ s, (A.errVec T 1 ω ω' (powCost 1 C) β s) ^ 2
      = ∑ s, (wsum (A.pair T ω s) (dualF (powCost 1 C) β) -
          wsum (A.pair T ω' s) (dualF (powCost 1 C) β)) ^ 2 / Den := by
        refine sum_congr rfl fun s _ => ?_
        rw [A.errVec_eq, div_pow, Real.sq_sqrt hDen0.le]
    _ ≤ ∑ s : A.Pairs T, 4 * (A.Φtot / T) * (A.Φ s.1 / A.m T s.1) / Den := by
        refine sum_le_sum fun s _ => div_le_div_of_nonneg_right ?_ hDen0.le
        have h1 : (wsum (A.pair T ω s) (dualF (powCost 1 C) β) -
            wsum (A.pair T ω' s) (dualF (powCost 1 C) β)) ^ 2 ≤
              (2 * (A.Φ s.1 / A.m T s.1)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hdiff s) 2
        nlinarith [hcs s, hcs0 s]
    _ = 4 * (A.Φtot / T) * (∑ s : A.Pairs T, A.Φ s.1 / A.m T s.1) / Den := by
        rw [← sum_div, ← mul_sum]
    _ ≤ 4 * (A.Φtot / T) * A.Φtot / Den := by
        apply div_le_div_of_nonneg_right _ hDen0.le
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 4 := by
        rw [div_le_iff₀ hDen0]
        have : 4 * (A.Φtot / T) * A.Φtot = 4 * (A.Φtot ^ 2 / T) := by ring
        rw [this]
        linarith

lemma errVec_sum (T : ℝ) (ω ω' : A.Ω T) (C : Fin k → X) (β : Fin k → ℝ) :
    ∑ s, A.errVec T 1 ω ω' (powCost 1 C) β s =
      (wsum (A.sample T ω) (dualF (powCost 1 C) β) -
        wsum (A.sample T ω') (dualF (powCost 1 C) β)) /
      Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 C) β) +
        wsum (A.sample T ω') (assignL (powCost 1 C) β)) / T) := by
  simp only [A.errVec_eq]
  rw [← sum_div, sum_sub_distrib, A.sum_pair_wsum, A.sum_pair_wsum]
  ring

noncomputable def Ysym (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) : ℝ :=
  sSup ((fun v : A.Pairs T → ℝ => (∑ s, sgn (σ s) * v s) ^ 2) '' A.errVecs T ω ω')

lemma sq_signed_le {J : Type*} [Fintype J] (σ : J → Bool) (v : J → ℝ) :
    (∑ s, sgn (σ s) * v s) ^ 2 ≤ Fintype.card J * ∑ s, v s ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun s => sgn (σ s)) v
  have h1 : ∑ s, sgn (σ s) ^ 2 = Fintype.card J := by
    simp only [sq, sgn_mul_self, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rwa [h1] at h

lemma Ysym_bdd {T : ℝ} (hT : 0 < T) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    BddAbove ((fun v : A.Pairs T → ℝ => (∑ s, sgn (σ s) * v s) ^ 2) '' A.errVecs T ω ω') := by
  refine ⟨Fintype.card (A.Pairs T) * 4, ?_⟩
  rintro _ ⟨v, ⟨C, β, rfl⟩, rfl⟩
  exact (sq_signed_le σ _).trans
    (mul_le_mul_of_nonneg_left (A.errVec_sq_le hT ω ω' C β) (Nat.cast_nonneg _))

lemma le_Ysym {T : ℝ} (hT : 0 < T) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) (C : Fin k → X)
    (β : Fin k → ℝ) :
    (∑ s, sgn (σ s) * A.errVec T 1 ω ω' (powCost 1 C) β s) ^ 2 ≤ A.Ysym T σ ω ω' :=
  le_csSup (A.Ysym_bdd hT σ ω ω') ⟨_, ⟨C, β, rfl⟩, rfl⟩

lemma Ysym_nonneg (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) : 0 ≤ A.Ysym T σ ω ω' :=
  Real.sSup_nonneg (by rintro _ ⟨v, _, rfl⟩; positivity)

lemma sgn_true : sgn true = 1 := by simp [sgn]

lemma Ysym_sw (T : ℝ) (σ : A.Pairs T → Bool) (ω ω' : A.Ω T) :
    A.Ysym T (fun _ => true) (A.sw T σ ω ω') (A.sw T σ ω' ω) = A.Ysym T σ ω ω' := by
  have hset : A.errVecs T (A.sw T σ ω ω') (A.sw T σ ω' ω) =
      (fun v s => sgn (σ s) * v s) '' A.errVecs T ω ω' := by
    ext v
    constructor
    · rintro ⟨C, β, rfl⟩
      exact ⟨_, ⟨C, β, rfl⟩, funext fun s => (A.errVec_sw T 1 σ ω ω' _ β s).symm⟩
    · rintro ⟨_, ⟨C, β, rfl⟩, rfl⟩
      exact ⟨C, β, funext fun s => (A.errVec_sw T 1 σ ω ω' _ β s).symm⟩
  unfold Ysym
  rw [hset, Set.image_image]
  congr 2
  funext v
  simp only [sgn_true, one_mul]

lemma sym_sum (T : ℝ) (σ : A.Pairs T → Bool) :
    ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.Ysym T (fun _ => true) x.1 x.2 =
      ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.Ysym T σ x.1 x.2 := by
  let e : Equiv.Perm (A.Ω T × A.Ω T) :=
    Function.Involutive.toPerm (fun x => (A.sw T σ x.1 x.2, A.sw T σ x.2 x.1))
      (fun x => Prod.ext (A.sw_sw T σ x.1 x.2) (A.sw_sw T σ x.2 x.1))
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  change A.prob T (A.sw T σ x.1 x.2) * A.prob T (A.sw T σ x.2 x.1) * A.Ysym T (fun _ => true) (A.sw T σ x.1 x.2) (A.sw T σ x.2 x.1) = _
  rw [A.Ysym_sw, A.prob_sw]

lemma sum_Y_eq_rad (T : ℝ) :
    ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.Ysym T (fun _ => true) x.1 x.2 =
      ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * radSupSq (A.errVecs T x.1 x.2) := by
  have hr : ∀ x : A.Ω T × A.Ω T, radSupSq (A.errVecs T x.1 x.2) =
      (∑ σ, A.Ysym T σ x.1 x.2) / (Fintype.card (A.Pairs T → Bool) : ℝ) := fun x => rfl
  have hc : (0 : ℝ) < Fintype.card (A.Pairs T → Bool) := by exact_mod_cast Fintype.card_pos
  simp_rw [hr]
  calc ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 * A.Ysym T (fun _ => true) x.1 x.2
      = (∑ σ : A.Pairs T → Bool, ∑ x : A.Ω T × A.Ω T,
          A.prob T x.1 * A.prob T x.2 * A.Ysym T (fun _ => true) x.1 x.2) /
            (Fintype.card (A.Pairs T → Bool) : ℝ) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; field_simp
    _ = (∑ σ : A.Pairs T → Bool, ∑ x : A.Ω T × A.Ω T,
          A.prob T x.1 * A.prob T x.2 * A.Ysym T σ x.1 x.2) /
            (Fintype.card (A.Pairs T → Bool) : ℝ) := by
        rw [sum_congr rfl fun σ _ => A.sym_sum T σ]
    _ = _ := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun x _ => ?_
        rw [← mul_sum, mul_div_assoc]

lemma ratio_le {T : ℝ} (hT : 0 < T) (hΦ : 0 < A.Φtot) (ω : A.Ω T) (C : Fin k → X)
    (β : Fin k → ℝ) :
    (wsum (A.sample T ω) (dualF (powCost 1 C) β) - wsum P (dualF (powCost 1 C) β)) ^ 2 ≤
      (1 / T * ∑ ω', A.prob T ω' * (∑ s, A.errVec T 1 ω ω' (powCost 1 C) β s) ^ 2) *
        (A.Φtot * (A.Φtot + wsum P (assignL (powCost 1 C) β) +
          wsum (A.sample T ω) (assignL (powCost 1 C) β))) := by
  set F := dualF (powCost 1 C) β with hF
  set ℓ := assignL (powCost 1 C) β with hℓ
  have hS := A.wsum_sample_assignL_nonneg hT ω C β
  have hS' := fun ω' => A.wsum_sample_assignL_nonneg hT ω' C β
  have hw : ∀ ω' ∈ (univ : Finset (A.Ω T)),
      0 < A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ :=
    fun ω' _ => by linarith [hS' ω']
  have hsp := A.sum_prob T
  have hPℓ : wsum P ℓ = ∑ ω', A.prob T ω' * wsum (A.sample T ω') ℓ := (A.unbiased hT ℓ).symm
  have hPF : wsum P F = ∑ ω', A.prob T ω' * wsum (A.sample T ω') F := (A.unbiased hT F).symm
  have hsum_w : ∑ ω', A.prob T ω' * (A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ)
      = A.Φtot + wsum (A.sample T ω) ℓ + wsum P ℓ := by
    rw [hPℓ]
    simp only [mul_add, sum_add_distrib, ← sum_mul, hsp, one_mul]
  have hsum_a : ∑ ω', A.prob T ω' * (wsum (A.sample T ω) F - wsum (A.sample T ω') F)
      = wsum (A.sample T ω) F - wsum P F := by
    rw [hPF]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsp, one_mul]
  have hPl0 : 0 ≤ wsum P ℓ := by
    rw [hPℓ]; exact sum_nonneg fun ω' _ => mul_nonneg (A.prob_nonneg T ω') (hS' ω')
  have hpos : 0 < ∑ ω', A.prob T ω' *
      (A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ) := by
    rw [hsum_w]; linarith
  have hcs := T55.weighted_cs univ (A.prob T)
    (fun ω' => wsum (A.sample T ω) F - wsum (A.sample T ω') F)
    (fun ω' => A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ)
    (fun ω' _ => A.prob_nonneg T ω') hw hpos
  try simp only at hcs
  rw [hsum_a, hsum_w] at hcs
  have hterm : ∀ ω', 1 / T * (A.prob T ω' * (∑ s, A.errVec T 1 ω ω' (powCost 1 C) β s) ^ 2) =
      A.prob T ω' * ((wsum (A.sample T ω) F - wsum (A.sample T ω') F) ^ 2 /
        (A.Φtot + wsum (A.sample T ω) ℓ + wsum (A.sample T ω') ℓ)) / A.Φtot := by
    intro ω'
    have hw' := hw ω' (mem_univ _)
    rw [A.errVec_sum, div_pow, Real.sq_sqrt (by positivity)]
    simp only [← hF, ← hℓ]
    field_simp
  rw [mul_sum, sum_congr rfl fun ω' _ => hterm ω', ← sum_div]
  rw [div_mul_eq_mul_div, le_div_iff₀ hΦ]
  nlinarith

end RefClustering

namespace T55

lemma log4_gt : 1 < Real.log 4 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

lemma log3_gt : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

lemma log16_lt : Real.log 16 < 3 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h3 : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h2 : (2.7 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  rw [← h3]
  norm_num at h2 ⊢
  linarith

lemma plog_ge_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ plog T := by
  have : Real.log 3 ≤ plog T := Real.log_le_log (by norm_num) (by linarith)
  linarith [log3_gt]

lemma L_bound (L : ℕ) {T : ℝ} (hT : 1 ≤ T) (hL : (4 : ℝ) ^ L ≤ 16 * T) :
    (L : ℝ) + 1 ≤ 5 * plog T := by
  have h1 : (L : ℝ) * Real.log 4 ≤ Real.log 16 + Real.log T := by
    rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) hL
  have h2 : Real.log T ≤ plog T := Real.log_le_log (by linarith) (by linarith)
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h3 : (L : ℝ) ≤ L * Real.log 4 := by nlinarith [log4_gt]
  linarith [log16_lt, plog_ge_one hT]

lemma term_bound {α B : ℝ} {c : ℕ} (hα : 0 < α) (hα2 : α ≤ 2) (hB : 1 ≤ B)
    (hc : Real.log c ≤ B / α ^ 2) : α * Real.sqrt (Real.log (2 * c)) ≤ 3 * Real.sqrt B := by
  have hlog : Real.log (2 * c) ≤ 1 + B / α ^ 2 := by
    rcases Nat.eq_zero_or_pos c with h0 | hpos
    · rw [h0]; simp only [Nat.cast_zero, mul_zero, Real.log_zero]; positivity
    · have : (0 : ℝ) < c := by exact_mod_cast hpos
      rw [Real.log_mul (by norm_num) this.ne']
      linarith [Real.log_two_lt_d9]
  have hsB : 1 ≤ Real.sqrt B := Real.one_le_sqrt.2 hB
  have e : (1 + Real.sqrt B / α) ^ 2 = 1 + 2 * (Real.sqrt B / α) + B / α ^ 2 := by
    rw [add_sq, div_pow, Real.sq_sqrt (by linarith)]; ring
  have hsq : Real.sqrt (Real.log (2 * c)) ≤ 1 + Real.sqrt B / α := by
    calc Real.sqrt (Real.log (2 * c)) ≤ Real.sqrt ((1 + Real.sqrt B / α) ^ 2) := by
          apply Real.sqrt_le_sqrt
          rw [e]
          have : 0 ≤ Real.sqrt B / α := by positivity
          linarith
      _ = 1 + Real.sqrt B / α := Real.sqrt_sq (by positivity)
  calc α * Real.sqrt (Real.log (2 * c)) ≤ α * (1 + Real.sqrt B / α) :=
        mul_le_mul_of_nonneg_left hsq hα.le
    _ = α + Real.sqrt B := by field_simp
    _ ≤ 3 * Real.sqrt B := by linarith

lemma final_arith {K0 B T card Lr S : ℝ} (hK0 : 0 < K0) (hB : 1 ≤ B) (hpl : 1 ≤ T)
    (hcard : card * 4 ≤ 2 * T * 4) (hq : card * (4 : ℝ) ≤ 2 * T * 4)
    (h1 : 0 ≤ card) (hfirst : card ≤ 2 / 1) (hS0 : 0 ≤ S) (hS : S ≤ Lr * (3 * Real.sqrt B))
    (hLr : Lr ≤ 5 * T) (hLr0 : 0 ≤ Lr) :
    K0 * (card + S ^ 2) ≤ 275 * K0 * B * T ^ 2 := by
  have hsB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (by linarith)
  have hS2 : S ^ 2 ≤ (Lr * (3 * Real.sqrt B)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
  have e : (Lr * (3 * Real.sqrt B)) ^ 2 = 9 * Lr ^ 2 * B := by
    rw [mul_pow, mul_pow, hsB]; ring
  have hL2 : Lr ^ 2 ≤ 25 * T ^ 2 := by nlinarith
  have hT2 : 1 ≤ T ^ 2 := by nlinarith
  have h9 : 9 * Lr ^ 2 * B ≤ 225 * T ^ 2 * B := by nlinarith
  have h2 : card ≤ 2 * B * T ^ 2 := by nlinarith
  have : card + S ^ 2 ≤ 275 * B * T ^ 2 := by nlinarith
  calc K0 * (card + S ^ 2) ≤ K0 * (275 * B * T ^ 2) := mul_le_mul_of_nonneg_left this hK0.le
    _ = 275 * K0 * B * T ^ 2 := by ring

end T55

open T55 in

theorem rad_bound (hD : DudleyInequality) (αref : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X) (A : RefClustering k 1 P αref)
      (b Λ T : ℝ), 1 ≤ b → 1 ≤ Λ → 1 ≤ T → (k : ℝ) ≤ T →
      (∀ (ω ω' : A.Ω T) (α : ℝ), 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
        ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.errVecs T ω ω') α N ∧
          Real.log N.card ≤ b * Λ / α ^ 2) →
      ∀ ω ω' : A.Ω T, radSupSq (A.errVecs T ω ω') ≤ K * (b * Λ) * plog T ^ 2 := by
  obtain ⟨K0, hK0, hDud⟩ := dudley_fintype hD
  refine ⟨275 * K0, by positivity, ?_⟩
  intro X _ k _ P A b Λ T hb hΛ hT1 hTk hcov ω ω'
  have hB : 1 ≤ b * Λ := one_le_mul_of_one_le_of_one_le hb hΛ
  have hT0 : 0 < T := by linarith
  set L := Nat.log 4 ⌊16 * T⌋₊ with hLdef
  have hfl : ⌊16 * T⌋₊ ≠ 0 := (Nat.floor_pos.2 (by linarith)).ne'
  have h4L : (4 : ℝ) ^ L ≤ 16 * T := by
    have := Nat.pow_log_le_self 4 hfl
    calc (4 : ℝ) ^ L = ((4 ^ L : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (⌊16 * T⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ 16 * T := Nat.floor_le (by positivity)
  have h4L' : 16 * T < 4 * (4 : ℝ) ^ L := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 4) ⌊16 * T⌋₊
    have h2 : ((⌊16 * T⌋₊ : ℕ) : ℝ) + 1 ≤ ((4 ^ (L + 1) : ℕ) : ℝ) := by exact_mod_cast this
    have h3 := Nat.lt_floor_add_one (16 * T)
    push_cast at h2
    rw [pow_succ] at h2
    linarith
  have hsq4 : ∀ j : ℕ, ((2 : ℝ) / 2 ^ j) ^ 2 = 4 / 4 ^ j := fun j => by
    rw [div_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  have hnets : ∀ j, ∃ N : Finset (A.Pairs T → ℝ), j ≤ L →
      IsNet (A.errVecs T ω ω') (2 / 2 ^ j) N ∧ Real.log N.card ≤ b * Λ / (2 / 2 ^ j) ^ 2 := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · refine ⟨{0}, fun _ => ⟨?_, ?_⟩⟩
      · rintro v ⟨C, β, rfl⟩
        refine ⟨0, mem_singleton_self _, ?_⟩
        have := A.errVec_sq_le hT0 ω ω' C β
        simp only [Pi.zero_apply, sub_zero]
        norm_num
        linarith
      · simp only [card_singleton, Nat.cast_one, Real.log_one]; positivity
    · by_cases hjL : j ≤ L
      · have hα1 : (2 : ℝ) / 2 ^ j ≤ 1 := by
          rw [div_le_one (by positivity)]
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
        have hα2 : (4 * T)⁻¹ ≤ ((2 : ℝ) / 2 ^ j) ^ 2 := by
          rw [hsq4]
          calc (4 * T)⁻¹ = 4 / (16 * T) := by field_simp; ring
            _ ≤ 4 / 4 ^ L := div_le_div_of_nonneg_left (by norm_num) (by positivity) h4L
            _ ≤ 4 / 4 ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity)
                (pow_le_pow_right₀ (by norm_num) hjL)
        obtain ⟨N, hN1, hN2⟩ := hcov ω ω' (2 / 2 ^ j) (by positivity) hα2 hα1
        exact ⟨N, fun _ => ⟨hN1, hN2⟩⟩
      · exact ⟨∅, fun h => absurd h hjL⟩
  choose nets hnets using hnets
  have hV : ∀ v ∈ A.errVecs T ω ω', ∑ s, v s ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rintro v ⟨C, β, rfl⟩
    have := A.errVec_sq_le hT0 ω ω' C β
    norm_num
    linarith
  have hDd := hDud (A.Pairs T) (A.errVecs T ω ω') 2 (by norm_num) hV L nets
    (fun j hj => (hnets j hj).1)
  have hterm : ∀ j ∈ range (L + 1),
      (2 : ℝ) / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card)) ≤ 3 * Real.sqrt (b * Λ) := by
    intro j hj
    have hjL : j ≤ L := Nat.lt_succ_iff.1 (mem_range.1 hj)
    exact term_bound (by positivity) (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))
      hB (hnets j hjL).2
  have hsum : ∑ j ∈ range (L + 1), (2 : ℝ) / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card))
      ≤ ((L : ℝ) + 1) * (3 * Real.sqrt (b * Λ)) := by
    have := sum_le_sum hterm
    rw [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    exact this
  have hS0 : 0 ≤ ∑ j ∈ range (L + 1),
      (2 : ℝ) / 2 ^ j * Real.sqrt (Real.log (2 * (nets j).card)) :=
    sum_nonneg fun j _ => mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hcard := A.card_pairs_le T hT0.le
  have hfirst : (Fintype.card (A.Pairs T) : ℝ) * (2 / 2 ^ L) ^ 2 ≤ 2 / 1 := by
    rw [hsq4]
    have h4 : (0 : ℝ) < 4 ^ L := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ h4 (by norm_num)]
    nlinarith
  have hLb := L_bound L hT1 h4L
  have hpl := plog_ge_one hT1
  refine hDd.trans ?_
  exact final_arith hK0 hB hpl (by nlinarith) (by nlinarith) (by positivity) hfirst hS0 hsum hLb
    (by positivity)

namespace T55

lemma markov_arith {K B pl ε αr T : ℝ} (hK : 0 < K) (hB : 0 ≤ B) (hpl : 0 ≤ pl) (hT0 : 0 < T)
    (hε : 0 < ε) (hαr : 1 ≤ αr) (hTm : 128 * K * αr ^ 2 * B * ε⁻¹ ^ 2 * pl ≤ T) :
    1 / T * (K * B * pl) ≤ 1 / 2 * (ε / (8 * αr)) ^ 2 := by
  have h1 : 128 * K * αr ^ 2 * B * pl ≤ T * ε ^ 2 := by
    have := mul_le_mul_of_nonneg_right hTm (sq_nonneg ε)
    have e : 128 * K * αr ^ 2 * B * ε⁻¹ ^ 2 * pl * ε ^ 2 = 128 * K * αr ^ 2 * B * pl := by
      field_simp
    linarith
  have hαr0 : 0 < αr := by linarith
  have e2 : 1 / 2 * (ε / (8 * αr)) ^ 2 = ε ^ 2 / (128 * αr ^ 2) := by field_simp; ring
  rw [e2, one_div_mul_eq_div, div_le_div_iff₀ hT0 (by positivity)]
  linarith

lemma budget_arith {c k y pl T : ℝ} (hc : 0 ≤ c) (hk : 1 ≤ k) (hy : 0 ≤ y)
    (hT : T ≥ (4 + c) * (k + y) * pl ^ 2) (hpl : 1 / 4 ≤ pl ^ 2) :
    k ≤ T ∧ c * y * pl ^ 2 ≤ T := by
  have h0 : 0 ≤ (4 + c) * (k + y) := by positivity
  have h1 : (4 + c) * (k + y) * (1 / 4) ≤ (4 + c) * (k + y) * pl ^ 2 :=
    mul_le_mul_of_nonneg_left hpl h0
  have h2 : 4 * k ≤ (4 + c) * (k + y) := by nlinarith
  have h3 : c * y * pl ^ 2 ≤ (4 + c) * (k + y) * pl ^ 2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  constructor <;> linarith

lemma dual_arith {d Z θ Φ O lP lQ αr e : ℝ} (hd : d ^ 2 ≤ Z * (Φ * (Φ + lP + lQ)))
    (hZ : Z < θ) (hθ : θ = (e / (8 * αr)) ^ 2) (hΦ : 0 < Φ) (hO : 0 < O) (hΦO : Φ ≤ αr * O)
    (hαr : 1 ≤ αr) (hlP : 0 ≤ lP) (hlQ : 0 ≤ lQ) (he : 0 < e) :
    |d| ≤ e / 8 * Real.sqrt (O * (O + lP + lQ)) := by
  have hαr0 : 0 < αr := by linarith
  have hpos : 0 ≤ Φ * (Φ + lP + lQ) := by positivity
  have h1 : Φ * (Φ + lP + lQ) ≤ αr ^ 2 * (O * (O + lP + lQ)) := by
    have ha : Φ + lP + lQ ≤ αr * (O + lP + lQ) := by nlinarith
    calc Φ * (Φ + lP + lQ) ≤ (αr * O) * (αr * (O + lP + lQ)) :=
          mul_le_mul hΦO ha (by positivity) (by positivity)
      _ = αr ^ 2 * (O * (O + lP + lQ)) := by ring
  have h2 : d ^ 2 ≤ (e / 8) ^ 2 * (O * (O + lP + lQ)) := by
    have h3 : Z * (Φ * (Φ + lP + lQ)) ≤ θ * (Φ * (Φ + lP + lQ)) :=
      mul_le_mul_of_nonneg_right hZ.le hpos
    have h4 : θ * (Φ * (Φ + lP + lQ)) ≤ θ * (αr ^ 2 * (O * (O + lP + lQ))) :=
      mul_le_mul_of_nonneg_left h1 (by rw [hθ]; positivity)
    have e5 : θ * (αr ^ 2 * (O * (O + lP + lQ))) = (e / 8) ^ 2 * (O * (O + lP + lQ)) := by
      rw [hθ]; field_simp
    linarith
  calc |d| ≤ Real.sqrt ((e / 8) ^ 2 * (O * (O + lP + lQ))) := Real.abs_le_sqrt h2
    _ = e / 8 * Real.sqrt (O * (O + lP + lQ)) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

end T55

open Classical T55 in

theorem theorem_5_5 (hDudley : DudleyInequality)
    (αref : ℝ) (hαref : 1 ≤ αref) :
    ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type) [PseudoMetricSpace X] (k : ℕ) [NeZero k] (P : WSet X) (A : RefClustering k 1 P αref) (b Λ ε T : ℝ),
      IsNonneg P → 1 ≤ b → 1 ≤ Λ → 0 < ε → ε < 1 / 2 →
      T ≥ C * (k + b * Λ * ε⁻¹ ^ 2) * plog T ^ 2 →
      (∀ (ω ω' : A.Ω T) (α : ℝ), 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
        ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.errVecs T ω ω') α N ∧
          Real.log N.card ≤ b * Λ / α ^ 2) →
      1 / 2 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => IsCapCoreset k 1 ε P (A.sample T ω)),
        A.prob T ω := by
  obtain ⟨K, hK, hrad⟩ := rad_bound hDudley αref
  refine ⟨4 + 128 * K * αref ^ 2, by positivity, ?_⟩
  intro X _ k _ P A b Λ ε T hP hb hΛ hε hε2 hT hcov
  have hB : 1 ≤ b * Λ := one_le_mul_of_one_le_of_one_le hb hΛ
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne k)
  have hT0' : 0 ≤ T := le_trans (by positivity) hT
  have hpl : 1 / 4 ≤ plog T ^ 2 := by
    have h1 : Real.log 2 ≤ plog T := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    nlinarith
  obtain ⟨hTk, hTm⟩ := budget_arith (c := 128 * K * αref ^ 2) (y := b * Λ * ε⁻¹ ^ 2)
    (by positivity) hk (by positivity) hT hpl
  have hT1 : 1 ≤ T := le_trans hk hTk
  have hT0 : 0 < T := by linarith

  by_cases hκ : A.κ = 0
  · haveI : IsEmpty (Fin A.κ) := ⟨fun j => by have := j.isLt; omega⟩
    have hsP : ∀ ω, A.sample T ω = P := by
      intro ω
      conv_rhs => rw [← A.sum_eq]
      simp [RefClustering.sample]
    have hcore : ∀ ω, IsCapCoreset k 1 ε P (A.sample T ω) := fun ω => by
      rw [hsP ω]
      refine ⟨hP, rfl, fun C h hh => ?_⟩
      simp only [sub_self, abs_zero]
      exact mul_nonneg hε.le ((uncCost_nonneg hP C).trans (uncCost_le_capCost hP hh _))
    rw [filter_true_of_mem (fun ω _ => hcore ω), A.sum_prob]
    norm_num
  have hκpos : 0 < A.κ := Nat.pos_of_ne_zero hκ
  have hΦ := A.Φtot_pos_of ⟨0, hκpos⟩
  haveI : Nonempty X := ⟨A.center ⟨0, hκpos⟩⟩
  have hΦle : A.Φtot ≤ αref * optUnc k P := A.approx
  have hOPT : 0 < optUnc k P := by
    by_contra h
    push_neg at h
    nlinarith

  set Z2 : A.Ω T → ℝ := fun ω =>
    1 / T * ∑ ω', A.prob T ω' * A.Ysym T (fun _ => true) ω ω' with hZ2
  have hZ2nn : ∀ ω, 0 ≤ Z2 ω := fun ω => mul_nonneg (by positivity)
    (sum_nonneg fun ω' _ => mul_nonneg (A.prob_nonneg T ω') (A.Ysym_nonneg T _ ω ω'))
  have hratio : ∀ ω (C : Fin k → X) (β : Fin k → ℝ),
      (wsum (A.sample T ω) (dualF (powCost 1 C) β) - wsum P (dualF (powCost 1 C) β)) ^ 2 ≤
        Z2 ω * (A.Φtot * (A.Φtot + wsum P (assignL (powCost 1 C) β) +
          wsum (A.sample T ω) (assignL (powCost 1 C) β))) := by
    intro ω C β
    have hlP : 0 ≤ wsum P (assignL (powCost 1 C) β) :=
      wsum_nonneg hP fun x _ => assignL_nonneg (RefClustering.powCost_one_nonneg C) β x
    have hlQ := A.wsum_sample_assignL_nonneg hT0 ω C β
    refine (A.ratio_le hT0 hΦ ω C β).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left ?_ (A.prob_nonneg T ω')
    have := A.le_Ysym hT0 (fun _ => true) ω ω' C β
    simpa only [RefClustering.sgn_true, one_mul] using this

  have hW1 : ∑ x : A.Ω T × A.Ω T, A.prob T x.1 * A.prob T x.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, A.sum_prob, mul_one]
  have hEZ : ∑ ω, A.prob T ω * Z2 ω ≤ 1 / T * (K * (b * Λ) * plog T ^ 2) := by
    calc ∑ ω, A.prob T ω * Z2 ω
        = 1 / T * ∑ x : A.Ω T × A.Ω T,
            A.prob T x.1 * A.prob T x.2 * A.Ysym T (fun _ => true) x.1 x.2 := by
          rw [Fintype.sum_prod_type, mul_sum]
          refine sum_congr rfl fun ω _ => ?_
          simp only [hZ2, mul_sum]
          refine sum_congr rfl fun ω' _ => ?_
          try dsimp only
          ring
      _ = 1 / T * ∑ x : A.Ω T × A.Ω T,
            A.prob T x.1 * A.prob T x.2 * radSupSq (A.errVecs T x.1 x.2) := by
          rw [A.sum_Y_eq_rad]
      _ ≤ 1 / T * ∑ x : A.Ω T × A.Ω T,
            A.prob T x.1 * A.prob T x.2 * (K * (b * Λ) * plog T ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
            (hrad X k P A b Λ T hb hΛ hT1 hTk hcov x.1 x.2)
            (mul_nonneg (A.prob_nonneg T x.1) (A.prob_nonneg T x.2))
      _ = 1 / T * (K * (b * Λ) * plog T ^ 2) := by rw [← sum_mul, hW1, one_mul]

  set θ : ℝ := (ε / (8 * αref)) ^ 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hmk := markov_finite (A.prob T) (A.prob_nonneg T) Z2 hZ2nn hθ0
  have hbad : ∑ ω ∈ univ.filter (fun ω => θ ≤ Z2 ω), A.prob T ω ≤ 1 / 2 := by
    refine hmk.trans ?_
    rw [div_le_iff₀ hθ0]
    refine hEZ.trans ?_
    have := markov_arith (K := K) (B := b * Λ) (pl := plog T ^ 2) hK (by positivity)
      (by positivity) hT0 hε hαref (by
        have e : 128 * K * αref ^ 2 * (b * Λ) * ε⁻¹ ^ 2 * plog T ^ 2 =
            128 * K * αref ^ 2 * (b * Λ * ε⁻¹ ^ 2) * plog T ^ 2 := by ring
        rw [e]; exact hTm)
    linarith

  have hgood : ∀ ω, Z2 ω < θ → IsCapCoreset k 1 ε P (A.sample T ω) := by
    intro ω hω
    have hcs := coreset_of_dual_error (k := k) hP (A.sample_nonneg hT0 ω)
      (A.sample_mass hT0 ω) hOPT (ε := ε / 8) (by positivity) (by linarith) (fun C β => by
        have hlP : 0 ≤ wsum P (assignL (powCost 1 C) β) :=
          wsum_nonneg hP fun x _ => assignL_nonneg (RefClustering.powCost_one_nonneg C) β x
        have hlQ := A.wsum_sample_assignL_nonneg hT0 ω C β
        exact dual_arith (hratio ω C β) hω hθ hΦ hOPT hΦle hαref hlP hlQ hε)
    rwa [show 8 * (ε / 8) = ε by ring] at hcs
  have hsub : univ.filter (fun ω => ¬ θ ≤ Z2 ω) ⊆
      univ.filter (fun ω => IsCapCoreset k 1 ε P (A.sample T ω)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, not_le] at hω ⊢
    exact hgood ω hω
  have hsplit := sum_filter_add_sum_filter_not univ (fun ω => θ ≤ Z2 ω) (A.prob T)
  rw [A.sum_prob] at hsplit
  calc (1 : ℝ) / 2 ≤ ∑ ω ∈ univ.filter (fun ω => ¬ θ ≤ Z2 ω), A.prob T ω := by linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => A.prob_nonneg T ω)

end CapCoreset
end

section
namespace CapCoreset

open Finset

section reduction

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

end reduction

namespace RefC

variable {X : Type*} [MetricSpace X]

lemma optUncZ_nonneg (k z : ℕ) [NeZero k] (P : WSet X) (hP : IsNonneg P) :
    0 ≤ optUncZ k z P := by
  unfold optUncZ
  refine Real.iInf_nonneg fun C => ?_
  unfold uncCost wsum
  refine sum_nonneg fun x _ => mul_nonneg (hP x) ?_
  unfold dualF
  refine (le_inf'_iff _ _).2 fun i _ => ?_
  simp only [powCost, Pi.zero_apply, add_zero]
  positivity

omit [MetricSpace X] in
lemma wsum_mono_of_nonneg {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma snap_le {k z : ℕ} [NeZero k] (P : WSet X) (hP : IsNonneg P) (hne : P.support.Nonempty)
    (C : Fin k → X) :
    ∃ C' : Fin k → X, (∀ i, C' i ∈ P.support) ∧
      uncCost P (powCost z C') ≤ 2 ^ z * uncCost P (powCost z C) := by
  choose C' hC' using fun i => Finset.exists_min_image P.support (fun y => dist y (C i)) hne
  refine ⟨C', fun i => (hC' i).1, ?_⟩
  unfold uncCost
  rw [show (2 : ℝ) ^ z * wsum P (dualF (powCost z C) 0) =
    wsum P (fun x => 2 ^ z * dualF (powCost z C) 0 x) by
      unfold wsum; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring]
  refine wsum_mono_of_nonneg hP fun x hx => ?_
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
    (fun i => powCost z C x i + (0 : Fin k → ℝ) i)
  have e1 : dualF (powCost z C) 0 x = dist x (C i0) ^ z := by
    unfold dualF; rw [hi0]; simp [powCost]
  rw [e1]
  have h1 : dist x (C' i0) ≤ 2 * dist x (C i0) := by
    have h2 := (hC' i0).2 x hx
    have t := dist_triangle x (C i0) (C' i0)
    rw [dist_comm (C i0) (C' i0)] at t
    linarith
  calc dualF (powCost z C') 0 x ≤ powCost z C' x i0 + (0 : Fin k → ℝ) i0 :=
        Finset.inf'_le _ (mem_univ _)
    _ = dist x (C' i0) ^ z := by simp [powCost]
    _ ≤ (2 * dist x (C i0)) ^ z := pow_le_pow_left₀ dist_nonneg h1 z
    _ = 2 ^ z * dist x (C i0) ^ z := mul_pow _ _ _

lemma sum_equivFin {k : ℕ} (G : Finset (Fin k)) (f : Fin k → ℝ) :
    ∑ j : Fin G.card, f (G.equivFin.symm j : Fin k) = ∑ i ∈ G, f i := by
  rw [← Finset.sum_coe_sort G f]
  exact Equiv.sum_comp G.equivFin.symm (fun i : G => f i)

lemma sum_equivFin_ws {k : ℕ} (G : Finset (Fin k)) (f : Fin k → WSet X) :
    ∑ j : Fin G.card, f (G.equivFin.symm j : Fin k) = ∑ i ∈ G, f i := by
  rw [← Finset.sum_coe_sort G f]
  exact Equiv.sum_comp G.equivFin.symm (fun i : G => f i)

theorem exists_ref (k z : ℕ) [NeZero k] (P : WSet X) (hP : IsNonneg P) :
    ∃ A : RefClustering k z P (2 ^ z), size A.retained ≤ k := by
  classical
  rcases P.support.eq_empty_or_nonempty with he | hne
  · have hP0 : P = 0 := Finsupp.support_eq_empty.1 he
    refine ⟨{
      κ := 0, hκ := Nat.zero_le _, center := Fin.elim0, part := Fin.elim0,
      retained := 0, nonneg := fun j => j.elim0, retained_nonneg := fun _ => le_rfl,
      sum_eq := by simp [hP0], nearest := fun j => j.elim0, refc := id,
      refc_spec := fun j => j.elim0, mass_pos := fun j => j.elim0,
      cost_pos := fun j => j.elim0,
      approx := by simpa using mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ z) (optUncZ_nonneg k z P hP) }, ?_⟩
    simp [size]
  obtain ⟨x0, hx0⟩ := hne
  let F : (Fin k → P.support) → ℝ := fun C => uncCost P (powCost z (fun i => (C i : X)))
  obtain ⟨Cs, -, hCs⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k → P.support)) F
    ⟨fun _ => ⟨x0, hx0⟩, mem_univ _⟩
  set C0 : Fin k → X := fun i => (Cs i : X) with hC0def
  have hC0 : uncCost P (powCost z C0) ≤ 2 ^ z * optUncZ k z P := by
    have h2 : (0 : ℝ) < 2 ^ z := by positivity
    have : uncCost P (powCost z C0) / 2 ^ z ≤ optUncZ k z P := by
      haveI : Nonempty (Fin k → X) := ⟨fun _ => x0⟩
      refine le_ciInf fun C => ?_
      obtain ⟨C', hC'm, hC'⟩ := snap_le (z := z) P hP ⟨x0, hx0⟩ C
      have := hCs (fun i => ⟨C' i, hC'm i⟩) (mem_univ _)
      rw [div_le_iff₀ h2]
      have e : F (fun i => ⟨C' i, hC'm i⟩) = uncCost P (powCost z C') := rfl
      linarith
    rwa [div_le_iff₀ h2, mul_comm] at this
  choose sel _ hsel using fun x => Finset.exists_min_image (Finset.univ : Finset (Fin k))
    (fun i => dist x (C0 i)) Finset.univ_nonempty
  set pc : Fin k → WSet X := fun i => P.filter (fun x => sel x = i) with hpc
  have pc_apply : ∀ i x, pc i x = if sel x = i then P x else 0 := fun i x =>
    Finsupp.filter_apply _ _ _
  have pc_nonneg : ∀ i, IsNonneg (pc i) := fun i x => by
    rw [pc_apply]; split_ifs
    · exact hP x
    · exact le_rfl
  have pc_supp : ∀ i x, x ∈ (pc i).support → sel x = i ∧ x ∈ P.support := fun i x hx => by
    rw [Finsupp.mem_support_iff, pc_apply] at hx
    split_ifs at hx with h
    · exact ⟨h, Finsupp.mem_support_iff.2 hx⟩
    · exact absurd rfl hx
  have pc_sum : ∑ i, pc i = P := by
    ext x
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, pc_apply]
    simp
  set cost : Fin k → ℝ := fun i => wsum (pc i) (fun x => dist x (C0 i) ^ z) with hcost
  have cost_nonneg : ∀ i, 0 ≤ cost i := fun i =>
    sum_nonneg fun x _ => mul_nonneg (pc_nonneg i x) (by positivity)
  set G : Finset (Fin k) := univ.filter (fun i => 0 < cost i) with hG
  set e : Fin G.card → Fin k := fun j => (G.equivFin.symm j : Fin k) with he
  have heG : ∀ j, 0 < cost (e j) := fun j => (Finset.mem_filter.1 (G.equivFin.symm j).2).2
  set R : WSet X := ∑ i ∈ univ.filter (fun i => ¬ 0 < cost i), pc i with hR
  refine ⟨{
    κ := G.card, hκ := ?_, center := fun j => C0 (e j), part := fun j => pc (e j),
    retained := R, nonneg := fun j => pc_nonneg (e j), retained_nonneg := ?_,
    sum_eq := ?_, nearest := ?_, refc := fun x => C0 (sel x), refc_spec := ?_,
    mass_pos := ?_, cost_pos := heG, approx := ?_ }, ?_⟩
  · exact (Finset.card_le_univ G).trans (by simp)
  · intro x
    rw [hR, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact sum_nonneg fun i _ => pc_nonneg i x
  · show R + ∑ j : Fin G.card, pc (G.equivFin.symm j : Fin k) = P
    rw [sum_equivFin_ws G pc, hR, Finset.sum_filter_not_add_sum_filter, pc_sum]
  · intro j x hx i
    have := (pc_supp _ _ hx).1
    show dist x (C0 (e j)) ≤ dist x (C0 (e i))
    rw [← this]; exact hsel x (e i) (mem_univ _)
  · intro j x hx
    show C0 (sel x) = C0 (e j)
    rw [(pc_supp _ _ hx).1]
  · intro j
    have hc := heG j
    show 0 < mass (pc (e j))
    rw [mass_eq_sum]
    have hne : (pc (e j)).support.Nonempty := by
      rcases (pc (e j)).support.eq_empty_or_nonempty with h | h
      · exfalso
        have : cost (e j) = 0 := by simp only [hcost, wsum, h, sum_empty]
        linarith
      · exact h
    exact Finset.sum_pos (fun x hx => lt_of_le_of_ne (pc_nonneg _ x)
      (Ne.symm (Finsupp.mem_support_iff.1 hx))) hne
  · show ∑ j : Fin G.card, cost (G.equivFin.symm j : Fin k) ≤ 2 ^ z * optUncZ k z P
    rw [sum_equivFin G cost]
    refine le_trans ?_ hC0
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => cost_nonneg i)) ?_
    have hcs : ∀ i, cost i = ∑ x ∈ P.support, pc i x * dist x (C0 i) ^ z := fun i =>
      wsum_eq_sum_of_subset _ _ (fun x hx => (pc_supp i x hx).2)
    simp only [hcs]
    rw [Finset.sum_comm]
    unfold uncCost wsum
    refine sum_le_sum fun x _ => ?_
    have h1 : ∑ i, pc i x * dist x (C0 i) ^ z = P x * dist x (C0 (sel x)) ^ z := by
      simp only [pc_apply, ite_mul, zero_mul]
      simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (hP x)
    unfold dualF
    refine (le_inf'_iff _ _).2 fun i _ => ?_
    simp only [powCost, Pi.zero_apply, add_zero]
    exact pow_le_pow_left₀ dist_nonneg (hsel x i (mem_univ _)) z
  · show R.support.card ≤ k
    refine le_trans (Finset.card_le_card (t := univ.image C0) ?_) (Finset.card_image_le.trans (by simp))
    intro x hx
    rw [Finsupp.mem_support_iff, hR, Finsupp.coe_finsetSum, Finset.sum_apply] at hx
    obtain ⟨i, hi, hix⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hc0 : cost i = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hi).2) (cost_nonneg i)
    have hxs : x ∈ (pc i).support := Finsupp.mem_support_iff.2 hix
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_nonneg (pc_nonneg i y) (by positivity))).1 hc0 x hxs
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hix
    · have h0 : dist x (C0 i) = 0 := by
        first | exact pow_eq_zero h | exact pow_eq_zero_iff_of_ne_zero h | exact eq_zero_of_pow_eq_zero h
      have := dist_eq_zero.1 h0
      exact Finset.mem_image.2 ⟨i, mem_univ _, this.symm⟩

end RefC

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma P_apply (x : X) : P x = A.retained x + ∑ j, A.part j x := by
  conv_lhs => rw [← A.sum_eq]
  simp [Finsupp.coe_finsetSum]

lemma retained_supp : A.retained.support ⊆ P.support := fun x hx => by
  rw [Finsupp.mem_support_iff] at hx ⊢
  have h1 := A.retained_nonneg x
  have h2 : 0 ≤ ∑ j, A.part j x := sum_nonneg fun j _ => A.nonneg j x
  rw [A.P_apply]; intro h; exact hx (by linarith)

lemma part_supp (j : Fin A.κ) : (A.part j).support ⊆ P.support := fun x hx => by
  rw [Finsupp.mem_support_iff] at hx ⊢
  have h1 := A.retained_nonneg x
  have h3 : A.part j x ≤ ∑ i, A.part i x :=
    single_le_sum (fun i _ => A.nonneg i x) (mem_univ j)
  have h4 := A.nonneg j x
  rw [A.P_apply]; intro h; exact hx (by linarith)

open Classical in
lemma sample_supp_sub {T : ℝ} (ω : A.Ω T) : (A.sample T ω).support ⊆ A.retained.support ∪
    univ.biUnion (fun j => (clusterSample (A.part j) (A.B j) (ω j)).support) := by
  classical
  intro x hx
  unfold sample at hx
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
  · exact mem_union_left _ h
  · exact mem_union_right _ (Finsupp.support_finsetSum h)

lemma sample_supp {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : (A.sample T ω).support ⊆ P.support := by
  classical
  intro x hx
  rcases Finset.mem_union.1 (A.sample_supp_sub ω hx) with h | h
  · exact A.retained_supp h
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
    exact A.part_supp j (((A.cluster_props hT j).1 (ω j)).2.2.2.1 hj)

lemma sample_size {T : ℝ} (hT : 0 < T) (ω : A.Ω T) :
    (size (A.sample T ω) : ℝ) ≤ size A.retained + 2 * (T + k) := by
  classical
  have h2 : size (A.sample T ω) ≤ size A.retained + ∑ j, 2 * A.m T j := by
    unfold size
    refine (card_le_card (A.sample_supp_sub ω)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le.trans
      (sum_le_sum fun j _ => ((A.cluster_props hT j).1 (ω j)).2.2.2.2)
  have hk : (A.κ : ℝ) ≤ k := by exact_mod_cast A.hκ
  have h3 : (∑ j, (A.m T j : ℝ)) ≤ T + k := by
    rcases Nat.eq_zero_or_pos A.κ with h0 | h0
    · have : IsEmpty (Fin A.κ) := by rw [h0]; infer_instance
      rw [Finset.univ_eq_empty, sum_empty]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    · have hb := budget_sum_le A.Φ (fun j => (A.Φ_pos j).le) (A.Φtot_pos_of ⟨0, h0⟩) hT.le
      calc (∑ j, (A.m T j : ℝ)) = ∑ j, (⌈T * A.Φ j / ∑ i, A.Φ i⌉₊ : ℝ) := rfl
        _ ≤ T + A.κ := hb
        _ ≤ T + k := by linarith
  have h4 : (size (A.sample T ω) : ℝ) ≤ size A.retained + ∑ j, 2 * (A.m T j : ℝ) := by
    exact_mod_cast h2
  rw [← mul_sum] at h4
  linarith

end RefClustering

namespace Hd

lemma solve_T {A : ℝ} (hA : 1 ≤ A) : plog (A * (64 * plog A) ^ 3) ≤ 64 * plog A := by
  have hL1 := T55.plog_ge_one hA
  have hLd : plog A = Real.log (2 + A) := rfl
  have hL2 : plog A ≤ 2 + A := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + A by linarith)
    rw [hLd]; linarith
  have h3 : plog A ^ 3 ≤ (2 + A) ^ 3 := pow_le_pow_left₀ (by linarith) hL2 3
  have h4 : (1:ℝ) ≤ (2 + A) ^ 4 := one_le_pow₀ (by linarith)
  have key : 2 + A * (64 * plog A) ^ 3 ≤ 2 ^ 19 * (2 + A) ^ 4 := by
    have e : A * (64 * plog A) ^ 3 = 262144 * (A * plog A ^ 3) := by ring
    have h5 : A * plog A ^ 3 ≤ (2 + A) * (2 + A) ^ 3 :=
      mul_le_mul (by linarith) h3 (by positivity) (by linarith)
    have e2 : (2 + A) * (2 + A) ^ 3 = (2 + A) ^ 4 := by ring
    rw [e]; norm_num; nlinarith
  have hpos : 0 < 2 + A * (64 * plog A) ^ 3 := by positivity
  calc plog (A * (64 * plog A) ^ 3) = Real.log (2 + A * (64 * plog A) ^ 3) := rfl
    _ ≤ Real.log (2 ^ 19 * (2 + A) ^ 4) := Real.log_le_log hpos key
    _ = 19 * Real.log 2 + 4 * plog A := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, hLd]
        push_cast; ring
    _ ≤ 64 * plog A := by have := Real.log_two_lt_d9; nlinarith

lemma lam_bounds {T k : ℝ} (hk : 1 ≤ k) (hkT : k ≤ T) :
    1 ≤ Real.log (4 * (T + k) ^ 3) ∧ Real.log (4 * (T + k) ^ 3) ≤ 7 * plog T := by
  have hT : 1 ≤ T := le_trans hk hkT
  have hTk : 0 < T + k := by linarith
  constructor
  · refine le_trans T55.log3_gt.le (Real.log_le_log (by norm_num) ?_)
    have : (2:ℝ) ^ 3 ≤ (T + k) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    norm_num at this
    linarith
  · have h1 : 4 * (T + k) ^ 3 ≤ 32 * (2 + T) ^ 3 := by
      have : (T + k) ^ 3 ≤ (2 * (2 + T)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have e : (2 * (2 + T)) ^ 3 = 8 * (2 + T) ^ 3 := by ring
      linarith
    have hpl := T55.plog_ge_one hT
    calc Real.log (4 * (T + k) ^ 3) ≤ Real.log (32 * (2 + T) ^ 3) :=
          Real.log_le_log (by positivity) h1
      _ = 5 * Real.log 2 + 3 * plog T := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            show (32:ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
          simp only [plog]; push_cast; ring
      _ ≤ 7 * plog T := by have := Real.log_two_lt_d9; nlinarith

lemma plog_y {c x y : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx : x ≤ y ^ 2) (hy : 2 ≤ y) :
    plog (c * x) ≤ (Real.log (c + 1) + 2) * plog y := by
  have hpl := T55.plog_ge_one (by linarith : (1:ℝ) ≤ y)
  have h0 := mul_le_mul_of_nonneg_left hx hc
  have h1 : 2 + c * x ≤ (c + 1) * (2 + y) ^ 2 := by nlinarith
  have hlc : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  calc plog (c * x) = Real.log (2 + c * x) := rfl
    _ ≤ Real.log ((c + 1) * (2 + y) ^ 2) := Real.log_le_log (by positivity) h1
    _ = Real.log (c + 1) + 2 * plog y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        simp only [plog]; push_cast; ring
    _ ≤ _ := by nlinarith

end Hd

open Classical in
set_option maxHeartbeats 1000000 in

theorem kmedian_dim (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      (HasDoublingDim X q ∨ HasDistPseudoDim X q) → ∀ P : WSet X, IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C := by
  obtain ⟨C72, hC72, h72⟩ := lemma_7_2
  obtain ⟨C55, hC55, h55⟩ := theorem_5_5 hDudley (2 ^ 1) (by norm_num)
  set c0 : ℝ := 7 * (C55 + 1) * (C72 + 2) with hc0def
  have hc0 : 14 ≤ c0 := by
    have : 1 ≤ C55 + 1 := by linarith
    have : 2 ≤ C72 + 2 := by linarith
    nlinarith
  set c2 : ℝ := Real.log (c0 + 1) + 2 with hc2def
  have hc2 : 2 ≤ c2 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ c0 + 1 by linarith); linarith
  set Cf : ℝ := 5 * c0 * 64 ^ 3 * c2 ^ 3 + 3 with hCf
  have hCf0 : 0 < Cf := by positivity
  refine ⟨Cf, hCf0, ?_⟩
  intro X _ q k hk hdim P hP ε hε hε2
  haveI : NeZero k := ⟨by omega⟩
  obtain ⟨A, hAret⟩ := RefC.exists_ref k 1 P hP
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hq1 : (1:ℝ) ≤ (q:ℝ) + 1 := by have : (0:ℝ) ≤ q := Nat.cast_nonneg q; linarith
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  have hkq : 1 ≤ (k:ℝ) * (q + 1) := one_le_mul_of_one_le_of_one_le hk1 hq1
  set x : ℝ := k * (q + 1) * ε⁻¹ ^ 2 with hx
  set y : ℝ := k * (q + 1) / ε with hy
  have hyx : y = k * (q + 1) * ε⁻¹ := by rw [hy, div_eq_mul_inv]
  have he2 : 4 ≤ ε⁻¹ ^ 2 := by rw [sq]; nlinarith only [hei]
  have hy2 : 2 ≤ y := by rw [hyx]; nlinarith only [hkq, hei]
  have hxy : x ≤ y ^ 2 := by
    rw [hyx, hx]
    have : (k:ℝ) * (q + 1) ≤ (k * (q + 1)) ^ 2 := by nlinarith only [hkq]
    have h0 : 0 ≤ ε⁻¹ ^ 2 := by positivity
    calc (k:ℝ) * (q + 1) * ε⁻¹ ^ 2 ≤ (k * (q + 1)) ^ 2 * ε⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  have hxk : (k:ℝ) ≤ x := by
    rw [hx]
    have : (k:ℝ) ≤ k * (q + 1) := by nlinarith only [hk1, hq1]
    nlinarith only [this, he2, hkq]
  have hx1 : 1 ≤ x := le_trans hk1 hxk
  set A0 : ℝ := c0 * x with hA0
  have hA0x : x ≤ A0 := by rw [hA0]; nlinarith only [hc0, hx1]
  have hA01 : 1 ≤ A0 := le_trans hx1 hA0x
  have hpA := T55.plog_ge_one hA01
  set T : ℝ := A0 * (64 * plog A0) ^ 3 with hTdef
  have hcube : 1 ≤ (64 * plog A0) ^ 3 := one_le_pow₀ (by linarith)
  have hTA : A0 ≤ T := by rw [hTdef]; nlinarith only [hcube, hA01]
  have hkT : (k:ℝ) ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hpT := T55.plog_ge_one hT1
  have hsolve := Hd.solve_T hA01
  have hT3 : A0 * plog T ^ 3 ≤ T := by
    rw [hTdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hsolve 3) (by linarith)
  set Λ : ℝ := Real.log (4 * (T + k) ^ 3) with hΛ
  obtain ⟨hΛ1, hΛ2⟩ := Hd.lam_bounds hk1 hkT
  set b : ℝ := (C72 + 1) * k * (q + 1) with hb
  have hb1 : 1 ≤ b := by
    rw [hb]; have : 1 ≤ C72 + 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hk1) hq1

  have hbud : T ≥ C55 * (k + b * Λ * ε⁻¹ ^ 2) * plog T ^ 2 := by
    have e1 : b * Λ * ε⁻¹ ^ 2 = (C72 + 1) * Λ * x := by rw [hb, hx]; ring
    have s1 : (k:ℝ) + b * Λ * ε⁻¹ ^ 2 ≤ (C72 + 2) * Λ * x := by
      rw [e1]; nlinarith only [hxk, hΛ1, hx1]
    have s2 : (C72 + 2) * Λ * x ≤ (C72 + 2) * (7 * plog T) * x := by
      have : 0 ≤ C72 + 2 := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ2 this) (by linarith)
    have hp2 : 0 ≤ plog T ^ 2 := by positivity
    have s3 : C55 * (k + b * Λ * ε⁻¹ ^ 2) * plog T ^ 2 ≤
        C55 * ((C72 + 2) * (7 * plog T) * x) * plog T ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s1.trans s2) hC55.le) hp2
    have s4 : C55 * ((C72 + 2) * (7 * plog T) * x) * plog T ^ 2 ≤ A0 * plog T ^ 3 := by
      have e : A0 * plog T ^ 3 = (C55 + 1) * ((C72 + 2) * (7 * plog T) * x) * plog T ^ 2 := by
        rw [hA0, hc0def]; ring
      rw [e]
      have : 0 ≤ (C72 + 2) * (7 * plog T) * x * plog T ^ 2 := by
        have : 0 ≤ C72 + 2 := by linarith
        positivity
      nlinarith only [this]
    linarith

  have hcov : ∀ (ω ω' : A.Ω T) (α : ℝ), 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
      ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.errVecs T ω ω') α N ∧
        Real.log N.card ≤ b * Λ / α ^ 2 := by
    intro ω ω' α hα0 hα hα1
    obtain ⟨N, hN, hNc⟩ := h72 X q k hdim P (2 ^ 1) A T ω ω' α hT1 hα0 hα1
    refine ⟨N, hN, hNc.trans ?_⟩
    have hTk : 0 < T + k := by linarith
    have hinv : α⁻¹ ≤ 2 * (T + k) := by
      by_contra hc
      push_neg at hc
      have h1 : (2 * (T + k)) * (2 * (T + k)) < α⁻¹ * α⁻¹ :=
        mul_lt_mul'' hc hc (by positivity) (by positivity)
      have h2 : (α ^ 2)⁻¹ ≤ ((4 * T)⁻¹)⁻¹ := inv_anti₀ (by positivity) hα
      rw [inv_inv] at h2
      have h3 : α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ := by rw [sq, mul_inv]
      nlinarith only [h1, h2, h3, hT1, hk1]
    have harg : 2 * (T + k) * k / α ≤ 4 * (T + k) ^ 3 := by
      rw [div_eq_mul_inv]
      have : (k:ℝ) ≤ T + k := by linarith
      calc 2 * (T + k) * k * α⁻¹ ≤ 2 * (T + k) * (T + k) * (2 * (T + k)) := by
            apply mul_le_mul _ hinv (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_left this (by positivity)
        _ = 4 * (T + k) ^ 3 := by ring
    have hlog : Real.log (2 * (T + k) * k / α) ≤ Λ :=
      Real.log_le_log (by positivity) harg
    have hα2 : α ^ 2 ≤ 1 := by nlinarith only [hα0, hα1]
    have hΛ0 : 0 ≤ Λ := by linarith
    have hbΛ : b * Λ ≤ b * Λ / α ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : 0 ≤ b * Λ := by positivity
      nlinarith only [this, hα2]
    have hkq0 : 0 ≤ (k:ℝ) * (q + 1) := by positivity
    calc C72 * k * (q + 1) * Real.log (2 * (T + k) * k / α)
        ≤ C72 * k * (q + 1) * Λ := by
          have : 0 ≤ C72 * k * (q + 1) := by positivity
          exact mul_le_mul_of_nonneg_left hlog this
      _ ≤ b * Λ := by
          rw [hb]
          have : C72 * k * (q + 1) * Λ ≤ (C72 + 1) * k * (q + 1) * Λ := by
            have : 0 ≤ (k:ℝ) * (q + 1) * Λ := by positivity
            nlinarith only [this]
          linarith
      _ ≤ b * Λ / α ^ 2 := hbΛ
  have hprob := h55 X k P A b Λ ε T hP hb1 hΛ1 hε hε2 hbud hcov
  obtain ⟨ω, hω⟩ : (Finset.univ.filter
      (fun ω => IsCapCoreset k 1 ε P (A.sample T ω))).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at hprob
    norm_num at hprob
  refine ⟨A.sample T ω, (Finset.mem_filter.1 hω).2, A.sample_supp hT0 ω, ?_⟩

  have hsz := A.sample_size hT0 ω
  have hret : (size A.retained : ℝ) ≤ k := by exact_mod_cast hAret
  have h5 : (size (A.sample T ω) : ℝ) ≤ 5 * T := by linarith
  have hpy := T55.plog_ge_one (by linarith : (1:ℝ) ≤ y)
  have hpl := Hd.plog_y (c := c0) (by linarith) (by linarith) hxy hy2
  rw [← hA0] at hpl
  have hpl' : plog A0 ≤ c2 * plog y := by rw [hc2def]; exact hpl
  have h6 : 5 * T ≤ 5 * c0 * 64 ^ 3 * c2 ^ 3 * x * plog y ^ 3 := by
    have : plog A0 ^ 3 ≤ (c2 * plog y) ^ 3 := pow_le_pow_left₀ (by linarith) hpl' 3
    have e : 5 * T = 5 * c0 * 64 ^ 3 * x * plog A0 ^ 3 := by rw [hTdef, hA0]; ring
    have e2 : 5 * c0 * 64 ^ 3 * c2 ^ 3 * x * plog y ^ 3 =
        5 * c0 * 64 ^ 3 * x * (c2 * plog y) ^ 3 := by ring
    rw [e, e2]
    have : 0 ≤ 5 * c0 * 64 ^ 3 * x := by positivity
    exact mul_le_mul_of_nonneg_left (by assumption) this
  have h7 : plog y ^ (3:ℕ) ≤ plog y ^ Cf := by
    rw [← Real.rpow_natCast]
    have : (0:ℝ) ≤ 5 * c0 * 64 ^ 3 * c2 ^ 3 := by positivity
    exact Real.rpow_le_rpow_of_exponent_le hpy (by push_cast; linarith)
  have h8 : 5 * c0 * 64 ^ 3 * c2 ^ 3 ≤ Cf := by rw [hCf]; linarith
  have hx0 : 0 ≤ x := by linarith
  have hpy3 : 0 ≤ plog y ^ (3:ℕ) := by positivity
  calc (size (A.sample T ω) : ℝ) ≤ 5 * c0 * 64 ^ 3 * c2 ^ 3 * x * plog y ^ 3 := h5.trans h6
    _ ≤ Cf * x * plog y ^ (3:ℕ) := by
        have := mul_le_mul_of_nonneg_right h8 hx0
        exact mul_le_mul_of_nonneg_right this hpy3
    _ ≤ Cf * x * plog y ^ Cf := mul_le_mul_of_nonneg_left h7 (by positivity)

namespace Hd

end Hd

section Embed

variable {Y : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

end Embed

namespace Hd

end Hd

theorem theorem_8_2 (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDistPseudoDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C := by
  obtain ⟨C, hC, h⟩ := kmedian_dim hDudley
  exact ⟨C, hC, fun X _ q k hk hd => h X q k hk (Or.inr hd)⟩

end CapCoreset
end

open CapCoreset
theorem solution (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [MetricSpace X] (q k : ℕ), 1 ≤ k →
      HasDistPseudoDim X q → ∀ P : WSet X, IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * (q + 1) * ε⁻¹ ^ 2) * plog (k * (q + 1) / ε) ^ C := by
  exact CapCoreset.theorem_8_2 hDudley
