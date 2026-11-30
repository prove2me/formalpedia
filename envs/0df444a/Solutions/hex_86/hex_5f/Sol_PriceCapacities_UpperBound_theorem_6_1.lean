-- Prove2me | solution 1 for PriceCapacities.UpperBound.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-27T22:04:00.920684+00:00
-- url     : https://prove2.me/submissions/04b9a60a-cc91-4712-8920-b02319dd5b46

import Definitions.hex_68.hex_75.Def_PriceCapacities_UpperBound_Foundations
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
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

lemma wsum_neg (W : WSet X) (f : X → ℝ) : wsum (-W) f = - wsum W f := by
  have := wsum_smul (-1) W f
  simpa using this

lemma wsum_sub (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ - W₂) f = wsum W₁ f - wsum W₂ f := by
  rw [sub_eq_add_neg, wsum_add, wsum_neg, ← sub_eq_add_neg]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

lemma mass_add (W₁ W₂ : WSet X) : mass (W₁ + W₂) = mass W₁ + mass W₂ := wsum_add _ _ _

lemma mass_sub (W₁ W₂ : WSet X) : mass (W₁ - W₂) = mass W₁ - mass W₂ := wsum_sub _ _ _

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

lemma mass_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) :
    mass (∑ a ∈ s, W a) = ∑ a ∈ s, mass (W a) := wsum_finset_sum _ _ _

end wsum

lemma wsum_fadd (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x + g x) = wsum W f + wsum W g := by
  simp [wsum, mul_add, Finset.sum_add_distrib]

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

noncomputable def dualF (D : X → ι → ℝ) (β : ι → ℝ) (x : X) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => D x i + β i

noncomputable def dualObj (W : WSet X) (D : X → ι → ℝ) (h β : ι → ℝ) : ℝ :=
  wsum W (dualF D β) - ∑ i, h i * β i

noncomputable def tight (D : X → ι → ℝ) (β : ι → ℝ) (x : X) : Finset ι := by
  classical exact Finset.univ.filter fun i => D x i + β i = dualF D β x

lemma tight_nonempty (D : X → ι → ℝ) (β : ι → ℝ) (x : X) : (tight D β x).Nonempty := by
  classical
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι))
    (fun i => D x i + β i)
  exact ⟨i, by simp [tight, dualF, hi]⟩

lemma mem_tight {D : X → ι → ℝ} {β : ι → ℝ} {x : X} {i : ι} :
    i ∈ tight D β x ↔ D x i + β i = dualF D β x := by
  classical simp [tight]

noncomputable def assignL (D : X → ι → ℝ) (β : ι → ℝ) (x : X) : ℝ :=
  (tight D β x).inf' (tight_nonempty D β x) fun i => D x i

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

noncomputable def uncCost (W : WSet X) (D : X → ι → ℝ) : ℝ := wsum W (dualF D 0)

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

structure IsBalancedPair (C : WSet X) (r : X → ℝ) (a : ℝ) (B : WSet X) : Prop where
  nonneg : IsNonneg B
  supp_sub : B.support ⊆ C.support
  card_le : B.support.card ≤ 2
  mass_eq : mass B = 1
  cost_eq : wsum B r = a

lemma wsum_single (x : X) (c : ℝ) (f : X → ℝ) : wsum (Finsupp.single x c) f = c * f x := by
  classical
  rw [wsum_eq_sum_of_subset _ f (s := {x}) Finsupp.support_single_subset]
  simp

lemma mass_single (x : X) (c : ℝ) : mass (Finsupp.single x c) = c := by
  simp [mass, wsum_single]

lemma peel {W B : WSet X} {r : X → ℝ} {a τ : ℝ} (hB : IsBalancedPair W r a B)
    (hW : wsum W r = a * mass W) (hnn : IsNonneg (W - τ • B)) {z : X}
    (hz : z ∈ W.support) (hz0 : (W - τ • B) z = 0) :
    (W - τ • B).support.card < W.support.card ∧
      mass (W - τ • B) = mass W - τ ∧ wsum (W - τ • B) r = a * mass (W - τ • B) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · apply Finset.card_lt_card
    refine ⟨fun w hw => ?_, fun hsub => ?_⟩
    · by_contra hwW
      have h1 : W w = 0 := Finsupp.notMem_support_iff.mp hwW
      have h2 : B w = 0 := Finsupp.notMem_support_iff.mp fun hb => hwW (hB.supp_sub hb)
      exact (Finsupp.mem_support_iff.mp hw) (by simp [h1, h2])
    · exact (Finsupp.mem_support_iff.mp (hsub hz)) hz0
  · rw [mass_sub, mass_smul, hB.mass_eq, mul_one]
  · rw [wsum_sub, wsum_smul, hB.cost_eq, hW, mass_sub, mass_smul, hB.mass_eq]
    ring

theorem balanced_decomposition (r : X → ℝ) (a : ℝ) :
    ∀ (n : ℕ) (W : WSet X), W.support.card = n → IsNonneg W → wsum W r = a * mass W →
      ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
        (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair W r a (B s)) ∧
          ∑ s, t s = mass W ∧ ∑ s, t s • B s = W := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hcard hW havg

  have recurse : ∀ (B : WSet X) (τ : ℝ) (z : X), 0 ≤ τ → IsBalancedPair W r a B →
      IsNonneg (W - τ • B) → z ∈ W.support → (W - τ • B) z = 0 →
      ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
        (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair W r a (B s)) ∧
          ∑ s, t s = mass W ∧ ∑ s, t s • B s = W := by
    intro B τ z hτ hB hnn hz hz0
    obtain ⟨hlt, hm, hc⟩ := peel hB havg hnn hz hz0
    obtain ⟨L, t, B', ht, hB', hsum, hW'⟩ :=
      ih _ (hcard ▸ hlt) (W - τ • B) rfl hnn hc
    refine ⟨L + 1, Fin.cons τ t, Fin.cons B B', ?_, ?_, ?_, ?_⟩
    · intro s; refine Fin.cases hτ (fun s => ?_) s; simpa using ht s
    · intro s
      refine Fin.cases hB (fun s => ?_) s
      simp only [Fin.cons_succ]
      obtain ⟨h1, h2, h3, h4, h5⟩ := hB' s
      refine ⟨h1, fun w hw => ?_, h3, h4, h5⟩
      have hw' := h2 hw
      by_contra hwW
      have e1 : W w = 0 := Finsupp.notMem_support_iff.mp hwW
      have e2 : B w = 0 := Finsupp.notMem_support_iff.mp fun hb => hwW (hB.supp_sub hb)
      exact (Finsupp.mem_support_iff.mp hw') (by simp [e1, e2])
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hsum, hm]; ring
    · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hW']; abel
  by_cases hempty : W.support = ∅
  · refine ⟨0, Fin.elim0, Fin.elim0, fun s => s.elim0, fun s => s.elim0, ?_, ?_⟩
    · simp [mass_eq_sum, hempty]
    · simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact (Finsupp.support_eq_empty.mp hempty).symm
  have hne : W.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  have hpos : ∀ x ∈ W.support, 0 < W x := fun x hx =>
    lt_of_le_of_ne (hW x) (Ne.symm (Finsupp.mem_support_iff.mp hx))
  by_cases hex : ∃ x ∈ W.support, r x = a
  ·
    obtain ⟨x, hx, hrx⟩ := hex
    refine recurse (Finsupp.single x 1) (W x) x (hW x) ⟨?_, ?_, ?_, ?_, ?_⟩ ?_ hx ?_
    · intro w; by_cases h : w = x <;> simp [Finsupp.single_apply, h, eq_comm]
    · intro w hw
      rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hw
      rwa [hw]
    · rw [Finsupp.support_single_ne_zero _ one_ne_zero]; simp
    · exact mass_single x 1
    · rw [wsum_single, one_mul, hrx]
    · intro w
      by_cases h : w = x
      · subst h; simp
      · simp [Finsupp.single_apply, Ne.symm h, hW w]
    · simp
  push Not at hex

  have hbelow : ∃ x ∈ W.support, r x < a := by
    by_contra hb
    push Not at hb
    have hlt : ∑ x ∈ W.support, W x * a < ∑ x ∈ W.support, W x * r x :=
      Finset.sum_lt_sum_of_nonempty hne fun x hx =>
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (hb x hx) (Ne.symm (hex x hx))) (hpos x hx)
    rw [← Finset.sum_mul, ← mass_eq_sum] at hlt
    unfold wsum at havg
    linarith [mul_comm a (mass W)]
  have habove : ∃ y ∈ W.support, a < r y := by
    by_contra hb
    push Not at hb
    have hlt : ∑ x ∈ W.support, W x * r x < ∑ x ∈ W.support, W x * a :=
      Finset.sum_lt_sum_of_nonempty hne fun x hx =>
        mul_lt_mul_of_pos_left (lt_of_le_of_ne (hb x hx) (hex x hx)) (hpos x hx)
    rw [← Finset.sum_mul, ← mass_eq_sum] at hlt
    unfold wsum at havg
    linarith [mul_comm a (mass W)]
  obtain ⟨x, hx, hrx⟩ := hbelow
  obtain ⟨y, hy, hry⟩ := habove
  have hxy : x ≠ y := by rintro rfl; linarith
  have hd : 0 < r y - r x := by linarith
  set wx := (r y - a) / (r y - r x) with hwx
  set wy := (a - r x) / (r y - r x) with hwy
  have hwx0 : 0 < wx := div_pos (by linarith) hd
  have hwy0 : 0 < wy := div_pos (by linarith) hd
  set B := Finsupp.single x wx + Finsupp.single y wy with hBdef
  have hBx : B x = wx := by simp [hBdef, Finsupp.single_apply, hxy]
  have hBy : B y = wy := by simp [hBdef, Finsupp.single_apply, hxy, Ne.symm hxy]
  have hBo : ∀ w, w ≠ x → w ≠ y → B w = 0 := fun w h1 h2 => by
    simp [hBdef, Finsupp.single_apply, Ne.symm h1, Ne.symm h2]
  have hBsupp : B.support ⊆ {x, y} := by
    intro w hw
    by_contra hw'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    exact (Finsupp.mem_support_iff.mp hw) (hBo w hw'.1 hw'.2)
  have hBpair : IsBalancedPair W r a B := by
    refine ⟨fun w => ?_, ?_, ?_, ?_, ?_⟩
    · by_cases h1 : w = x
      · rw [h1, hBx]; exact hwx0.le
      · by_cases h2 : w = y
        · rw [h2, hBy]; exact hwy0.le
        · rw [hBo w h1 h2]
    · intro w hw
      have := hBsupp hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl <;> assumption
    · exact (Finset.card_le_card hBsupp).trans (Finset.card_le_two)
    · rw [hBdef, mass_add, mass_single, mass_single, hwx, hwy, ← add_div]
      field_simp; ring
    · rw [hBdef, wsum_add, wsum_single, wsum_single, hwx, hwy]
      field_simp; ring
  set τ := min (W x / wx) (W y / wy) with hτ
  have hτ0 : 0 ≤ τ := le_min (div_nonneg (hW x) hwx0.le) (div_nonneg (hW y) hwy0.le)
  have hnn : IsNonneg (W - τ • B) := by
    intro w
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h1 : w = x
    · subst h1; rw [hBx]
      have := min_le_left (W w / wx) (W y / wy)
      rw [← hτ, le_div_iff₀ hwx0] at this
      linarith
    · by_cases h2 : w = y
      · subst h2; rw [hBy]
        have := min_le_right (W x / wx) (W w / wy)
        rw [← hτ, le_div_iff₀ hwy0] at this
        linarith
      · rw [hBo w h1 h2, mul_zero, sub_zero]; exact hW w
  rcases min_choice (W x / wx) (W y / wy) with hmin | hmin
  · refine recurse B τ x hτ0 hBpair hnn hx ?_
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hBx, hτ, hmin, div_mul_cancel₀ _ hwx0.ne', sub_self]
  · refine recurse B τ y hτ0 hBpair hnn hy ?_
    simp only [Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hBy, hτ, hmin, div_mul_cancel₀ _ hwy0.ne', sub_self]

theorem lemma_4_2 (C : WSet X) (hC : IsNonneg C) (hn : 0 < mass C) (r : X → ℝ) :
    ∃ (L : ℕ) (t : Fin L → ℝ) (B : Fin L → WSet X),
      (∀ s, 0 ≤ t s) ∧ (∀ s, IsBalancedPair C r (wsum C r / mass C) (B s)) ∧
        ∑ s, t s = mass C ∧ ∑ s, (t s / mass C) • B s = (mass C)⁻¹ • C := by
  obtain ⟨L, t, B, ht, hB, hsum, hW⟩ :=
    balanced_decomposition r (wsum C r / mass C) _ C rfl hC (by field_simp)
  refine ⟨L, t, B, ht, hB, hsum, ?_⟩
  rw [← hW, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [smul_smul, div_eq_inv_mul]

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

noncomputable def clusterSample (C : WSet X) {L m : ℕ} (B : Fin L → WSet X)
    (ω : Fin m → Fin L) : WSet X :=
  (mass C / m) • ∑ b, B (ω b)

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

open Finset

section pairs

variable {X : Type*}

lemma wsum_lin (W : WSet X) (p q : ℝ) (u v : X → ℝ) :
    wsum W (fun x => p * u x + q * v x) = p * wsum W u + q * wsum W v := by
  rw [wsum_fadd, wsum_fsmul, wsum_fsmul]

variable [PseudoMetricSpace X] {ι : Type*} [Fintype ι] [Nonempty ι]

end pairs

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*} [PseudoMetricSpace X]

noncomputable def optUncZ (k z : ℕ) [NeZero k] (P : WSet X) : ℝ :=
  ⨅ C : Fin k → X, uncCost P (powCost z C)

structure RefClustering (k z : ℕ) [NeZero k] (P : WSet X) (αref : ℝ) where
  κ : ℕ
  hκ : κ ≤ k
  center : Fin κ → X
  part : Fin κ → WSet X
  retained : WSet X
  nonneg : ∀ j, IsNonneg (part j)
  retained_nonneg : IsNonneg retained
  sum_eq : retained + ∑ j, part j = P
  nearest : ∀ j, ∀ x ∈ (part j).support, ∀ i, dist x (center j) ≤ dist x (center i)

  refc : X → X
  refc_spec : ∀ j, ∀ x ∈ (part j).support, refc x = center j
  mass_pos : ∀ j, 0 < mass (part j)
  cost_pos : ∀ j, 0 < wsum (part j) fun x => dist x (center j) ^ z
  approx : ∑ j, wsum (part j) (fun x => dist x (center j) ^ z) ≤ αref * optUncZ k z P

namespace RefClustering

variable {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref)

noncomputable def rz (j : Fin A.κ) (x : X) : ℝ := dist x (A.center j) ^ z

noncomputable def Φ (j : Fin A.κ) : ℝ := wsum (A.part j) (A.rz j)

noncomputable def Φtot : ℝ := ∑ j, A.Φ j

noncomputable def dec (j : Fin A.κ) :=
  lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)

noncomputable def L (j : Fin A.κ) : ℕ := (A.dec j).choose
noncomputable def t (j : Fin A.κ) : Fin (A.L j) → ℝ := (A.dec j).choose_spec.choose
noncomputable def B (j : Fin A.κ) : Fin (A.L j) → WSet X :=
  (A.dec j).choose_spec.choose_spec.choose

noncomputable def m (T : ℝ) (j : Fin A.κ) : ℕ := ⌈T * A.Φ j / A.Φtot⌉₊

abbrev Ω (T : ℝ) := (j : Fin A.κ) → Fin (A.m T j) → Fin (A.L j)

noncomputable def prob (T : ℝ) (ω : A.Ω T) : ℝ :=
  ∏ j, ∏ b, A.t j (ω j b) / mass (A.part j)

noncomputable def sample (T : ℝ) (ω : A.Ω T) : WSet X :=
  A.retained + ∑ j, clusterSample (A.part j) (A.B j) (ω j)

abbrev Pairs (T : ℝ) := (j : Fin A.κ) × Fin (A.m T j)

noncomputable def pair (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) : WSet X :=
  (mass (A.part s.1) / A.m T s.1) • A.B s.1 (ω s.1 s.2)

noncomputable def errVec {ι : Type*} [Fintype ι] [Nonempty ι] (T η : ℝ) (ω ω' : A.Ω T)
    (D : X → ι → ℝ) (β : ι → ℝ) (s : A.Pairs T) : ℝ :=
  (wsum (A.pair T ω s) (dualF D β) - wsum (A.pair T ω' s) (dualF D β)) /
    Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL D β) +
      wsum (A.sample T ω') (assignL D β)) / (T * η ^ (z - 2)))

def errVecs (T : ℝ) (ω ω' : A.Ω T) : Set (A.Pairs T → ℝ) :=
  {v | ∃ (C : Fin k → X) (β : Fin k → ℝ), v = A.errVec T 1 ω ω' (powCost z C) β}

end RefClustering

namespace A1

end A1

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma norm_sub_starProjection_le (U : Submodule ℝ E) [U.HasOrthogonalProjection] (y x : E)
    (hx : x ∈ U) : ‖y - U.starProjection y‖ ≤ ‖y - x‖ := by
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0, by rintro _ ⟨z, rfl⟩; exact norm_nonneg _⟩ (⟨x, hx⟩ : U)

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

theorem projection_lemma (S : Finset E) (c y : E) (hy : y ∈ S) (V₀ : Submodule ℝ E)
    [FiniteDimensional ℝ V₀] {τ : ℝ} (hτ : 0 < τ) :
    ∃ T ⊆ S, y ∈ T ∧ (T.card : ℝ) ≤ 1 + (τ⁻¹) ^ 2 ∧
      ∀ x ∈ S, |⟪x - (genSub V₀ T).starProjection x, c - (genSub V₀ T).starProjection c⟫| ≤
        τ * ‖x - (genSub V₀ T).starProjection x‖ * ‖c - y‖ := by
  classical
  set d := ‖c - y‖ with hd
  have hyT : ∀ T : Finset E, y ∈ T → y ∈ genSub V₀ T := fun T h =>
    Submodule.mem_sup_right (Submodule.subset_span (by exact_mod_cast h))
  rcases (norm_nonneg (c - y)).lt_or_eq with hdpos | hd0
  swap
  ·
    refine ⟨{y}, by simpa using hy, Finset.mem_singleton_self y, ?_, fun x _ => ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one]; nlinarith [sq_nonneg τ⁻¹]
    · have hcy : c = y := sub_eq_zero.mp (norm_eq_zero.mp hd0.symm)
      have hc : (genSub V₀ {y}).starProjection c = c :=
        (Submodule.starProjection_eq_self_iff).mpr (hcy ▸ hyT {y} (Finset.mem_singleton_self y))
      rw [hc, sub_self, inner_zero_right, abs_zero]
      exact mul_nonneg (mul_nonneg hτ.le (norm_nonneg _)) (norm_nonneg _)
  set pot : Finset E → ℝ := fun T => ‖c - (genSub V₀ T).starProjection c‖ ^ 2 with hpot
  let good : Finset E → Prop := fun T =>
    y ∈ T ∧ pot T ≤ d ^ 2 - ((T.card : ℝ) - 1) * τ ^ 2 * d ^ 2
  let G := S.powerset.filter good
  have hyG : {y} ∈ G := by
    refine Finset.mem_filter.mpr ⟨by simpa using hy, Finset.mem_singleton_self y, ?_⟩
    simp only [hpot, Finset.card_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_starProjection_le _ c y (hyT {y} (Finset.mem_singleton_self y))) 2
  obtain ⟨T, hTG, hTmax⟩ := Finset.exists_max_image G Finset.card ⟨{y}, hyG⟩
  obtain ⟨hTS, hyT', hpotT⟩ := Finset.mem_filter.mp hTG
  have hTS : T ⊆ S := Finset.mem_powerset.mp hTS
  refine ⟨T, hTS, hyT', ?_, ?_⟩
  ·
    have h0 : 0 ≤ pot T := sq_nonneg _
    have hd2 : 0 < d ^ 2 := by positivity
    have : ((T.card : ℝ) - 1) * τ ^ 2 ≤ 1 := by
      by_contra hcon
      push Not at hcon
      nlinarith
    have hτ2 : 0 < τ ^ 2 := by positivity
    rw [inv_pow, ← one_div]
    have := (le_div_iff₀ hτ2).mpr this
    linarith
  · intro x hxS
    by_contra hviol
    push Not at hviol
    set V := genSub V₀ T
    set u := x - V.starProjection x with hu
    set w := c - V.starProjection c with hw
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left, abs_zero, norm_zero, mul_zero, zero_mul] at hviol
      exact lt_irrefl _ hviol
    have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hxT : x ∉ T := by
      intro hx
      apply hu0
      rw [hu, sub_eq_zero]
      exact ((Submodule.starProjection_eq_self_iff).mpr
        (Submodule.mem_sup_right (Submodule.subset_span (by exact_mod_cast hx)))).symm
    set T' := insert x T
    have hVV' : V ≤ genSub V₀ T' :=
      sup_le_sup_left (Submodule.span_mono (by simp [T', Finset.coe_insert])) _
    have hxV' : x ∈ genSub V₀ T' :=
      Submodule.mem_sup_right (Submodule.subset_span (by simp [T']))
    set t := ⟪u, w⟫ / ‖u‖ ^ 2 with ht
    have hpmem : V.starProjection c + t • u ∈ genSub V₀ T' := by
      refine Submodule.add_mem _ (hVV' (Submodule.starProjection_apply_mem V c)) ?_
      refine Submodule.smul_mem _ _ (Submodule.sub_mem _ hxV' ?_)
      exact hVV' (Submodule.starProjection_apply_mem V x)
    have hpot' : pot T' ≤ pot T - ⟪u, w⟫ ^ 2 / ‖u‖ ^ 2 := by
      have hle := norm_sub_starProjection_le (genSub V₀ T') c _ hpmem
      have e : c - (V.starProjection c + t • u) = w - t • u := by rw [hw]; abel
      rw [e] at hle
      have hsq : ‖w - t • u‖ ^ 2 = pot T - ⟪u, w⟫ ^ 2 / ‖u‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, real_inner_comm, ht]
        simp only [hpot]
        rw [← hw]
        field_simp
        ring
      calc pot T' = ‖c - (genSub V₀ T').starProjection c‖ ^ 2 := rfl
        _ ≤ ‖w - t • u‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = _ := hsq
    have hgain : τ ^ 2 * d ^ 2 < ⟪u, w⟫ ^ 2 / ‖u‖ ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : τ * ‖u‖ * d < |⟪u, w⟫| := hviol
      have h2 : 0 ≤ τ * ‖u‖ * d := by positivity
      have := mul_lt_mul'' h1 h1 h2 h2
      rw [← sq_abs ⟪u, w⟫]
      nlinarith
    have hT'G : T' ∈ G := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hxS hTS),
        Finset.mem_insert_of_mem hyT', ?_⟩
      rw [Finset.card_insert_of_notMem hxT]
      push_cast
      linarith
    have := hTmax T' hT'G
    rw [Finset.card_insert_of_notMem hxT] at this
    omega

theorem projected_distance_sq (V : Submodule ℝ E) [V.HasOrthogonalProjection] (x c : E)
    {τ D : ℝ} (hcross : |⟪x - V.starProjection x, c - V.starProjection c⟫| ≤
      τ * ‖x - V.starProjection x‖ * D) (hD : D ≤ ‖x - c‖) (hτ : 0 ≤ τ) :
    |(‖V.starProjection x - V.starProjection c‖ ^ 2 + ‖x - V.starProjection x‖ ^ 2 +
        ‖c - V.starProjection c‖ ^ 2) - ‖x - c‖ ^ 2| ≤
      2 * τ * ‖x - V.starProjection x‖ * ‖x - c‖ := by
  set px := V.starProjection x
  set pc := V.starProjection c
  have hdec : x - c = (px - pc) + ((x - px) - (c - pc)) := by abel
  have horth1 : ⟪px - pc, x - px⟫ = 0 := by
    have hmem : px - pc ∈ V := Submodule.sub_mem _ (Submodule.starProjection_apply_mem V x)
      (Submodule.starProjection_apply_mem V c)
    exact Submodule.inner_right_of_mem_orthogonal hmem
      (Submodule.sub_starProjection_mem_orthogonal x)
  have horth2 : ⟪px - pc, c - pc⟫ = 0 := by
    have hmem : px - pc ∈ V := Submodule.sub_mem _ (Submodule.starProjection_apply_mem V x)
      (Submodule.starProjection_apply_mem V c)
    exact Submodule.inner_right_of_mem_orthogonal hmem
      (Submodule.sub_starProjection_mem_orthogonal c)
  have hnorm : ‖x - c‖ ^ 2 = ‖px - pc‖ ^ 2 + ‖x - px‖ ^ 2 + ‖c - pc‖ ^ 2 -
      2 * ⟪x - px, c - pc⟫ := by
    have e1 := norm_add_sq_real (px - pc) ((x - px) - (c - pc))
    have e2 : ⟪px - pc, (x - px) - (c - pc)⟫ = 0 := by
      rw [inner_sub_right, horth1, horth2, sub_zero]
    have e3 := norm_sub_sq_real (x - px) (c - pc)
    rw [hdec, e1, e2, e3]; ring
  rw [hnorm]
  have : |2 * ⟪x - px, c - pc⟫| ≤ 2 * τ * ‖x - px‖ * ‖x - c‖ := by
    rw [abs_mul, abs_two]
    have h3 : τ * ‖x - px‖ * D ≤ τ * ‖x - px‖ * ‖x - c‖ :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    linarith
  calc _ = |2 * ⟪x - px, c - pc⟫| := by congr 1; ring
    _ ≤ _ := this

end CapCoreset
end

section
namespace CapCoreset

open Finset

noncomputable def clip (a t : ℝ) : ℝ := max (-a) (min a t)

lemma single_centre_of_covers {X : Type*} [PseudoMetricSpace X] (S : Finset X)
    (hS : S.Nonempty) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) (n : ℕ) (hn : 8 / ρ ≤ 2 ^ n)
    (G : ℕ) (cov : X → ℤ → Finset X) (hcovc : ∀ y t, (cov y t).card ≤ G)
    (hcov : ∀ y t, Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆
      ⋃ w ∈ cov y t, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4)) :
    ∃ 𝓑 : Finset (X → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      𝓑.card ≤ 2 * S.card + S.card * S.card * ((2 * n + 1) * G) ∧
      ∀ c : X, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  classical
  set tL : X × X → ℤ := fun p => Int.log 2 (ρ * dist p.1 p.2 / 4)
  set B₁ : Finset (X → ℝ) := S.image fun y => fun x => dist x y
  set B₂ : Finset (X → ℝ) := S.image fun y => fun x => (1 + ρ / 4) * dist x y
  set B₃ : Finset (X → ℝ) := (S ×ˢ S).biUnion fun p => (Finset.range (2 * n + 1)).biUnion
    fun j => (cov p.1 (tL p + j)).image fun w => fun x => dist x w + ρ * (2 : ℝ) ^ (tL p + j) / 4
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, ?_, ?_⟩
  ·
    intro b hb x
    simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
    rcases hb with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨p, -, j, -, w, -, rfl⟩
    · exact dist_nonneg
    · have : 0 ≤ dist x y := dist_nonneg; positivity
    · have : 0 ≤ dist x w := dist_nonneg; positivity
  ·
    set m := S.card
    have c1 : B₁.card ≤ m := Finset.card_image_le
    have c2 : B₂.card ≤ m := Finset.card_image_le
    have c3 : B₃.card ≤ m * m * ((2 * n + 1) * G) := by
      refine (Finset.card_biUnion_le_card_mul _ _ ((2 * n + 1) * G)
        fun p _ => ?_).trans ?_
      · refine (Finset.card_biUnion_le_card_mul _ _ G fun j _ => ?_).trans ?_
        · exact Finset.card_image_le.trans (hcovc _ _)
        · rw [Finset.card_range]
      · rw [Finset.card_product]
    have hcard : (B₁ ∪ B₂ ∪ B₃).card ≤ 2 * m + m * m * ((2 * n + 1) * G) := by
      calc (B₁ ∪ B₂ ∪ B₃).card ≤ (B₁ ∪ B₂).card + B₃.card := Finset.card_union_le _ _
        _ ≤ B₁.card + B₂.card + B₃.card := by
            gcongr; exact Finset.card_union_le _ _
        _ ≤ _ := by omega
    exact hcard
  ·
    intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => dist c y) hS
    set D := dist c y with hDdef
    have hD0 : 0 ≤ D := dist_nonneg
    have hDx : ∀ x ∈ S, D ≤ dist x c := fun x hx => by rw [dist_comm x]; exact hy x hx
    by_cases hDz : D = 0
    ·
      refine ⟨fun x => dist x y, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hyS)), 0, le_rfl, fun x _ => ?_⟩
      have e : dist x c = dist x y := by
        have h1 := dist_triangle x c y
        have h2 := dist_triangle x y c
        rw [dist_comm y c, ← hDdef, hDz] at h2
        rw [← hDdef, hDz] at h1
        linarith
      rw [max_eq_right dist_nonneg, e]
      constructor
      · exact le_rfl
      · have := (dist_nonneg : 0 ≤ dist x y); nlinarith
    have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    by_cases hmid : ∃ z ∈ S, ρ * dist y z / 4 ≤ D ∧ D ≤ 4 * dist y z / ρ
    ·
      obtain ⟨z, hzS, h1, h2⟩ := hmid
      set L := dist y z
      have hL : 0 < L := by
        by_contra hL; push Not at hL
        have : L = 0 := le_antisymm hL dist_nonneg
        rw [this, mul_zero, zero_div] at h2; linarith
      set τ := Int.log 2 D with hτ
      have hτ1 : (2 : ℝ) ^ τ ≤ D := by
        have := Int.zpow_log_le_self (b := 2) (by norm_num) hDpos; simpa using this
      have hτ2 : D < (2 : ℝ) ^ (τ + 1) := by
        have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) D; simpa using this
      have hLpos : 0 < ρ * L / 4 := by positivity
      have ht0 : tL (y, z) ≤ τ := Int.log_mono_right hLpos h1
      have htn : τ ≤ tL (y, z) + 2 * n := by
        have hA : ρ * L / 4 < (2 : ℝ) ^ (tL (y, z) + 1) := by
          have := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) (ρ * L / 4); simpa using this
        have h16 : 16 / ρ ^ 2 ≤ (2 : ℝ) ^ (2 * n) := by
          have : (8 / ρ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
          rw [← pow_mul, mul_comm] at this
          refine le_trans ?_ this
          rw [div_pow]; gcongr; norm_num
        have hB : D ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := by
          calc D ≤ 4 * L / ρ := h2
            _ = ρ * L / 4 * (16 / ρ ^ 2) := by field_simp; ring
            _ ≤ _ := by gcongr
        have hC : (2 : ℝ) ^ τ < (2 : ℝ) ^ (tL (y, z) + 1 + 2 * (n : ℤ)) := by
          rw [zpow_add₀ (by norm_num), show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring,
            zpow_natCast]
          calc (2 : ℝ) ^ τ ≤ D := hτ1
            _ ≤ ρ * L / 4 * (2 : ℝ) ^ (2 * n) := hB
            _ < (2 : ℝ) ^ (tL (y, z) + 1) * (2 : ℝ) ^ (2 * n) := by gcongr
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hC
        omega
      set j : ℕ := (τ - tL (y, z)).toNat
      have hj : tL (y, z) + (j : ℤ) = τ := by
        simp only [j]; rw [Int.toNat_of_nonneg (by omega)]; ring
      have hjr : j < 2 * n + 1 := by simp only [j]; omega
      have hcball : c ∈ Metric.closedBall y (2 * (2 : ℝ) ^ τ) := by
        rw [Metric.mem_closedBall, ← hDdef]
        have : (2 : ℝ) ^ (τ + 1) = 2 * 2 ^ τ := by rw [zpow_add_one₀ (by norm_num)]; ring
        linarith
      obtain ⟨w, hw, hcw⟩ := Set.mem_iUnion₂.mp (hcov y τ hcball)
      rw [Metric.mem_closedBall] at hcw
      have hs0 : 0 < (2 : ℝ) ^ τ := by positivity
      have hcw' : dist c w ≤ ρ * 2 ^ τ / 4 := hcw
      refine ⟨fun x => dist x w + ρ * (2 : ℝ) ^ τ / 4, ?_, 0, le_rfl, fun x hx => ?_⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(y, z),
          Finset.mem_product.mpr ⟨hyS, hzS⟩, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjr,
            Finset.mem_image.mpr ⟨w, ?_, ?_⟩⟩⟩)
        · rw [hj]; exact hw
        · simp only [hj]
      · have hb0 : 0 ≤ dist x w + ρ * (2 : ℝ) ^ τ / 4 := by
          have := (dist_nonneg : 0 ≤ dist x w); positivity
        rw [max_eq_right hb0]
        have t1 := dist_triangle x w c
        have t2 := dist_triangle x c w
        rw [dist_comm w c] at t1
        have hsx : (2 : ℝ) ^ τ ≤ dist x c := hτ1.trans (hDx x hx)
        constructor
        · linarith
        · nlinarith
    ·
      push Not at hmid
      refine ⟨fun x => (1 + ρ / 4) * dist x y, Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hyS)), (1 + ρ / 4) * D,
        by positivity, fun x hx => ?_⟩
      have hxc := hDx x hx
      set Lx := dist x y with hLx
      have hLx0 : 0 ≤ Lx := dist_nonneg
      have t1 : dist x c ≤ Lx + D := by
        have := dist_triangle x y c; rw [dist_comm y c] at this; linarith
      have t2 : Lx ≤ dist x c + D := dist_triangle x c y
      by_cases hnear : ρ * dist y x / 4 ≤ D
      · have hfar := hmid x hx hnear
        rw [dist_comm y x, ← hLx] at hfar
        have hLD : Lx ≤ ρ * D / 4 := by
          rw [div_lt_iff₀ hρ0] at hfar; nlinarith
        have hbu : (1 + ρ / 4) * Lx ≤ (1 + ρ / 4) * D := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
        rw [max_eq_left hbu]
        constructor
        · nlinarith
        · nlinarith
      · push Not at hnear
        rw [dist_comm y x, ← hLx] at hnear
        constructor
        · refine le_trans ?_ (le_max_right _ _); nlinarith
        · refine max_le (by nlinarith) ?_
          nlinarith [mul_nonneg hρ0.le hLx0, mul_nonneg (mul_nonneg hρ0.le hρ0.le) hLx0]

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma packing_card (P : Finset E) (y : E) {R δ : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hP : ∀ p ∈ P, dist p y ≤ R) (hsep : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → δ < dist p p') :
    (P.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ E := by
  classical
  letI : MeasurableSpace E := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  set μ : Measure E := Measure.addHaar
  set n := Module.finrank ℝ E
  have hδ2 : 0 < δ / 2 := by positivity
  have hB0 : μ (Metric.ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos μ _ one_pos).ne'
  have hBt : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hdisj : (P : Set E).PairwiseDisjoint fun p => Metric.ball p (δ / 2) := by
    intro p hp p' hp' hne
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rw [Metric.mem_ball] at hz hz'
    have := hsep p hp p' hp' hne
    have := dist_triangle_right p p' z
    have h1 := dist_comm p z; have h2 := dist_comm p' z
    linarith
  have hsub : (⋃ p ∈ P, Metric.ball p (δ / 2)) ⊆ Metric.ball y (R + δ / 2) := by
    intro z hz
    obtain ⟨p, hp, hz⟩ := Set.mem_iUnion₂.mp hz
    rw [Metric.mem_ball] at hz ⊢
    have := hP p hp
    have := dist_triangle z p y
    linarith
  have hmeas := measure_mono (μ := μ) hsub
  rw [measure_biUnion_finset hdisj (fun p _ => Metric.isOpen_ball.measurableSet)] at hmeas
  simp only [Measure.addHaar_ball_of_pos μ _ hδ2, Measure.addHaar_ball_of_pos μ _
    (by positivity : 0 < R + δ / 2), Finset.sum_const, nsmul_eq_mul] at hmeas
  rw [← mul_assoc, ENNReal.mul_le_mul_iff_left hB0 hBt] at hmeas
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hmeas
  have e : (1 + 2 * R / δ) ^ n = (R + δ / 2) ^ n / (δ / 2) ^ n := by
    rw [← div_pow]; congr 1; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]
  exact hmeas

lemma ball_net (y : E) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) :
    ∃ T : Finset E, (T.card : ℝ) ≤ (1 + 2 * R / δ) ^ Module.finrank ℝ E ∧
      Metric.closedBall y R ⊆ ⋃ w ∈ T, Metric.closedBall w δ := by
  classical
  set B : ℝ := (1 + 2 * R / δ) ^ Module.finrank ℝ E
  let Sep : Finset E → Prop := fun P => (∀ p ∈ P, dist p y ≤ R) ∧
    ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → δ < dist p p'
  let good : ℕ → Prop := fun c => ∃ P : Finset E, P.card = c ∧ Sep P
  have hbound : ∀ c, good c → c ≤ ⌊B⌋₊ := by
    rintro c ⟨P, rfl, h1, h2⟩
    exact Nat.le_floor (packing_card P y hδ hR h1 h2)
  have h0 : good 0 := ⟨∅, rfl, by simp, by simp⟩
  set c := Nat.findGreatest good ⌊B⌋₊
  obtain ⟨P, hPc, hP1, hP2⟩ : good c := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨P, ?_, ?_⟩
  · rw [hPc]
    have := Nat.findGreatest_le (P := good) ⌊B⌋₊
    exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
  · intro z hz
    by_contra hnot
    have hfar : ∀ w ∈ P, δ < dist z w := by
      intro w hw
      by_contra h; push Not at h
      exact hnot (Set.mem_iUnion₂.mpr ⟨w, hw, Metric.mem_closedBall.mpr h⟩)
    have hzP : z ∉ P := fun h => by have := hfar z h; simp at this; linarith
    have hgood : good (c + 1) := by
      refine ⟨insert z P, by rw [Finset.card_insert_of_notMem hzP, hPc], ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact Metric.mem_closedBall.mp hz
        · exact hP1 p hp
      · intro p hp p' hp' hne
        rcases Finset.mem_insert.mp hp with h | h <;>
          rcases Finset.mem_insert.mp hp' with h' | h'
        · exact absurd (h.trans h'.symm) hne
        · rw [h]; exact hfar p' h'
        · rw [h', dist_comm]; exact hfar p h
        · exact hP2 p h p' h' hne
    have := Nat.le_findGreatest (hbound _ hgood) hgood
    omega

end packing

lemma count_bound_66 (m n d G : ℕ) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2)
    (hn : (2 : ℝ) ^ n < 16 / ρ) (hG : (G : ℝ) ≤ (1 + 16 / ρ) ^ d) :
    (2 * m + m * m * ((2 * n + 1) * G) : ℝ) ≤ (m + 1) ^ 2 * (2 / ρ) ^ (3 * d + 5) := by
  set Y : ℝ := 2 / ρ with hY
  have hY4 : 4 < Y := by rw [hY, lt_div_iff₀ hρ0]; linarith
  have hY1 : 1 ≤ Y := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg G
  have hY2 : 16 ≤ Y ^ 2 := by nlinarith
  have hY3 : 16 * Y ≤ Y ^ 3 := by
    have := mul_le_mul_of_nonneg_left hY2 (by linarith : (0 : ℝ) ≤ Y)
    calc 16 * Y = Y * 16 := by ring
      _ ≤ Y * Y ^ 2 := this
      _ = Y ^ 3 := by ring
  have h16 : 1 + 16 / ρ ≤ Y ^ 3 := by
    have e : 16 / ρ = 8 * Y := by rw [hY]; ring
    rw [e]
    linarith
  have hGY : (G : ℝ) ≤ Y ^ (3 * d) := by
    rw [pow_mul]; exact hG.trans (pow_le_pow_left₀ (by positivity) h16 d)
  have hnY : (2 * n + 1 : ℝ) ≤ Y ^ 4 := by
    have hnn : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have e : 16 / ρ = 8 * Y := by rw [hY]; ring
    have h3 : (24 : ℝ) * Y ≤ Y ^ 4 := by
      have h64 : (64 : ℝ) ≤ Y ^ 3 := by linarith
      have := mul_le_mul_of_nonneg_left h64 (by linarith : (0 : ℝ) ≤ Y)
      calc 24 * Y ≤ Y * 64 := by linarith
        _ ≤ Y * Y ^ 3 := this
        _ = Y ^ 4 := by ring
    rw [e] at hn
    linarith
  have hprod : (2 * n + 1 : ℝ) * G ≤ Y ^ 4 * Y ^ (3 * d) :=
    mul_le_mul hnY hGY hG0 (by positivity)
  have hYp : Y ≤ Y ^ 4 * Y ^ (3 * d) := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ (4 + 3 * d) := pow_le_pow_right₀ hY1 (by omega)
      _ = Y ^ 4 * Y ^ (3 * d) := pow_add _ _ _
  have e5 : (Y : ℝ) ^ (3 * d + 5) = Y * (Y ^ 4 * Y ^ (3 * d)) := by ring
  have hP0 : (0 : ℝ) ≤ (2 * n + 1) * G := by positivity
  have hm2 : (m : ℝ) * m ≤ (m + 1) ^ 2 := by nlinarith
  have hm3 : 2 * (m : ℝ) ≤ 2 * (m + 1) ^ 2 := by nlinarith
  calc (2 * m + m * m * ((2 * n + 1) * G) : ℝ)
      ≤ 2 * (m + 1) ^ 2 + (m + 1) ^ 2 * ((2 * n + 1) * G) := by
        have := mul_le_mul_of_nonneg_right hm2 hP0; linarith
    _ ≤ (m + 1) ^ 2 * (2 * (Y ^ 4 * Y ^ (3 * d))) := by
        have := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ (m + 1) ^ 2)
        have h2 : (2 : ℝ) ≤ Y ^ 4 * Y ^ (3 * d) := by linarith
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (m + 1) ^ 2)
        nlinarith
    _ ≤ (m + 1) ^ 2 * Y ^ (3 * d + 5) := by
        rw [e5]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : 0 ≤ Y ^ 4 * Y ^ (3 * d) := by positivity
        nlinarith

theorem lemma_6_6_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset E) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∃ 𝓑 : Finset (E → ℝ), (∀ b ∈ 𝓑, ∀ x, 0 ≤ b x) ∧
      Real.log 𝓑.card ≤
        5 * (Real.log (S.card + 1) + (Module.finrank ℝ E + 1) * Real.log (2 / ρ)) ∧
      ∀ c : E, ∃ b ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ S,
        dist x c ≤ max u (b x) ∧ max u (b x) ≤ (1 + ρ) * dist x c := by
  classical
  set d := Module.finrank ℝ E
  have hY0 : 0 ≤ Real.log (2 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  have hm0 : 0 ≤ Real.log ((S.card : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _; linarith)
  have hRHS : 0 ≤ 5 * (Real.log (S.card + 1) + (d + 1) * Real.log (2 / ρ)) := by positivity
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨{fun _ => 0}, by simp, ?_, ?_⟩
    · simp only [Finset.card_singleton, Nat.cast_one, Real.log_one]; exact hRHS
    · intro c; exact ⟨_, Finset.mem_singleton_self _, 0, le_rfl, by simp [hS]⟩
  have hex : ∃ n : ℕ, 8 / ρ ≤ 2 ^ n :=
    (pow_unbounded_of_one_lt (8 / ρ) (by norm_num : (1 : ℝ) < 2)).imp fun _ h => h.le
  set n := Nat.find hex with hndef
  have hn : 8 / ρ ≤ 2 ^ n := Nat.find_spec hex
  have hn16 : (2 : ℝ) ^ n < 16 / ρ := by
    have h8 : 1 < 8 / ρ := by rw [lt_div_iff₀ hρ0]; linarith
    obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
      have := hn; rw [h0, pow_zero] at this; linarith
    have hlt : ¬ 8 / ρ ≤ 2 ^ n' := Nat.find_min hex (by omega)
    push Not at hlt
    rw [hn', pow_succ]
    have : 16 / ρ = 8 / ρ * 2 := by ring
    rw [this]; linarith
  set G : ℕ := ⌊(1 + 16 / ρ) ^ d⌋₊
  have hball : ∀ (y : E) (t : ℤ), ∃ T : Finset E, T.card ≤ G ∧
      Metric.closedBall y (2 * (2 : ℝ) ^ t) ⊆ ⋃ w ∈ T, Metric.closedBall w (ρ * (2 : ℝ) ^ t / 4) := by
    intro y t
    obtain ⟨T, hT, hcov⟩ := ball_net y (R := 2 * (2 : ℝ) ^ t) (δ := ρ * (2 : ℝ) ^ t / 4)
      (by positivity) (by positivity)
    have e : 1 + 2 * (2 * (2 : ℝ) ^ t) / (ρ * 2 ^ t / 4) = 1 + 16 / ρ := by
      field_simp; ring
    rw [e] at hT
    exact ⟨T, Nat.le_floor hT, hcov⟩
  choose cov hcovc hcov using hball
  obtain ⟨𝓑, h𝓑0, hcard, h𝓑⟩ := single_centre_of_covers S hS hρ0 hρ n hn G cov hcovc hcov
  refine ⟨𝓑, h𝓑0, ?_, h𝓑⟩
  set m := S.card
  have hG : (G : ℝ) ≤ (1 + 16 / ρ) ^ d := Nat.floor_le (by positivity)
  have hreal : (𝓑.card : ℝ) ≤ (m + 1) ^ 2 * (2 / ρ) ^ (3 * d + 5) := by
    refine le_trans ?_ (count_bound_66 m n d G hρ0 hρ hn16 hG)
    exact_mod_cast hcard
  rcases Nat.eq_zero_or_pos 𝓑.card with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS
  · calc Real.log 𝓑.card ≤ Real.log ((m + 1) ^ 2 * (2 / ρ) ^ (3 * d + 5)) :=
        Real.log_le_log (by exact_mod_cast h0) hreal
      _ = 2 * Real.log (m + 1) + (3 * d + 5) * Real.log (2 / ρ) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
        push_cast; ring
      _ ≤ _ := by nlinarith

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

lemma sum_choose_le (N q : ℕ) : ∑ k ∈ Iic q, N.choose k ≤ (2 * (N + 1)) ^ q := by
  calc ∑ k ∈ Iic q, N.choose k ≤ ∑ _k ∈ Iic q, (N + 1) ^ q :=
        Finset.sum_le_sum fun k hk => by
          have hk' : k ≤ q := Finset.mem_Iic.mp hk
          calc N.choose k ≤ N ^ k := Nat.choose_le_pow N k
            _ ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
            _ ≤ (N + 1) ^ q := Nat.pow_le_pow_right (by omega) hk'
    _ = (q + 1) * (N + 1) ^ q := by rw [Finset.sum_const, Nat.card_Iic, smul_eq_mul]
    _ ≤ 2 ^ q * (N + 1) ^ q := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self)
    _ = (2 * (N + 1)) ^ q := (mul_pow _ _ _).symm

end PD83

def Estimates {E : Type*} [NormedAddCommGroup E] (S : Finset E) (r : E → ℝ) (α : ℝ) (c : E)
    (b e : E → ℝ) (u : ℝ) : Prop :=
  0 ≤ u ∧ ∀ x ∈ S, 0 ≤ max u (b x) + e x - ‖x - c‖ ∧
    max u (b x) + e x - ‖x - c‖ ≤ α * r x + α ^ 2 * ‖x - c‖

section proj
variable {d : ℕ}

noncomputable def projPt (V : Submodule ℝ (Euc d)) (x : Euc d) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ V) ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim ((stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto x)).ofLp
    ![‖x - V.starProjection x‖, 0])

noncomputable def projCtr (V : Submodule ℝ (Euc d)) (c : Euc d) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ V) ⊕ Fin 2) :=
  WithLp.toLp 2 (Sum.elim ((stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto c)).ofLp
    ![0, ‖c - V.starProjection c‖])

lemma dist_projPt_sq (V : Submodule ℝ (Euc d)) (x c : Euc d) :
    dist (projPt V x) (projCtr V c) ^ 2 = ‖V.starProjection x - V.starProjection c‖ ^ 2 +
      ‖x - V.starProjection x‖ ^ 2 + ‖c - V.starProjection c‖ ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp only [projPt, projCtr, Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
    Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, sub_zero, zero_sub,
    neg_sq]
  have h1 : ∑ i, ((stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto x) i -
      (stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto c) i) ^ 2 =
      ‖V.starProjection x - V.starProjection c‖ ^ 2 := by
    rw [← map_sub (V.starProjection), Submodule.starProjection_apply]
    have : ‖((V.orthogonalProjectionOnto (x - c) : V) : Euc d)‖ =
        ‖(stdOrthonormalBasis ℝ V).repr (V.orthogonalProjectionOnto (x - c))‖ := by
      rw [LinearIsometryEquiv.norm_map]; rfl
    rw [this, EuclideanSpace.norm_sq_eq, map_sub, map_sub]
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1]; ring

lemma finrank_genSub_le (V₀ : Submodule ℝ (Euc d)) (T : Finset (Euc d)) :
    Module.finrank ℝ (genSub V₀ T) ≤ Module.finrank ℝ V₀ + T.card :=
  (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (finrank_span_finset_le_card T) _)

lemma proj_family (S : Finset (Euc d)) (hS : S.Nonempty) (V₀ : Submodule ℝ (Euc d))
    {τ ρ : ℝ} (hτ : 0 < τ) (hρ0 : 0 < ρ) (hρ : ρ < 1 / 2) :
    ∃ 𝓑 : Finset ((Euc d → ℝ) × (Euc d → ℝ)),
      Real.log 𝓑.card ≤ (1 + τ⁻¹ ^ 2) * Real.log (2 * (S.card + 1)) +
        5 * (Real.log (S.card + 1) + (Module.finrank ℝ V₀ + τ⁻¹ ^ 2 + 4) * Real.log (2 / ρ)) ∧
      ∀ c : Euc d, ∃ be ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∃ T ⊆ S,
        (∃ y ∈ T, ∀ x ∈ S, ‖c - y‖ ≤ ‖c - x‖) ∧
        ∀ x ∈ S, 0 ≤ max u (be.1 x) + be.2 x - ‖x - c‖ ∧
          max u (be.1 x) + be.2 x - ‖x - c‖ ≤
            ρ * ‖x - c‖ + 5 * τ * ‖x - (genSub V₀ T).starProjection x‖ := by
  classical
  set m := S.card with hm
  set L : ℕ := ⌊1 + τ⁻¹ ^ 2⌋₊ with hL
  set 𝒯 : Finset (Finset (Euc d)) := (Iic L).biUnion fun j => S.powersetCard j with h𝒯def
  have h𝒯 : (𝒯.card : ℝ) ≤ (2 * (m + 1)) ^ L := by
    have : 𝒯.card ≤ ∑ j ∈ Iic L, m.choose j :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => (Finset.card_powersetCard j S).le)
    exact_mod_cast this.trans (PD83.sum_choose_le m L)
  choose 𝓑' h𝓑'0 h𝓑'log h𝓑' using fun T : Finset (Euc d) =>
    lemma_6_6_gen (S.image (projPt (genSub V₀ T))) hρ0 hρ
  set Bmax : ℝ := 5 * (Real.log (m + 1) + (Module.finrank ℝ V₀ + τ⁻¹ ^ 2 + 4) * Real.log (2 / ρ))
  have hlogρ : 0 ≤ Real.log (2 / ρ) := Real.log_nonneg (by rw [le_div_iff₀ hρ0]; linarith)
  have hlogm : 0 ≤ Real.log ((m : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  have hlog2m : 0 ≤ Real.log (2 * ((m : ℝ) + 1)) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _; linarith)
  have hL1 : (L : ℝ) ≤ 1 + τ⁻¹ ^ 2 := Nat.floor_le (by positivity)
  have hBT : ∀ T ∈ 𝒯, ((𝓑' T).card : ℝ) ≤ Real.exp Bmax := by
    intro T hT
    obtain ⟨j, hj, hTj⟩ := Finset.mem_biUnion.mp hT
    rw [Finset.mem_powersetCard] at hTj
    have hTc : (T.card : ℝ) ≤ 1 + τ⁻¹ ^ 2 := by
      rw [hTj.2]; exact (Nat.cast_le.mpr (Finset.mem_Iic.mp hj)).trans hL1
    have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ
        (Fin (Module.finrank ℝ (genSub V₀ T)) ⊕ Fin 2)) : ℕ) : ℝ) + 1 ≤
        Module.finrank ℝ V₀ + τ⁻¹ ^ 2 + 4 := by
      rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have := finrank_genSub_le V₀ T
      have : (Module.finrank ℝ (genSub V₀ T) : ℝ) ≤ Module.finrank ℝ V₀ + T.card := by
        exact_mod_cast this
      push_cast; linarith
    have himg : ((S.image (projPt (genSub V₀ T))).card : ℝ) + 1 ≤ m + 1 := by
      have := (Nat.cast_le (α := ℝ)).mpr (Finset.card_image_le (s := S) (f := projPt (genSub V₀ T)))
      linarith
    have hb : Real.log (𝓑' T).card ≤ Bmax := by
      refine (h𝓑'log T).trans ?_
      have l1 : Real.log (((S.image (projPt (genSub V₀ T))).card : ℝ) + 1) ≤ Real.log (m + 1) :=
        Real.log_le_log (by positivity) himg
      have l2 := mul_le_mul_of_nonneg_right hdim hlogρ
      simp only [Bmax]; linarith
    rcases Nat.eq_zero_or_pos (𝓑' T).card with h0 | hpos
    · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
    · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp hb
  refine ⟨𝒯.biUnion fun T => (𝓑' T).image fun b' =>
    ((fun x => b' (projPt (genSub V₀ T) x)),
      fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖), ?_, ?_⟩
  · have hRHS : 0 ≤ (1 + τ⁻¹ ^ 2) * Real.log (2 * (m + 1)) + Bmax := by positivity
    rcases Nat.eq_zero_or_pos (𝒯.biUnion fun T => (𝓑' T).image fun b' =>
      ((fun x => b' (projPt (genSub V₀ T) x)),
        fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖)).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS
    have hc : ((𝒯.biUnion fun T => (𝓑' T).image fun b' =>
        ((fun x => b' (projPt (genSub V₀ T) x)),
          fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖)).card : ℝ) ≤
        𝒯.card * Real.exp Bmax := by
      calc _ ≤ ∑ T ∈ 𝒯, (((𝓑' T).image fun b' =>
            ((fun x => b' (projPt (genSub V₀ T) x)),
              fun x => 2 * τ * ‖x - (genSub V₀ T).starProjection x‖)).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ 𝒯, Real.exp Bmax := Finset.sum_le_sum fun T hT =>
            (Nat.cast_le.mpr Finset.card_image_le).trans (hBT T hT)
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h𝒯pos : 0 < 𝒯.card := by
      obtain ⟨_, hz⟩ := Finset.card_pos.mp hpos
      obtain ⟨T, hT, -⟩ := Finset.mem_biUnion.mp hz
      exact Finset.card_pos.mpr ⟨T, hT⟩
    calc Real.log _ ≤ Real.log (𝒯.card * Real.exp Bmax) :=
          Real.log_le_log (by exact_mod_cast hpos) hc
      _ = Real.log 𝒯.card + Bmax := by
          rw [Real.log_mul (by exact_mod_cast h𝒯pos.ne') (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ L * Real.log (2 * (m + 1)) + Bmax := by
          have := Real.log_le_log (by exact_mod_cast h𝒯pos) h𝒯
          rw [Real.log_pow] at this; linarith
      _ ≤ _ := by have := mul_le_mul_of_nonneg_right hL1 hlog2m; linarith
  · intro c
    obtain ⟨y, hyS, hy⟩ := S.exists_min_image (fun y => ‖c - y‖) hS
    obtain ⟨T, hTS, hyT, hTcard, hcross⟩ := projection_lemma S c y hyS V₀ hτ
    have hT𝒯 : T ∈ 𝒯 := Finset.mem_biUnion.mpr ⟨T.card, Finset.mem_Iic.mpr (Nat.le_floor hTcard),
      Finset.mem_powersetCard.mpr ⟨hTS, rfl⟩⟩
    obtain ⟨b', hb', u, hu, hbu⟩ := h𝓑' T (projCtr (genSub V₀ T) c)
    refine ⟨_, Finset.mem_biUnion.mpr ⟨T, hT𝒯, Finset.mem_image_of_mem _ hb'⟩, u, hu, T, hTS,
      ⟨y, hyT, fun x hx => hy x hx⟩, fun x hx => ?_⟩
    obtain ⟨l1, l2⟩ := hbu (projPt (genSub V₀ T) x) (Finset.mem_image_of_mem _ hx)
    have hD : ‖c - y‖ ≤ ‖x - c‖ := by rw [norm_sub_rev x c]; exact hy x hx
    have hpd := projected_distance_sq (genSub V₀ T) x c (hcross x hx) hD hτ.le
    rw [← dist_projPt_sq] at hpd
    set n := ‖x - c‖
    set pp := ‖x - (genSub V₀ T).starProjection x‖
    set dV := dist (projPt (genSub V₀ T) x) (projCtr (genSub V₀ T) c)
    have hn0 : 0 ≤ n := norm_nonneg _
    have hp0 : 0 ≤ pp := norm_nonneg _
    have hd0 : 0 ≤ dV := dist_nonneg
    obtain ⟨k1, k2⟩ := abs_le.mp hpd
    have hτp : 0 ≤ 2 * τ * pp := by positivity
    have hup : dV ≤ n + 2 * τ * pp := by
      by_contra h; push Not at h
      have : (n + 2 * τ * pp) * (n + 2 * τ * pp) < dV * dV := mul_self_lt_mul_self (by positivity) h
      nlinarith
    have hlo : n ≤ dV + 2 * τ * pp := by
      by_contra h; push Not at h
      have : (dV + 2 * τ * pp) * (dV + 2 * τ * pp) < n * n := mul_self_lt_mul_self (by positivity) h
      nlinarith
    show 0 ≤ max u (b' (projPt (genSub V₀ T) x)) + 2 * τ * pp - n ∧
      max u (b' (projPt (genSub V₀ T) x)) + 2 * τ * pp - n ≤ ρ * n + 5 * τ * pp
    constructor
    · linarith
    · have a1 : (1 + ρ) * dV ≤ (1 + ρ) * (n + 2 * τ * pp) :=
        mul_le_mul_of_nonneg_left hup (by linarith)
      have a2 : 0 ≤ τ * pp := by positivity
      nlinarith

lemma plog_facts {m : ℕ} {α : ℝ} (hm : 1 ≤ m) (hα0 : 0 < α) (hα : α < 1 / 2) :
    1 ≤ plog (m / α) ∧ Real.log (m + 1) ≤ plog (m / α) ∧
      Real.log (2 * (m + 1)) ≤ 2 * plog (m / α) ∧ Real.log (2 / α ^ 2) ≤ 3 * plog (m / α) ∧
      Real.log (4 / α ^ 2) ≤ 3 * plog (m / α) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set Z : ℝ := 2 + m / α with hZ
  have hinv : 2 < 1 / α := by rw [lt_div_iff₀ hα0]; linarith
  have hmα : 1 / α ≤ m / α := div_le_div_of_nonneg_right hm1 hα0.le
  have hmm : (m : ℝ) ≤ m / α := by
    rw [le_div_iff₀ hα0]; nlinarith
  have hZ4 : 4 ≤ Z := by linarith
  have hZα : 1 / α ≤ Z := by linarith
  have hZm : (m : ℝ) + 1 ≤ Z := by linarith
  have hpl : plog (m / α) = Real.log Z := rfl
  rw [hpl]
  have hlogZ3 : Real.log (4 / α ^ 2) ≤ 3 * Real.log Z := by
    have e := Real.log_pow Z 3; push_cast at e
    rw [← e]
    refine Real.log_le_log (by positivity) ?_
    have h1 : 4 / α ^ 2 = 4 * (1 / α) * (1 / α) := by field_simp
    rw [h1]
    have : 4 * (1 / α) ≤ Z * Z := by nlinarith
    have h2 := mul_le_mul this hZα (by positivity) (by positivity)
    calc 4 * (1 / α) * (1 / α) ≤ Z * Z * Z := h2
      _ = Z ^ 3 := by ring
  refine ⟨?_, Real.log_le_log (by positivity) hZm, ?_, ?_, hlogZ3⟩
  · have : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  · have e := Real.log_pow Z 2; push_cast at e
    rw [← e]
    exact Real.log_le_log (by positivity) (by nlinarith)
  · refine le_trans (Real.log_le_log (by positivity) ?_) hlogZ3
    exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg α)

lemma log_nat_mono {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

lemma estimates_empty {d : ℕ} (r : Euc d → ℝ) (α : ℝ) (c : Euc d) :
    Estimates (∅ : Finset (Euc d)) r α c 0 0 0 := ⟨le_rfl, by simp⟩

theorem lemma_6_4_i_ii : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (S : Finset (Euc d)) (r : Euc d → ℝ)
    (α : ℝ), (∀ x, 0 ≤ r x) → 0 < α → α < 1 / 2 →
    (∃ 𝓑 : Finset ((Euc d → ℝ) × (Euc d → ℝ)),
      Real.log 𝓑.card ≤ C * (d + 1) * plog (S.card / α) ^ C ∧
      ∀ c, ∃ be ∈ 𝓑, ∃ u, Estimates S r α c be.1 be.2 u) ∧
    (∃ 𝓑 : Finset ((Euc d → ℝ) × (Euc d → ℝ)),
      Real.log 𝓑.card ≤ C * α⁻¹ ^ 4 * plog (S.card / α) ^ C ∧
      ∀ c, ∃ be ∈ 𝓑, ∃ u, Estimates S r α c be.1 be.2 u) := by
  refine ⟨7000, by norm_num, fun d S r α hr hα0 hα => ?_⟩
  classical
  have hP0 : 0 < plog (S.card / α) := Real.log_pos (by
    have : 0 ≤ (S.card : ℝ) / α := by positivity
    linarith)
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have h0 : Real.log (({(0, 0)} : Finset ((Euc d → ℝ) × (Euc d → ℝ))).card : ℝ) = 0 := by simp
    exact ⟨⟨{(0, 0)}, by rw [h0]; positivity, fun c => ⟨_, Finset.mem_singleton_self _, 0,
      estimates_empty r α c⟩⟩, ⟨{(0, 0)}, by rw [h0]; positivity, fun c =>
      ⟨_, Finset.mem_singleton_self _, 0, estimates_empty r α c⟩⟩⟩
  have hm : 1 ≤ S.card := Finset.card_pos.mpr hS
  obtain ⟨f1, f2, f3, f4, f5⟩ := plog_facts hm hα0 hα
  set P := plog (S.card / α)
  have hPC : P ≤ P ^ (7000 : ℝ) := by
    calc P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
      _ ≤ P ^ (7000 : ℝ) := Real.rpow_le_rpow_of_exponent_le f1 (by norm_num)
  have hα4 : (16 : ℝ) ≤ α⁻¹ ^ 4 := by
    have : 2 < α⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hα0]; linarith
    have := pow_le_pow_left₀ (by norm_num) this.le 4
    norm_num at this; rw [inv_pow]; linarith
  constructor
  ·
    obtain ⟨𝓑, -, hlog, hcorr⟩ := lemma_6_6_gen S (ρ := α ^ 2) (by positivity) (by nlinarith)
    rw [finrank_euclideanSpace_fin] at hlog
    refine ⟨𝓑.image fun b => (b, 0), ?_, fun c => ?_⟩
    · refine (log_nat_mono Finset.card_image_le).trans (hlog.trans ?_)
      have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      have a1 := mul_le_mul_of_nonneg_left f4 (by positivity : (0 : ℝ) ≤ d + 1)
      have a2 : (d + 1 : ℝ) * P ≤ (d + 1) * P ^ (7000 : ℝ) :=
        mul_le_mul_of_nonneg_left hPC (by positivity)
      have a3 : 0 ≤ (d + 1 : ℝ) * P := by positivity
      nlinarith
    · obtain ⟨b, hb, u, hu, hbu⟩ := hcorr c
      refine ⟨(b, 0), Finset.mem_image_of_mem _ hb, u, hu, fun x hx => ?_⟩
      obtain ⟨l1, l2⟩ := hbu x hx
      rw [dist_eq_norm] at l1 l2
      have := mul_nonneg hα0.le (hr x)
      simp only [Pi.zero_apply, add_zero]
      constructor <;> nlinarith
  ·
    obtain ⟨𝓑, hlog, hcorr⟩ := proj_family S hS ⊥ (τ := α ^ 2 / 20) (ρ := α ^ 2 / 2)
      (by positivity) (by positivity) (by nlinarith)
    refine ⟨𝓑, ?_, fun c => ?_⟩
    · have e1 : (α ^ 2 / 20)⁻¹ ^ 2 = 400 * α⁻¹ ^ 4 := by field_simp; ring
      have e2 : 2 / (α ^ 2 / 2) = 4 / α ^ 2 := by field_simp; ring
      rw [e1, e2, finrank_bot] at hlog
      push_cast at hlog
      set A := α⁻¹ ^ 4
      have a1 := mul_le_mul_of_nonneg_left f3 (by positivity : (0 : ℝ) ≤ 1 + 400 * A)
      have a2 := mul_le_mul_of_nonneg_left f5 (by positivity : (0 : ℝ) ≤ 0 + 400 * A + 4)
      have a3 := mul_le_mul_of_nonneg_right hα4 hP0.le
      have a4 := mul_le_mul_of_nonneg_left hPC (by positivity : (0 : ℝ) ≤ A)
      have e3 : (7000 : ℝ) * A * P ^ (7000 : ℝ) = 7000 * (A * P ^ (7000 : ℝ)) := by ring
      rw [e3]
      nlinarith
    · obtain ⟨be, hbe, u, hu, T, hTS, ⟨y, hyT, hy⟩, hest⟩ := hcorr c
      refine ⟨be, hbe, u, hu, fun x hx => ?_⟩
      obtain ⟨l1, l2⟩ := hest x hx
      have hyV : y ∈ genSub ⊥ T := Submodule.mem_sup_right (Submodule.subset_span (by
        exact_mod_cast hyT))
      have hxy : ‖x - y‖ ≤ ‖x - c‖ + ‖c - y‖ := norm_sub_le_norm_sub_add_norm_sub x c y
      have hcy : ‖c - y‖ ≤ ‖x - c‖ := by rw [norm_sub_rev x c]; exact hy x hx
      have hpp : ‖x - (genSub ⊥ T).starProjection x‖ ≤ 2 * ‖x - c‖ :=
        (norm_sub_starProjection_le _ x y hyV).trans (by linarith)
      have h1 := mul_le_mul_of_nonneg_left hpp (by positivity : (0 : ℝ) ≤ α ^ 2 / 4)
      have h2 := mul_nonneg hα0.le (hr x)
      refine ⟨l1, ?_⟩
      nlinarith

theorem lemma_6_4_iii : ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ) (S : Finset (Euc d)) (a : Fin k → Euc d)
    (r : Euc d → ℝ) (α : ℝ), 0 < α → α < 1 / 2 →
    (∀ x ∈ S, ‖x - (Submodule.span ℝ (Set.range a)).starProjection x‖ ≤ r x) →
    ∃ 𝓑 : Finset ((Euc d → ℝ) × (Euc d → ℝ)),
      Real.log 𝓑.card ≤ C * (k + α⁻¹ ^ 2) * plog ((k + 1) * S.card / α) ^ C ∧
      ∀ c, ∃ be ∈ 𝓑, ∃ u, Estimates S r α c be.1 be.2 u := by
  refine ⟨500, by norm_num, fun d k S a r α hα0 hα hr => ?_⟩
  classical
  have hα2 : (4 : ℝ) ≤ α⁻¹ ^ 2 := by
    have : 2 < α⁻¹ := by rw [lt_inv_comm₀ (by norm_num) hα0]; linarith
    nlinarith
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hP0 : 0 < plog ((k + 1) * S.card / α) := Real.log_pos (by
    have : 0 ≤ ((k : ℝ) + 1) * S.card / α := by positivity
    linarith)
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have h0 : Real.log (({(0, 0)} : Finset ((Euc d → ℝ) × (Euc d → ℝ))).card : ℝ) = 0 := by simp
    exact ⟨{(0, 0)}, by rw [h0]; positivity, fun c => ⟨_, Finset.mem_singleton_self _, 0,
      estimates_empty r α c⟩⟩
  have hm : 1 ≤ S.card := Finset.card_pos.mpr hS
  obtain ⟨f1, f2, f3, f4, f5⟩ := plog_facts hm hα0 hα
  set P := plog (S.card / α)
  set P' := plog ((k + 1) * S.card / α)
  have hPP' : P ≤ P' := by
    refine Real.log_le_log (by positivity) ?_
    have : (S.card : ℝ) / α ≤ (k + 1) * S.card / α := by
      rw [mul_div_assoc]; exact le_mul_of_one_le_left (by positivity) (by linarith)
    linarith
  have hPC : P' ≤ P' ^ (500 : ℝ) := by
    calc P' = P' ^ (1 : ℝ) := (Real.rpow_one P').symm
      _ ≤ P' ^ (500 : ℝ) := Real.rpow_le_rpow_of_exponent_le (f1.trans hPP') (by norm_num)
  obtain ⟨𝓑, hlog, hcorr⟩ := proj_family S hS (Submodule.span ℝ (Set.range a)) (τ := α / 5)
    (ρ := α ^ 2) (by positivity) (by positivity) (by nlinarith)
  refine ⟨𝓑, ?_, fun c => ?_⟩
  · have e1 : (α / 5)⁻¹ ^ 2 = 25 * α⁻¹ ^ 2 := by field_simp; ring
    rw [e1] at hlog
    have hV : (Module.finrank ℝ (Submodule.span ℝ (Set.range a)) : ℝ) ≤ k := by
      have := finrank_range_le_card (R := ℝ) (b := a)
      rw [Fintype.card_fin] at this; exact_mod_cast this
    set B := α⁻¹ ^ 2
    have a1 := mul_le_mul_of_nonneg_left f3 (by positivity : (0 : ℝ) ≤ 1 + 25 * B)
    have a2 := mul_le_mul_of_nonneg_left f4 (by positivity : (0 : ℝ) ≤ k + 25 * B + 4)
    have a2' : ((Module.finrank ℝ (Submodule.span ℝ (Set.range a)) : ℝ) + 25 * B + 4) *
        Real.log (2 / α ^ 2) ≤ (k + 25 * B + 4) * Real.log (2 / α ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) (le_trans (by positivity) (Real.log_le_log
        (by norm_num) (show (2 : ℝ) ≤ 2 / α ^ 2 by
          rw [le_div_iff₀ (by positivity)]; nlinarith)))
    have a3 : (k + B) * P ≤ (k + B) * P' := mul_le_mul_of_nonneg_left hPP' (by positivity)
    have a4 : (k + B) * P' ≤ (k + B) * P' ^ (500 : ℝ) :=
      mul_le_mul_of_nonneg_left hPC (by positivity)
    have a5 : 4 * P ≤ B * P := mul_le_mul_of_nonneg_right hα2 (by linarith)
    have a6 : 0 ≤ (k : ℝ) * P := by positivity
    have e3 : (500 : ℝ) * (k + B) * P' ^ (500 : ℝ) = 500 * ((k + B) * P' ^ (500 : ℝ)) := by ring
    rw [e3]
    nlinarith
  · obtain ⟨be, hbe, u, hu, T, hTS, -, hest⟩ := hcorr c
    refine ⟨be, hbe, u, hu, fun x hx => ?_⟩
    obtain ⟨l1, l2⟩ := hest x hx
    set V₀ := Submodule.span ℝ (Set.range a)
    have hmem : V₀.starProjection x ∈ genSub V₀ T :=
      Submodule.mem_sup_left (Submodule.starProjection_apply_mem V₀ x)
    have hpp : ‖x - (genSub V₀ T).starProjection x‖ ≤ r x :=
      (norm_sub_starProjection_le _ x _ hmem).trans (hr x hx)
    have h1 := mul_le_mul_of_nonneg_left hpp (by positivity : (0 : ℝ) ≤ α)
    refine ⟨l1, ?_⟩
    nlinarith

end proj

open Classical in

lemma affine_patterns_card {ιp : Type*} [Fintype ιp] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → (ιp → ℝ) →ᵃ[ℝ] ℝ) :
    ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤
      (2 * (Fintype.card ι + 1)) ^ (Fintype.card ιp + 1) := by
  classical
  set 𝒜 : Finset (Finset ι) :=
    (univ : Finset (Finset ι)).filter fun A => ∃ θ, A = univ.filter (fun i => 0 ≤ F i θ) with h𝒜
  have hinj : ((univ : Finset (ι → Bool)).filter
      (fun β : ι → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F i θ))).card ≤ 𝒜.card := by
    refine Finset.card_le_card_of_injOn (fun β => univ.filter (fun i => β i = true)) ?_ ?_
    · intro β hβ
      obtain ⟨θ, hθ⟩ := (Finset.mem_filter.mp hβ).2
      refine Finset.mem_filter.mpr ⟨mem_univ _, θ, ?_⟩
      ext i; simp [hθ i]
    · intro β _ β' _ h
      funext i
      have := congrArg (fun A : Finset ι => i ∈ A) h
      simp only [mem_filter, mem_univ, true_and, eq_iff_iff] at this
      cases hb : β i <;> cases hb' : β' i <;> simp_all
  have hdim : Module.finrank ℝ (Module.Dual ℝ (ιp → ℝ) × ℝ) = Fintype.card ιp + 1 := by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq, Module.finrank_fintype_fun_eq_card, Module.finrank_self]
  have hvc : 𝒜.vcDim ≤ Fintype.card ιp + 1 := by
    refine Finset.sup_le fun t ht => ?_
    have hsh := Finset.mem_shatterer.mp ht
    by_contra hlt
    push Not at hlt
    let v : t → Module.Dual ℝ (ιp → ℝ) × ℝ := fun i => ((F i).linear, F i 0)
    have hnli : ¬ LinearIndependent ℝ v := by
      intro hli
      have := hli.fintype_card_le_finrank
      rw [hdim, Fintype.card_coe] at this
      omega
    obtain ⟨g, hg, i1, hi1⟩ := Fintype.not_linearIndependent_iff.mp hnli
    obtain ⟨c, hc, i0, hci0⟩ : ∃ c : t → ℝ, ∑ i, c i • v i = 0 ∧ ∃ i0, 0 < c i0 := by
      rcases lt_or_gt_of_ne hi1 with h | h
      · refine ⟨-g, ?_, i1, by simp [h]⟩
        have e : ∑ i, (-g) i • v i = (-1 : ℝ) • ∑ i, g i • v i := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul]; congr 1; simp
        rw [e, hg, smul_zero]
      · exact ⟨g, hg, i1, h⟩
    set t' : Finset ι := t.filter fun i => ∃ h : i ∈ t, c ⟨i, h⟩ < 0
    obtain ⟨u, hu, htu⟩ := hsh (show t' ⊆ t from Finset.filter_subset _ _)
    obtain ⟨θ, rfl⟩ := (Finset.mem_filter.mp hu).2
    have key : ∀ i : t, (0 ≤ F i θ ↔ c i < 0) := by
      intro i
      have h1 := congrArg (fun A : Finset ι => (i : ι) ∈ A) htu
      simp only [t', mem_inter, mem_filter, mem_univ, true_and, eq_iff_iff] at h1
      constructor
      · intro h; obtain ⟨-, _, h'⟩ := h1.mp ⟨i.2, h⟩; exact h'
      · intro h; exact (h1.mpr ⟨i.2, i.2, h⟩).2
    have hnp : ∀ i : t, c i * F i θ ≤ 0 := by
      intro i
      rcases lt_trichotomy (c i) 0 with h | h | h
      · exact mul_nonpos_of_nonpos_of_nonneg h.le ((key i).mpr h)
      · simp [h]
      · have : F i θ < 0 := by
          by_contra h'; push Not at h'; have := (key i).mp h'; linarith
        exact (mul_neg_of_pos_of_neg h this).le
    have hneg0 : c i0 * F i0 θ < 0 := by
      have : F i0 θ < 0 := by
        by_contra h'; push Not at h'; have := (key i0).mp h'; linarith
      exact mul_neg_of_pos_of_neg hci0 this
    have hsum : ∑ i, c i * F i θ = 0 := by
      have h1 := congrArg (fun w : Module.Dual ℝ (ιp → ℝ) × ℝ => w.1 θ + w.2) hc
      simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, LinearMap.coe_sum,
        Finset.sum_apply, LinearMap.smul_apply, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
        LinearMap.zero_apply, add_zero, v] at h1
      rw [← h1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have e : F i θ = (F i).linear θ + F i 0 := by
        simpa using congrFun (AffineMap.decomp (F i)) θ
      rw [e]; ring
    have := Finset.single_le_sum (f := fun i => -(c i * F i θ)) (fun i _ => by
      have := hnp i; show 0 ≤ -(c i * F i θ); linarith) (mem_univ i0)
    simp only [Finset.sum_neg_distrib, hsum, neg_zero] at this
    linarith
  calc _ ≤ 𝒜.card := hinj
    _ ≤ 𝒜.shatterer.card := Finset.card_le_card_shatterer 𝒜
    _ ≤ ∑ k ∈ Iic 𝒜.vcDim, (Fintype.card ι).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Iic (Fintype.card ιp + 1), (Fintype.card ι).choose k :=
        Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ _ := PD83.sum_choose_le _ _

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

lemma affine_cone_sub {ιp J : Type*} [Fintype ιp] [Fintype J] (W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ)) :
    Module.finrank ℝ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} :
      Submodule ℝ (J → ℝ)) ≤ Fintype.card ιp + 1 ∧
    ∀ (θ : ιp → ℝ) (lam : ℝ), lam • W θ ∈
      (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)) := by
  constructor
  · refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ?_ ?_)
    · have := LinearMap.finrank_range_le W.linear
      rwa [Module.finrank_fintype_fun_eq_card] at this
    · exact (finrank_span_le_card ({W 0} : Set (J → ℝ))).trans (by simp)
  · intro θ lam
    have e : W θ = W.linear θ + W 0 := by simpa using congrFun (AffineMap.decomp W) θ
    rw [e, smul_add, ← map_smul]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

lemma piecewise_net {ιp J : Type*} [Fintype ιp] [Fintype J] (w : (ιp → ℝ) → (J → ℝ))
    (𝒦 : Finset ((ιp → ℝ) →ᵃ[ℝ] (J → ℝ))) (h𝒦 : ∀ θ, ∃ W ∈ 𝒦, w θ = W θ)
    {R α : ℝ} (hR : 0 ≤ R) (hα : 0 < α) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ), v = lam • w θ} α 𝒩 ∧
      (𝒩.card : ℝ) ≤ 𝒦.card * (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by
  classical
  have hW : ∀ W : (ιp → ℝ) →ᵃ[ℝ] (J → ℝ), ∃ 𝒩 : Finset (J → ℝ),
      (𝒩.card : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) ∧
      ∀ v ∈ (LinearMap.range W.linear ⊔ Submodule.span ℝ {W 0} : Submodule ℝ (J → ℝ)),
        ∑ s, v s ^ 2 ≤ R ^ 2 → ∃ u ∈ 𝒩, ∑ s, (v s - u s) ^ 2 ≤ α ^ 2 :=
    fun W => subspace_net _ (affine_cone_sub W).1 hR hα
  choose net hnet using hW
  refine ⟨𝒦.biUnion net, ?_, ?_⟩
  · rintro v ⟨hvR, θ, lam, rfl⟩
    obtain ⟨W, hW𝒦, hWθ⟩ := h𝒦 θ
    obtain ⟨u, hu, hd⟩ := (hnet W).2 _ (hWθ ▸ (affine_cone_sub W).2 θ lam) hvR
    exact ⟨u, Finset.mem_biUnion.mpr ⟨W, hW𝒦, hu⟩, hd⟩
  · calc ((𝒦.biUnion net).card : ℝ) ≤ ∑ W ∈ 𝒦, ((net W).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _W ∈ 𝒦, (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) :=
          Finset.sum_le_sum fun W _ => (hnet W).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

def sgnOf (b1 b2 : Bool) : SignType := if b1 then (if b2 then 0 else 1) else -1

lemma sign_eq_sgnOf (t : ℝ) : SignType.sign t = sgnOf (decide (0 ≤ t)) (decide (0 ≤ -t)) := by
  rcases lt_trichotomy t 0 with h | h | h
  · have h1 : ¬ 0 ≤ t := not_le.mpr h
    simp [sgnOf, h1, sign_neg h]
  · simp [sgnOf, h]
  · have h2 : ¬ 0 ≤ -t := by linarith
    simp [sgnOf, h.le, h2, sign_pos h]

lemma clip_eq_cases (a t : ℝ) :
    clip a t = if 0 ≤ t - a then max (-a) a else if 0 ≤ t + a then t else -a := by
  unfold clip
  split_ifs with h1 h2
  · rw [min_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma bound_65 {p M K N H : ℕ} {R α : ℝ} (hα : 0 < α) (hR : 0 ≤ R) (n : ℕ)
    (hn : (n : ℝ) ≤ (2 * (2 * H + 1)) ^ (p + 1) * (2 * (2 * N + 1)) ^ (p + 1) *
      (2 * R * (N + 1) / α + 3) ^ (p + 1)) :
    Real.log n ≤ 9 * (p + 1) * Real.log ((H + M + N + 2) * (K + 1) * (1 + R / α)) := by
  set X : ℝ := H + M + N + 2
  set Q : ℝ := X * (K + 1) * (1 + R / α) with hQ
  have hRα : 0 ≤ R / α := div_nonneg hR hα.le
  have hYZ : 1 ≤ ((K : ℝ) + 1) * (1 + R / α) := by
    have : (1 : ℝ) ≤ K + 1 := by have := (K.cast_nonneg : (0 : ℝ) ≤ K); linarith
    nlinarith
  have hXQ : X ≤ Q := by
    rw [hQ, mul_assoc]; have : 0 ≤ X := by positivity
    nlinarith
  have hX2 : 2 ≤ X := by
    have : (0 : ℝ) ≤ H + M + N := by positivity
    simp only [X]; linarith
  have hQ2 : 2 ≤ Q := hX2.trans hXQ
  have hH : (H : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ M + N := by positivity
    simp only [X]; linarith
  have hN : (N : ℝ) + 1 ≤ X := by
    have : (0 : ℝ) ≤ H + M := by positivity
    simp only [X]; linarith
  have h1 : 2 * (2 * (H : ℝ) + 1) ≤ 4 * Q := by linarith
  have h2 : 2 * (2 * (N : ℝ) + 1) ≤ 4 * Q := by linarith
  have h3 : 2 * R * (N + 1) / α + 3 ≤ 4 * Q := by
    have e : 2 * R * (N + 1) / α = 2 * (N + 1) * (R / α) := by ring
    have a1 : (N + 1 : ℝ) * (1 + R / α) ≤ X * ((K + 1) * (1 + R / α)) :=
      mul_le_mul hN (by have : (0 : ℝ) ≤ K := K.cast_nonneg; nlinarith) (by linarith) (by positivity)
    have a2 : 0 ≤ (N : ℝ) * (R / α) := by positivity
    rw [e, hQ, mul_assoc]; nlinarith
  have hc : (n : ℝ) ≤ (4 * Q) ^ (3 * (p + 1)) := by
    have b1 : (0 : ℝ) ≤ 2 * (2 * H + 1) := by positivity
    have b2 : (0 : ℝ) ≤ 2 * (2 * N + 1) := by positivity
    have b3 : (0 : ℝ) ≤ 2 * R * (N + 1) / α + 3 := by positivity
    calc (n : ℝ) ≤ _ := hn
      _ = (2 * (2 * H + 1) * (2 * (2 * N + 1)) * (2 * R * (N + 1) / α + 3)) ^ (p + 1) := by
          rw [mul_pow (2 * (2 * (H : ℝ) + 1) * (2 * (2 * N + 1))), mul_pow (2 * (2 * (H : ℝ) + 1))]
      _ ≤ (4 * Q * (4 * Q) * (4 * Q)) ^ (p + 1) :=
          pow_le_pow_left₀ (by positivity)
            (mul_le_mul (mul_le_mul h1 h2 b2 (by linarith)) h3 b3 (by positivity)) _
      _ = (4 * Q) ^ (3 * (p + 1)) := by rw [pow_mul]; ring
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log Q := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]
    have := Real.log_le_log (by norm_num) hQ2
    linarith
  have hp : (0 : ℝ) ≤ p + 1 := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, Nat.cast_zero, Real.log_zero]; positivity
  · have := Real.log_le_log (by exact_mod_cast hpos) hc
    rw [Real.log_pow, Real.log_mul (by norm_num) (by linarith)] at this
    push_cast at this
    nlinarith

theorem lemma_6_5_gen {ιp ιM ιK ιH J : Type*} [Fintype ιp] [Fintype ιM] [Fintype ιK]
    [Fintype ιH] [Fintype J]
    (g : ιM → ιK → (ιp → ℝ) →ᵃ[ℝ] ℝ) (tests : ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ)
    (sel : (ιH → SignType) → ιM → ιK) (Λ : (ιM → ℝ) →ₗ[ℝ] (J → ℝ))
    (cap : Option (J → ℝ)) (R α : ℝ) (hα : 0 < α) (hR : 0 ≤ R) :
    ∃ 𝒩 : Finset (J → ℝ),
      IsNet {v | ∑ s, v s ^ 2 ≤ R ^ 2 ∧ ∃ (θ : ιp → ℝ) (lam : ℝ),
          v = lam • (fun s => match cap with
            | none => Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x) θ) s
            | some a => clip (a s) (Λ (fun x => g x (sel (fun h => SignType.sign (tests h θ)) x)
                θ) s))} α 𝒩 ∧
      Real.log 𝒩.card ≤ 9 * (Fintype.card ιp + 1) * Real.log ((Fintype.card ιH +
        Fintype.card ιM + Fintype.card J + 2) * (Fintype.card ιK + 1) * (1 + R / α)) := by
  classical
  let F1 : Bool × ιH → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun bh =>
    if bh.1 then tests bh.2 else -tests bh.2
  let P1 := (univ : Finset (Bool × ιH → Bool)).filter
    (fun β : Bool × ιH → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F1 i θ))
  have hP1 : (P1.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
    have := affine_patterns_card F1
    have hc : Fintype.card (Bool × ιH) = 2 * Fintype.card ιH := by simp [Fintype.card_prod]
    rw [hc] at this
    exact_mod_cast this
  let β1 : (ιp → ℝ) → (Bool × ιH → Bool) := fun θ i => decide (0 ≤ F1 i θ)
  have hβ1 : ∀ θ, β1 θ ∈ P1 := fun θ =>
    Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩
  let σOf : (Bool × ιH → Bool) → ιH → SignType := fun β h =>
    sgnOf (β (true, h)) (β (false, h))
  have hσ : ∀ θ, σOf (β1 θ) = fun h => SignType.sign (tests h θ) := by
    intro θ; funext h
    simp [σOf, β1, F1, sign_eq_sgnOf]
  let ψ : (ιH → SignType) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) := fun σ =>
    (Λ.toAffineMap).comp (AffineMap.pi fun x => g x (sel σ x))
  have hψ : ∀ σ θ, ψ σ θ = Λ (fun x => g x (sel σ x) θ) := fun _ _ => rfl
  have hA2 : (1 : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) :=
    one_le_pow₀ (by have := ((Fintype.card J).cast_nonneg : (0 : ℝ) ≤ Fintype.card J); linarith)
  have hA3 : (0 : ℝ) ≤ (2 * R * (Fintype.card J + 1) / α + 3) ^ (Fintype.card ιp + 1) := by positivity
  cases cap with
  | none =>
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ => ψ (σOf (β1 θ)) θ)
      (P1.image fun β => ψ (σOf β)) (fun θ => ⟨_, Finset.mem_image_of_mem _ (hβ1 θ), rfl⟩) hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have : ((P1.image fun β => ψ (σOf β)).card : ℝ) ≤ P1.card := by
        exact_mod_cast Finset.card_image_le
      have h0 : (0 : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (this.trans hP1) hA3
      have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h0 hA2) hA3
      linarith
  | some a =>
    let coord : J → (J → ℝ) →ᵃ[ℝ] ℝ := fun s => (LinearMap.proj s).toAffineMap
    let F2 : (ιH → SignType) → Bool × J → (ιp → ℝ) →ᵃ[ℝ] ℝ := fun σ bs =>
      if bs.1 then (coord bs.2).comp (ψ σ) - AffineMap.const ℝ (ιp → ℝ) (a bs.2)
      else (coord bs.2).comp (ψ σ) + AffineMap.const ℝ (ιp → ℝ) (a bs.2)
    let P2 := fun σ => (univ : Finset (Bool × J → Bool)).filter
      (fun β : Bool × J → Bool => ∃ θ, ∀ i, β i = decide (0 ≤ F2 σ i θ))
    have hP2 : ∀ σ, ((P2 σ).card : ℝ) ≤ (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
      intro σ
      have := affine_patterns_card (F2 σ)
      have hc : Fintype.card (Bool × J) = 2 * Fintype.card J := by simp [Fintype.card_prod]
      rw [hc] at this
      exact_mod_cast this
    let Wc : (ιH → SignType) → (Bool × J → Bool) → (ιp → ℝ) →ᵃ[ℝ] (J → ℝ) :=
      fun σ β => AffineMap.pi fun s =>
        if β (true, s) then AffineMap.const ℝ (ιp → ℝ) (max (-a s) (a s))
        else if β (false, s) then (coord s).comp (ψ σ)
        else AffineMap.const ℝ (ιp → ℝ) (-a s)
    let 𝒦 := P1.biUnion fun β => (P2 (σOf β)).image (Wc (σOf β))
    have h𝒦 : ∀ θ, ∃ W ∈ 𝒦, (fun s => clip (a s) (ψ (σOf (β1 θ)) θ s)) = W θ := by
      intro θ
      set σ := σOf (β1 θ)
      let β2 : Bool × J → Bool := fun i => decide (0 ≤ F2 σ i θ)
      refine ⟨Wc σ β2, Finset.mem_biUnion.mpr ⟨β1 θ, hβ1 θ, Finset.mem_image_of_mem _
        (Finset.mem_filter.mpr ⟨mem_univ _, θ, fun _ => rfl⟩)⟩, ?_⟩
      funext s
      rw [clip_eq_cases]
      simp [Wc, β2, F2, coord]
      split_ifs <;> rfl
    obtain ⟨𝒩, hnet, hcard⟩ := piecewise_net (fun θ s => clip (a s) (ψ (σOf (β1 θ)) θ s))
      𝒦 h𝒦 hR hα
    refine ⟨𝒩, fun v hv => hnet v ?_, ?_⟩
    · obtain ⟨h1, θ, lam, rfl⟩ := hv
      refine ⟨h1, θ, lam, ?_⟩
      rw [hσ θ]; rfl
    · refine bound_65 hα hR _ (hcard.trans ?_)
      have hK : (𝒦.card : ℝ) ≤ (2 * (2 * (Fintype.card ιH : ℝ) + 1)) ^ (Fintype.card ιp + 1) * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by
        calc (𝒦.card : ℝ) ≤ ∑ β ∈ P1, (((P2 (σOf β)).image (Wc (σOf β))).card : ℝ) := by
              exact_mod_cast Finset.card_biUnion_le
          _ ≤ ∑ _β ∈ P1, ((2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) : ℝ) := Finset.sum_le_sum fun β _ =>
              (Nat.cast_le.mpr Finset.card_image_le).trans (hP2 _)
          _ = P1.card * (2 * (2 * (Fintype.card J : ℝ) + 1)) ^ (Fintype.card ιp + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hP1 (by positivity)
      exact mul_le_mul_of_nonneg_right hK hA3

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
  (A.dec s.1).choose_spec.choose_spec.choose_spec.2.1 _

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

lemma pair_support (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support ⊆ (A.part s.1).support :=
  (Finsupp.support_smul).trans (A.pair_balanced T ω s).supp_sub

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

lemma clip_sub_le {a t N : ℝ} (hN : |N| ≤ a) :
    |clip a t - N| ≤ |t - N| ∧ |clip a t - N| ≤ 2 * a := by
  obtain ⟨h1, h2⟩ := abs_le.mp hN
  unfold clip
  constructor
  · rcases le_total a t with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_right h]
      rcases le_total (-a) t with h' | h'
      · rw [max_eq_right h']
      · rw [max_eq_left h']
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  · rw [abs_le]; constructor
    · have := le_max_left (-a) (min a t); linarith
    · have := max_le (by linarith : -a ≤ a) (min_le_left a t); linarith

lemma sq_le_of_two_bounds {E u w A : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hA : |E| ≤ A)
    (huw : |E| ≤ u + w) : E ^ 2 ≤ 2 * u ^ 2 + 2 * A * w := by
  have hA0 : 0 ≤ A := (abs_nonneg E).trans hA
  rw [← sq_abs]
  set e := |E|
  have he : 0 ≤ e := abs_nonneg E
  rcases le_total w A with h | h
  ·
    nlinarith [mul_le_mul huw huw he (by positivity), sq_nonneg (u - w),
      mul_le_mul_of_nonneg_left h hw]
  ·
    nlinarith [mul_le_mul hA hA he hA0, mul_le_mul_of_nonneg_left h hA0]

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

theorem lemma_6_3_metric {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X}
    {αref : ℝ} (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (cs : Fin k → X)
    (β : Fin k → ℝ) (dhat : X → Fin k → ℝ) (α : ℝ) (hα0 : 0 < α) (hα : α < 1 / 2)
    (hT : 1 ≤ T)
    (hd : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → ∀ i,
      0 ≤ dhat x i - dist x (cs i) ∧
        dhat x i - dist x (cs i) ≤ α * dist x (A.refc x) + α ^ 2 * dist x (cs i)) :
    ∑ s, (clip (2 * A.Φtot / T) (wsum (A.pair T ω s) (dualF dhat β) -
          wsum (A.pair T ω' s) (dualF dhat β)) /
        Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 cs) β) +
          wsum (A.sample T ω') (assignL (powCost 1 cs) β)) / T) -
        A.errVec T 1 ω ω' (powCost 1 cs) β s) ^ 2 ≤ 12 * α ^ 2 ∧
    ∑ s, (clip (2 * A.Φtot / T) (wsum (A.pair T ω s) (dualF dhat β) -
          wsum (A.pair T ω' s) (dualF dhat β)) /
        Real.sqrt (A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 cs) β) +
          wsum (A.sample T ω') (assignL (powCost 1 cs) β)) / T)) ^ 2 ≤ 12 := by
  set D := powCost 1 cs
  set F := dualF D β
  set Fh := dualF dhat β
  set ℓ := assignL D β
  set S := A.sample T ω
  set S' := A.sample T ω'
  set a : ℝ := 2 * A.Φtot / T
  set Den : ℝ := A.Φtot * (A.Φtot + wsum S ℓ + wsum S' ℓ) / T
  have hT0 : 0 < T := by linarith
  have hDnn : ∀ x i, 0 ≤ D x i := fun x i => by simp only [D, powCost, pow_one]; exact dist_nonneg
  have hℓ : ∀ x, 0 ≤ ℓ x := assignL_nonneg hDnn β

  have hpt : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) →
      0 ≤ Fh x - F x ∧ Fh x - F x ≤ α * dist x (A.refc x) + α ^ 2 * ℓ x := by
    intro x hx
    constructor
    · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
        fun i => dhat x i + β i
      have h1 : Fh x = dhat x i + β i := hi
      have h2 : F x ≤ D x i + β i := dualF_le D β x i
      have h3 := (hd x hx i).1
      simp only [D, powCost, pow_one] at h2
      linarith
    · obtain ⟨i, hi, hℓi⟩ := exists_assignL D β x
      have h1 : Fh x ≤ dhat x i + β i := dualF_le dhat β x i
      have h2 : D x i + β i = F x := mem_tight.mp hi
      have h3 := (hd x hx i).2
      have h4 : ℓ x = D x i := hℓi
      simp only [D, powCost, pow_one] at h2 h4
      rw [h4]; linarith
  rcases isEmpty_or_nonempty (A.Pairs T) with hE | hne
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]; constructor <;> positivity
  obtain ⟨s0⟩ := hne
  have hΦt := A.Φtot_pos_of s0.1
  have hret : 0 ≤ wsum A.retained ℓ := wsum_nonneg A.retained_nonneg fun x _ => hℓ x
  have e1 := A.sum_pair_wsum T ω ℓ
  have e2 := A.sum_pair_wsum T ω' ℓ
  have hP1 : 0 ≤ ∑ s, wsum (A.pair T ω s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x
  have hP2 : 0 ≤ ∑ s, wsum (A.pair T ω' s) ℓ :=
    Finset.sum_nonneg fun s _ => wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x
  have hSℓ : 0 ≤ wsum S ℓ := by linarith
  have hSℓ' : 0 ≤ wsum S' ℓ := by linarith
  have hDen : 0 < Den := by positivity
  set cs' : A.Pairs T → ℝ := fun s => A.Φ s.1 / A.m T s.1
  set ls : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) ℓ + wsum (A.pair T ω' s) ℓ
  set N : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) F - wsum (A.pair T ω' s) F
  set Nh : A.Pairs T → ℝ := fun s => wsum (A.pair T ω s) Fh - wsum (A.pair T ω' s) Fh
  have hc0 : ∀ s, 0 ≤ cs' s := fun s => (div_pos (A.Φ_pos s.1) (A.m_pos T s)).le
  have hcT : ∀ s, cs' s ≤ A.Φtot / T := fun s => A.cost_div_m_le T hT0 s.1 (A.m_pos T s)
  have hls : ∀ s, 0 ≤ ls s := fun s =>
    add_nonneg (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
      (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
  have hsumc : ∑ s, cs' s ≤ A.Φtot := A.sum_cost_div_m_le T
  have hsuml : ∑ s, ls s = wsum S ℓ + wsum S' ℓ - 2 * wsum A.retained ℓ := by
    simp only [ls]; rw [Finset.sum_add_distrib, e1, e2]; ring

  have hN : ∀ s, |N s| ≤ 2 * cs' s := by
    intro s
    have h := pair_diff_le (A.pair_nonneg T ω s) (A.pair_nonneg T ω' s)
      (by rw [A.pair_mass, A.pair_mass]) F (dualF_lipschitz cs β) (A.center s.1)
    have c1 := A.pair_cost T ω s
    have c2 := A.pair_cost T ω' s
    simp only [pow_one] at c1 c2
    rw [c1, c2] at h
    simp only [cs']; linarith

  have side : ∀ (w : A.Ω T) s, (∀ x ∈ (A.pair T w s).support,
      ∃ s', x ∈ (A.pair T ω s').support ∨ x ∈ (A.pair T ω' s').support) →
      0 ≤ wsum (A.pair T w s) (fun x => Fh x - F x) ∧
        wsum (A.pair T w s) (fun x => Fh x - F x) ≤
          α * cs' s + α ^ 2 * wsum (A.pair T w s) ℓ := by
    intro w s hw
    constructor
    · exact wsum_nonneg (A.pair_nonneg T w s) fun x hx => (hpt x (hw x hx)).1
    · have c1 := A.pair_cost T w s
      simp only [pow_one] at c1
      calc wsum (A.pair T w s) (fun x => Fh x - F x)
          ≤ wsum (A.pair T w s) (fun x => α * dist x (A.center s.1) + α ^ 2 * ℓ x) := by
            refine wsum_mono (A.pair_nonneg T w s) fun x hx => ?_
            have := (hpt x (hw x hx)).2
            rwa [A.refc_spec s.1 x (A.pair_support T w s hx)] at this
        _ = α * cs' s + α ^ 2 * wsum (A.pair T w s) ℓ := by rw [wsum_lin, c1]
  have hNh : ∀ s, |Nh s - N s| ≤ α * cs' s + α ^ 2 * ls s := by
    intro s
    have s1 := side ω s fun x hx => ⟨s, Or.inl hx⟩
    have s2 := side ω' s fun x hx => ⟨s, Or.inr hx⟩
    have e : Nh s - N s = wsum (A.pair T ω s) (fun x => Fh x - F x) -
        wsum (A.pair T ω' s) (fun x => Fh x - F x) := by
      simp only [Nh, N, wsum_fsub]; ring
    rw [e, abs_le]; simp only [ls]
    have l1 : 0 ≤ α ^ 2 * wsum (A.pair T ω s) ℓ :=
      mul_nonneg (sq_nonneg α) (wsum_nonneg (A.pair_nonneg T ω s) fun x _ => hℓ x)
    have l2 : 0 ≤ α ^ 2 * wsum (A.pair T ω' s) ℓ :=
      mul_nonneg (sq_nonneg α) (wsum_nonneg (A.pair_nonneg T ω' s) fun x _ => hℓ x)
    have l3 : 0 ≤ α * cs' s := mul_nonneg hα0.le (hc0 s)
    constructor <;> nlinarith

  have hEs : ∀ s, (clip a (Nh s) - N s) ^ 2 ≤ 8 * α ^ 2 * (A.Φtot / T) * (cs' s + ls s) := by
    intro s
    have hNa : |N s| ≤ a := (hN s).trans (by simp only [a]; have := hcT s; rw [mul_div_assoc]; linarith)
    obtain ⟨c1, c2⟩ := clip_sub_le (t := Nh s) hNa
    have hb := sq_le_of_two_bounds (mul_nonneg hα0.le (hc0 s)) (mul_nonneg (sq_nonneg α) (hls s))
      c2 (c1.trans (hNh s))
    have hcc : cs' s * cs' s ≤ A.Φtot / T * cs' s := mul_le_mul_of_nonneg_right (hcT s) (hc0 s)
    have hα2 : 0 ≤ α ^ 2 := sq_nonneg α
    have : 2 * (α * cs' s) ^ 2 ≤ 2 * α ^ 2 * (A.Φtot / T) * cs' s := by
      nlinarith [mul_le_mul_of_nonneg_left hcc hα2]
    have : 2 * (2 * a) * (α ^ 2 * ls s) = 8 * α ^ 2 * (A.Φtot / T) * ls s := by
      simp only [a]; ring
    have : 0 ≤ α ^ 2 * (A.Φtot / T) * cs' s := by have := hc0 s; positivity
    nlinarith
  have hNs : ∀ s, N s ^ 2 ≤ 4 * (A.Φtot / T) * cs' s := by
    intro s
    have h1 : N s ^ 2 ≤ (2 * cs' s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hN s) 2
    have := mul_le_mul_of_nonneg_right (hcT s) (hc0 s)
    nlinarith
  have hsumE : ∑ s, (clip a (Nh s) - N s) ^ 2 ≤ 8 * α ^ 2 * Den := by
    calc ∑ s, (clip a (Nh s) - N s) ^ 2 ≤ ∑ s, 8 * α ^ 2 * (A.Φtot / T) * (cs' s + ls s) :=
          Finset.sum_le_sum fun s _ => hEs s
      _ = 8 * α ^ 2 * (A.Φtot / T) * (∑ s, cs' s + ∑ s, ls s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ 8 * α ^ 2 * (A.Φtot / T) * (A.Φtot + wsum S ℓ + wsum S' ℓ) := by
          refine mul_le_mul_of_nonneg_left (by rw [hsuml]; linarith) (by positivity)
      _ = 8 * α ^ 2 * Den := by simp only [Den]; ring
  have hsumN : ∑ s, N s ^ 2 ≤ 4 * Den := by
    calc ∑ s, N s ^ 2 ≤ ∑ s, 4 * (A.Φtot / T) * cs' s := Finset.sum_le_sum fun s _ => hNs s
      _ = 4 * (A.Φtot / T) * ∑ s, cs' s := by rw [Finset.mul_sum]
      _ ≤ 4 * (A.Φtot / T) * (A.Φtot + wsum S ℓ + wsum S' ℓ) := by gcongr; linarith
      _ = 4 * Den := by simp only [Den]; ring

  have hv : ∀ s, A.errVec T 1 ω ω' D β s = N s / Real.sqrt Den := by
    intro s; simp only [RefClustering.errVec, one_pow, mul_one]; rfl
  have hsq : ∀ y : ℝ, (y / Real.sqrt Den) ^ 2 = y ^ 2 / Den := fun y => by
    rw [div_pow, Real.sq_sqrt hDen.le]
  have hdiff : ∑ s, (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 =
      (∑ s, (clip a (Nh s) - N s) ^ 2) / Den := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv, div_sub_div_same, hsq]
  have hfirst : ∑ s, (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 ≤
      8 * α ^ 2 := by
    rw [hdiff, div_le_iff₀ hDen]; exact hsumE
  have hvnorm : ∑ s, (A.errVec T 1 ω ω' D β s) ^ 2 ≤ 4 := by
    simp only [hv, hsq]
    rw [← Finset.sum_div, div_le_iff₀ hDen]; exact hsumN
  refine ⟨hfirst.trans (by nlinarith [sq_nonneg α]), ?_⟩
  calc ∑ s, (clip a (Nh s) / Real.sqrt Den) ^ 2
      ≤ ∑ s, (2 * (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 +
          2 * (A.errVec T 1 ω ω' D β s) ^ 2) := by
        refine Finset.sum_le_sum fun s _ => ?_
        nlinarith [sq_nonneg (clip a (Nh s) / Real.sqrt Den - 2 * A.errVec T 1 ω ω' D β s)]
    _ = 2 * ∑ s, (clip a (Nh s) / Real.sqrt Den - A.errVec T 1 ω ω' D β s) ^ 2 +
          2 * ∑ s, (A.errVec T 1 ω ω' D β s) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 2 * (8 * α ^ 2) + 2 * 4 := by gcongr
    _ ≤ 12 := by nlinarith

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma pair_support_card (T : ℝ) (ω : A.Ω T) (s : A.Pairs T) :
    (A.pair T ω s).support.card ≤ 2 :=
  (Finset.card_le_card Finsupp.support_smul).trans (A.pair_balanced T ω s).card_le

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

noncomputable def pairPts (T : ℝ) (ω ω' : A.Ω T) : Finset X := by
  classical exact univ.biUnion fun s : A.Pairs T => (A.pair T ω s).support ∪ (A.pair T ω' s).support

lemma mem_pairPts (T : ℝ) (ω ω' : A.Ω T) (x : X)
    (hx : ∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) :
    x ∈ A.pairPts T ω ω' := by
  classical
  obtain ⟨s, hs⟩ := hx
  unfold pairPts
  exact Finset.mem_biUnion.mpr ⟨s, mem_univ _, Finset.mem_union.mpr hs⟩

lemma pairPts_card (T : ℝ) (ω ω' : A.Ω T) (hT : 0 ≤ T) :
    ((A.pairPts T ω ω').card : ℝ) ≤ 4 * (T + k) := by
  classical
  have h1 : (A.pairPts T ω ω').card ≤ ∑ s : A.Pairs T,
      ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card := by
    unfold pairPts; exact Finset.card_biUnion_le
  have h2 : ∀ s : A.Pairs T, ((A.pair T ω s).support ∪ (A.pair T ω' s).support).card ≤ 4 :=
    fun s => (Finset.card_union_le _ _).trans (by
      have := A.pair_support_card T ω s; have := A.pair_support_card T ω' s; omega)
  have h3 : (A.pairPts T ω ω').card ≤ 4 * Fintype.card (A.Pairs T) := by
    refine h1.trans ?_
    calc _ ≤ ∑ _s : A.Pairs T, 4 := Finset.sum_le_sum fun s _ => h2 s
      _ = 4 * Fintype.card (A.Pairs T) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have h4 := A.card_pairs_le T hT
  have : ((A.pairPts T ω ω').card : ℝ) ≤ 4 * Fintype.card (A.Pairs T) := by exact_mod_cast h3
  linarith
end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

noncomputable def gAff (bval eval : Fin k → ιM → ℝ) (x : ιM) (j : Fin k × Bool) :
    (Fin k ⊕ Fin k → ℝ) →ᵃ[ℝ] ℝ :=
  if j.2 then (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ⊕ Fin k => ℝ) (Sum.inr j.1)).toAffineMap +
      AffineMap.const ℝ _ (bval j.1 x + eval j.1 x)
  else (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ⊕ Fin k => ℝ) (Sum.inl j.1) +
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin k ⊕ Fin k => ℝ) (Sum.inr j.1)).toAffineMap +
      AffineMap.const ℝ _ (eval j.1 x)

lemma gAff_apply (bval eval : Fin k → ιM → ℝ) (x : ιM) (j : Fin k × Bool)
    (θ : Fin k ⊕ Fin k → ℝ) :
    gAff bval eval x j θ = if j.2 then θ (Sum.inr j.1) + (bval j.1 x + eval j.1 x)
      else θ (Sum.inl j.1) + θ (Sum.inr j.1) + eval j.1 x := by
  unfold gAff; split_ifs <;> simp

noncomputable def tests (bval eval : Fin k → ιM → ℝ)
    (h : ιM × (Fin k × Bool) × (Fin k × Bool)) : (Fin k ⊕ Fin k → ℝ) →ᵃ[ℝ] ℝ :=
  gAff bval eval h.1 h.2.1 - gAff bval eval h.1 h.2.2

def cand (σ : ιM × (Fin k × Bool) × (Fin k × Bool) → SignType) (x : ιM) (i : Fin k) :
    Fin k × Bool := (i, decide (σ (x, (i, true), (i, false)) ≠ -1))

open Classical in

noncomputable def sel [NeZero k] (σ : ιM × (Fin k × Bool) × (Fin k × Bool) → SignType)
    (x : ιM) : Fin k × Bool :=
  cand σ x (if h : ∃ i0, ∀ i, σ (x, cand σ x i, cand σ x i0) ≠ -1 then h.choose else 0)

lemma sign_ne_neg_one {t : ℝ} : SignType.sign t ≠ -1 ↔ 0 ≤ t := by
  rw [Ne, sign_eq_neg_one_iff, not_lt]

lemma cand_val (bval eval : Fin k → ιM → ℝ) (θ : Fin k ⊕ Fin k → ℝ) (x : ιM) (i : Fin k) :
    gAff bval eval x (cand (fun h => SignType.sign (tests bval eval h θ)) x i) θ =
      max (θ (Sum.inl i)) (bval i x) + θ (Sum.inr i) + eval i x := by
  have e1 : gAff bval eval x (i, true) θ = θ (Sum.inr i) + (bval i x + eval i x) := by
    rw [gAff_apply]; rfl
  have e2 : gAff bval eval x (i, false) θ = θ (Sum.inl i) + θ (Sum.inr i) + eval i x := by
    rw [gAff_apply]; rfl
  have hs : SignType.sign (tests bval eval (x, (i, true), (i, false)) θ) ≠ -1 ↔
      θ (Sum.inl i) ≤ bval i x := by
    rw [sign_ne_neg_one]
    simp only [tests, AffineMap.coe_sub, Pi.sub_apply, e1, e2]
    constructor <;> intro h <;> linarith
  unfold cand
  by_cases h : θ (Sum.inl i) ≤ bval i x
  · rw [decide_eq_true (hs.mpr h), e1, max_eq_right h]; ring
  · rw [decide_eq_false (mt hs.mp h), e2, max_eq_left (le_of_not_ge h)]

lemma sel_val [NeZero k] (bval eval : Fin k → ιM → ℝ) (θ : Fin k ⊕ Fin k → ℝ) (x : ιM) :
    gAff bval eval x (sel (fun h => SignType.sign (tests bval eval h θ)) x) θ =
      univ.inf' univ_nonempty fun i =>
        max (θ (Sum.inl i)) (bval i x) + θ (Sum.inr i) + eval i x := by
  classical
  set σ := fun h => SignType.sign (tests bval eval h θ)
  set mv := fun i => max (θ (Sum.inl i)) (bval i x) + θ (Sum.inr i) + eval i x
  have key : ∀ i i0, σ (x, cand σ x i, cand σ x i0) ≠ -1 ↔ mv i0 ≤ mv i := by
    intro i i0
    have := cand_val bval eval θ x i
    have h0 := cand_val bval eval θ x i0
    simp only [σ, tests, AffineMap.coe_sub, Pi.sub_apply, sign_ne_neg_one] at this h0 ⊢
    rw [this, h0, sub_nonneg]
  have hex : ∃ i0, ∀ i, σ (x, cand σ x i, cand σ x i0) ≠ -1 := by
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ mv univ_nonempty
    exact ⟨i0, fun i => (key i i0).mpr (hi0 i (mem_univ i))⟩
  unfold sel
  rw [dif_pos hex, cand_val]
  have hc := hex.choose_spec
  refine le_antisymm (Finset.le_inf' _ _ fun i _ => (key i _).mp (hc i)) (Finset.inf'_le _ (mem_univ _))

end L72

set_option maxHeartbeats 1000000 in

theorem cover_of_estimates {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X}
    {αref : ℝ} (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ) (hT : 1 ≤ T)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (𝓑 : Finset ((X → ℝ) × (X → ℝ)))
    (h𝓑 : ∀ c : X, ∃ be ∈ 𝓑, ∃ u : ℝ, 0 ≤ u ∧ ∀ x ∈ A.pairPts T ω ω',
      0 ≤ max u (be.1 x) + be.2 x - dist x c ∧
        max u (be.1 x) + be.2 x - dist x c ≤ α / 8 * dist x (A.refc x) + (α / 8) ^ 2 * dist x c) :
    ∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
      Real.log 𝒩.card ≤ k * Real.log 𝓑.card + 9 * (2 * k + 1) * Real.log (594 * k ^ 3 * (T + k) / α) := by
  classical
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  set S : Finset X := A.pairPts T ω ω' with hS
  have hmemS : ∀ x, (∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support) → x ∈ S :=
    A.mem_pairPts T ω ω'
  have hSω : ∀ s, (A.pair T ω s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inl hx⟩
  have hSω' : ∀ s, (A.pair T ω' s).support ⊆ S := fun s x hx => hmemS x ⟨s, Or.inr hx⟩
  have hPcard := A.card_pairs_le T (by linarith)
  have hScard : (S.card : ℝ) ≤ 4 * (T + k) := A.pairPts_card T ω ω' (by linarith)
  set a : ℝ := 2 * A.Φtot / T with ha
  let Λ : ({x // x ∈ S} → ℝ) →ₗ[ℝ] (A.Pairs T → ℝ) :=
    Matrix.mulVecLin (fun s (x : {x // x ∈ S}) => A.pair T ω s x - A.pair T ω' s x)
  have hΛ : ∀ (f : X → ℝ) s, Λ (fun x => f x) s =
      wsum (A.pair T ω s) f - wsum (A.pair T ω' s) f := by
    intro f s
    rw [wsum_eq_sum_of_subset _ f (hSω s), wsum_eq_sum_of_subset _ f (hSω' s),
      ← Finset.sum_sub_distrib]
    simp only [Λ, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun x _ => by ring
  let bval : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1.1 x
  let eval : (Fin k → 𝓑) → Fin k → {x // x ∈ S} → ℝ := fun bv i x => (bv i).1.2 x
  choose 𝒩b h𝒩b using fun bv : Fin k → 𝓑 =>
    lemma_6_5_gen (L72.gAff (bval bv) (eval bv)) (L72.tests (bval bv) (eval bv)) L72.sel Λ
      (some fun _ => a) 4 (α / 2) (by positivity) (by norm_num)
  refine ⟨univ.biUnion 𝒩b, ?_, ?_⟩
  · rintro v ⟨C, β, rfl⟩
    choose bsel hbsel usel husel using fun i => h𝓑 (C i)
    let bv : Fin k → 𝓑 := fun i => ⟨bsel i, hbsel i⟩
    let dhat : X → Fin k → ℝ := fun x i => max (usel i) ((bsel i).1 x) + (bsel i).2 x
    have h63 := lemma_6_3_metric A T ω ω' C β dhat (α / 8) (by positivity) (by linarith) hT
      (fun x hx i => (husel i).2 x (hmemS x hx))
    set Den : ℝ := A.Φtot * (A.Φtot + wsum (A.sample T ω) (assignL (powCost 1 C) β) +
          wsum (A.sample T ω') (assignL (powCost 1 C) β)) / T with hDen
    let vt : A.Pairs T → ℝ := fun s => clip a (wsum (A.pair T ω s) (dualF dhat β) -
      wsum (A.pair T ω' s) (dualF dhat β)) / Real.sqrt Den
    have h63a : ∑ s, (vt s - A.errVec T 1 ω ω' (powCost 1 C) β s) ^ 2 ≤ 12 * (α / 8) ^ 2 :=
      h63.1
    have h63b : ∑ s, vt s ^ 2 ≤ 12 := h63.2
    have hsel : ∀ θ : Fin k ⊕ Fin k → ℝ, θ = Sum.elim usel β →
        (fun x : {x // x ∈ S} => L72.gAff (bval bv) (eval bv) x
          (L72.sel (fun h => SignType.sign (L72.tests (bval bv) (eval bv) h θ)) x) θ) =
        fun x : {x // x ∈ S} => dualF dhat β x := by
      rintro θ rfl
      funext x
      rw [L72.sel_val]
      simp only [dualF, dhat, bval, eval, bv, Sum.elim_inl, Sum.elim_inr]
      congr 1; funext i; ring
    obtain ⟨u, hu, hvu⟩ := (h𝒩b bv).1 vt ⟨by linarith, Sum.elim usel β, (Real.sqrt Den)⁻¹, by
      funext s
      show vt s = (Real.sqrt Den)⁻¹ * clip a (Λ (fun x => L72.gAff (bval bv) (eval bv) x
          (L72.sel (fun h => SignType.sign (L72.tests (bval bv) (eval bv) h (Sum.elim usel β))) x)
            (Sum.elim usel β)) s)
      rw [hsel _ rfl, hΛ (dualF dhat β) s]
      exact div_eq_inv_mul _ _⟩
    refine ⟨u, Finset.mem_biUnion.mpr ⟨bv, mem_univ _, hu⟩, ?_⟩
    set w := A.errVec T 1 ω ω' (powCost 1 C) β
    calc ∑ s, (w s - u s) ^ 2 ≤ ∑ s, (2 * (vt s - w s) ^ 2 + 2 * (vt s - u s) ^ 2) :=
          Finset.sum_le_sum fun s _ => by nlinarith [sq_nonneg ((vt s - u s) + (vt s - w s))]
      _ = 2 * ∑ s, (vt s - w s) ^ 2 + 2 * ∑ s, (vt s - u s) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * (12 * (α / 8) ^ 2) + 2 * (α / 2) ^ 2 := by gcongr
      _ ≤ α ^ 2 := by nlinarith
  · have hBN := fun bv => (h𝒩b bv).2
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_bool] at hBN
    push_cast at hBN
    set nS : ℝ := (S.card : ℝ) with hnS
    set nP : ℝ := (Fintype.card (A.Pairs T) : ℝ) with hnP
    set Q2 : ℝ := (nS * (k * 2 * (k * 2)) + nS + nP + 2) * (k * 2 + 1) * (1 + 4 / (α / 2))
      with hQ2
    set BN : ℝ := 9 * ((k : ℝ) + k + 1) * Real.log Q2 with hBNdef
    have hcardb : ∀ bv, ((𝒩b bv).card : ℝ) ≤ Real.exp BN := fun bv => by
      rcases Nat.eq_zero_or_pos (𝒩b bv).card with h0 | hpos
      · rw [h0, Nat.cast_zero]; exact (Real.exp_pos _).le
      · exact (Real.log_le_iff_le_exp (by exact_mod_cast hpos)).mp (hBN bv)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hnS0 : 0 ≤ nS := Nat.cast_nonneg _
    have hnP0 : 0 ≤ nP := Nat.cast_nonneg _
    have hF1 : nS * (k * 2 * (k * 2)) + nS + nP + 2 ≤ 22 * k ^ 2 * (T + k) := by
      have hk2 : (1 : ℝ) ≤ k ^ 2 := by nlinarith
      have hTk : 0 ≤ T + k := by linarith
      have a1 : nS * (k * 2 * (k * 2)) ≤ 4 * (T + k) * (4 * k ^ 2) := by
        rw [show (k : ℝ) * 2 * (k * 2) = 4 * k ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right hScard (by positivity)
      have a2 : T + k ≤ k ^ 2 * (T + k) := le_mul_of_one_le_left hTk hk2
      have e1 : 4 * (T + k) * (4 * (k : ℝ) ^ 2) = 16 * (k ^ 2 * (T + k)) := by ring
      have e2 : 22 * (k : ℝ) ^ 2 * (T + k) = 22 * (k ^ 2 * (T + k)) := by ring
      linarith only [a1, a2, e1, e2, hScard, hPcard, hT, hk1]
    have hF3 : 1 + 4 / (α / 2) ≤ 9 / α := by
      have e : 4 / (α / 2) = 8 / α := by field_simp; ring
      rw [e]
      have : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
      have e2 : 9 / α = 1 / α + 8 / α := by ring
      linarith
    have hQ2le : Q2 ≤ 594 * k ^ 3 * (T + k) / α := by
      have hF2 : (k : ℝ) * 2 + 1 ≤ 3 * k := by linarith
      calc Q2 ≤ 22 * k ^ 2 * (T + k) * (3 * k) * (9 / α) :=
            mul_le_mul (mul_le_mul hF1 hF2 (by positivity) (by positivity)) hF3
              (by positivity) (by positivity)
        _ = 594 * k ^ 3 * (T + k) / α := by ring
    have hQ21 : 1 ≤ Q2 := by
      have h1 : 1 ≤ nS * (k * 2 * (k * 2)) + nS + nP + 2 := by
        have : 0 ≤ nS * (k * 2 * (k * 2)) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ k * 2 + 1 := by linarith
      have h3 : (1 : ℝ) ≤ 1 + 4 / (α / 2) := by
        have : 0 ≤ 4 / (α / 2) := by positivity
        linarith
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hlogQ : Real.log Q2 ≤ Real.log (594 * k ^ 3 * (T + k) / α) :=
      Real.log_le_log (by linarith) hQ2le
    have hlogQ0 : 0 ≤ Real.log Q2 := Real.log_nonneg hQ21
    have hBNle : BN ≤ 9 * (2 * k + 1) * Real.log (594 * k ^ 3 * (T + k) / α) := by
      have : 9 * ((k : ℝ) + k + 1) = 9 * (2 * k + 1) := by ring
      rw [hBNdef, this]
      exact mul_le_mul_of_nonneg_left hlogQ (by positivity)
    have hRHS0 : 0 ≤ k * Real.log 𝓑.card +
        9 * (2 * k + 1) * Real.log (594 * k ^ 3 * (T + k) / α) := by
      have := Real.log_natCast_nonneg 𝓑.card
      have : 0 ≤ Real.log (594 * k ^ 3 * (T + k) / α) := hlogQ0.trans hlogQ
      positivity
    rcases Nat.eq_zero_or_pos (univ.biUnion 𝒩b).card with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; exact hRHS0
    have hB1 : 1 ≤ 𝓑.card := by
      obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
      obtain ⟨bv0, -, -⟩ := Finset.mem_biUnion.mp hu
      exact Finset.card_pos.mpr ⟨_, (bv0 0).2⟩
    have h1 : ((univ.biUnion 𝒩b).card : ℝ) ≤ (𝓑.card : ℝ) ^ k * Real.exp BN := by
      calc ((univ.biUnion 𝒩b).card : ℝ) ≤ ∑ bv, ((𝒩b bv).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _bv : Fin k → 𝓑, Real.exp BN := Finset.sum_le_sum fun bv _ => hcardb bv
        _ = (𝓑.card : ℝ) ^ k * Real.exp BN := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    have hBpos : (0 : ℝ) < 𝓑.card := by exact_mod_cast hB1
    calc Real.log (univ.biUnion 𝒩b).card ≤ Real.log ((𝓑.card : ℝ) ^ k * Real.exp BN) :=
          Real.log_le_log (by exact_mod_cast hpos) h1
      _ = k * Real.log 𝓑.card + BN := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
      _ ≤ _ := by linarith

lemma RefClustering.exists_of_mem_pairPts {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (T : ℝ) (ω ω' : A.Ω T) {x : X}
    (hx : x ∈ A.pairPts T ω ω') :
    ∃ s, x ∈ (A.pair T ω s).support ∨ x ∈ (A.pair T ω' s).support := by
  classical
  unfold RefClustering.pairPts at hx
  obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.mp hx
  exact ⟨s, Finset.mem_union.mp hs⟩

lemma plog_facts_62 {Y : ℝ} (hY : 2 ≤ Y) :
    1 ≤ plog Y ∧ (∀ w, 0 ≤ w → w ≤ 64 * Y → plog w ≤ 6 * plog Y) ∧
      ∀ w, 0 < w → w ≤ 594 * Y ^ 3 → Real.log w ≤ 8 * plog Y := by
  set Z : ℝ := 2 + Y
  have hZ4 : 4 ≤ Z := by simp only [Z]; linarith
  have hpl : plog Y = Real.log Z := rfl
  have hZ5 : 1024 ≤ Z ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num) hZ4 5; norm_num at this; linarith
  have hZ1 : 1 ≤ Z := by linarith
  refine ⟨?_, fun w hw0 hw => ?_, fun w hw0 hw => ?_⟩
  · have : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
    rw [hpl, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  · have e := Real.log_pow Z 6; push_cast at e
    rw [hpl, ← e]
    refine Real.log_le_log (by linarith) ?_
    have : Z ^ 6 = Z ^ 5 * Z := by ring
    rw [this]; nlinarith
  · have e := Real.log_pow Z 8; push_cast at e
    rw [hpl, ← e]
    refine Real.log_le_log hw0 (hw.trans ?_)
    have h3 : Y ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by linarith) (by simp only [Z]; linarith) 3
    have : Z ^ 8 = Z ^ 5 * Z ^ 3 := by ring
    rw [this]
    have : 0 ≤ Y ^ 3 := by positivity
    nlinarith

set_option maxHeartbeats 1000000 in

theorem lemma_6_2 : ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)) (αref : ℝ)
    (A : RefClustering k 1 P αref) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α → α ≤ 1 →
    let M := T + k
    (∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
      Real.log 𝒩.card ≤ C * k * (d + 1) * plog (M * k / α) ^ C) ∧
    (∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
      Real.log 𝒩.card ≤ C * k * α⁻¹ ^ 4 * plog (M * k / α) ^ C) ∧
    (∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
      Real.log 𝒩.card ≤ C * (k ^ 2 + k * α⁻¹ ^ 2) * plog (M * k / α) ^ C) := by
  obtain ⟨C1, hC1, h64⟩ := lemma_6_4_i_ii
  obtain ⟨C2, hC2, h64iii⟩ := lemma_6_4_iii
  set K1 : ℝ := C1 * (6 : ℝ) ^ C1 with hK1def
  set K2 : ℝ := C2 * (6 : ℝ) ^ C2 with hK2def
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨4096 * K1 + 64 * K2 + 216 + C1 + C2 + 1, by positivity, ?_⟩
  intro d k _ P αref A T ω ω' α hT hα0 hα1 M
  classical
  set C : ℝ := 4096 * K1 + 64 * K2 + 216 + C1 + C2 + 1 with hC
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set S := A.pairPts T ω ω' with hS
  have hScard : (S.card : ℝ) ≤ 4 * M := A.pairPts_card T ω ω' (by linarith)
  have hM : 2 ≤ M := by simp only [M]; linarith
  set Y : ℝ := M * k / α with hY
  have hinv : 1 ≤ 1 / α := by rw [le_div_iff₀ hα0]; linarith
  have hY2 : 2 ≤ Y := by
    rw [hY, le_div_iff₀ hα0]; nlinarith
  obtain ⟨hP1, hPw, hPlog⟩ := plog_facts_62 hY2
  set Pl := plog Y with hPl
  have hα'0 : 0 < α / 8 := by positivity
  have hα' : α / 8 < 1 / 2 := by linarith
  have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
  have hq1 : plog (S.card / (α / 8)) ≤ 6 * Pl := hPw _ (by positivity) (by
    have e : (S.card : ℝ) / (α / 8) = 8 * S.card / α := by field_simp
    rw [e, hY, mul_div_assoc', div_le_div_iff_of_pos_right hα0]
    nlinarith)
  have hq3 : plog ((k + 1) * S.card / (α / 8)) ≤ 6 * Pl := hPw _ (by positivity) (by
    have e : ((k : ℝ) + 1) * S.card / (α / 8) = 8 * ((k + 1) * S.card) / α := by field_simp
    rw [e, hY, mul_div_assoc', div_le_div_iff_of_pos_right hα0]
    have : ((k : ℝ) + 1) * S.card ≤ (2 * k) * (4 * M) :=
      mul_le_mul (by linarith) hScard hS0 (by positivity)
    nlinarith)
  have hcov : Real.log (594 * k ^ 3 * (T + k) / α) ≤ 8 * Pl := hPlog _ (by positivity) (by
    have e : 594 * (k : ℝ) ^ 3 * (T + k) / α = 594 * (k ^ 3 * M / α) := by
      simp only [M]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have e2 : Y ^ 3 = (k ^ 3 * M / α) * (M ^ 2 * (1 / α) ^ 2) := by
      rw [hY]; field_simp
    rw [e2]
    have h1 : 1 ≤ M ^ 2 * (1 / α) ^ 2 := one_le_mul_of_one_le_of_one_le (by nlinarith)
      (one_le_pow₀ hinv)
    have hM0 : (0 : ℝ) ≤ M := by linarith
    have h0 : 0 ≤ (k : ℝ) ^ 3 * M / α := by positivity
    exact le_mul_of_one_le_right h0 h1)
  have hC1le : C1 ≤ C := by simp only [hC]; linarith
  have hC2le : C2 ≤ C := by simp only [hC]; linarith
  have hC1' : 1 ≤ C := by simp only [hC]; linarith
  have hPC : Pl ≤ Pl ^ C := by
    simpa using Real.rpow_le_rpow_of_exponent_le hP1 hC1'
  have hPC0 : 0 ≤ Pl ^ C := by positivity
  have hpow : ∀ (Cx q : ℝ), 0 ≤ Cx → Cx ≤ C → 0 ≤ q → q ≤ 6 * Pl →
      q ^ Cx ≤ 6 ^ Cx * Pl ^ C := fun Cx q h0 hle hq0 hq => by
    calc q ^ Cx ≤ (6 * Pl) ^ Cx := Real.rpow_le_rpow hq0 hq h0
      _ = 6 ^ Cx * Pl ^ Cx := Real.mul_rpow (by norm_num) (by linarith)
      _ ≤ 6 ^ Cx * Pl ^ C :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hP1 hle) (by positivity)
  have hplog0 : ∀ w : ℝ, 0 ≤ w → 0 ≤ plog w := fun w hw => Real.log_nonneg (by linarith)
  have conv : ∀ 𝓑 : Finset ((Euc d → ℝ) × (Euc d → ℝ)),
      (∀ c, ∃ be ∈ 𝓑, ∃ u, Estimates S (fun x => ‖x - A.refc x‖) (α / 8) c be.1 be.2 u) →
      ∃ 𝒩, IsNet (A.errVecs T ω ω') α 𝒩 ∧
        Real.log 𝒩.card ≤ k * Real.log 𝓑.card + 216 * k * Pl := by
    intro 𝓑 h𝓑
    obtain ⟨𝒩, h1, h2⟩ := cover_of_estimates A T ω ω' α hT hα0 hα1 𝓑 (fun c => by
      obtain ⟨be, hbe, u, hu, hest⟩ := h𝓑 c
      exact ⟨be, hbe, u, hu, fun x hx => by simpa only [dist_eq_norm] using hest x hx⟩)
    refine ⟨𝒩, h1, h2.trans ?_⟩
    have a1 := mul_le_mul_of_nonneg_left hcov (by positivity : (0 : ℝ) ≤ 9 * (2 * k + 1))
    have a2 : 9 * (2 * (k : ℝ) + 1) * (8 * Pl) ≤ 216 * k * Pl := by
      have : 0 ≤ Pl := by linarith
      nlinarith
    linarith
  obtain ⟨⟨𝓑1, hl1, hc1⟩, ⟨𝓑2, hl2, hc2⟩⟩ :=
    h64 d S (fun x => ‖x - A.refc x‖) (α / 8) (fun x => norm_nonneg _) hα'0 hα'
  let a : Fin k → Euc d := fun i => if h : i.val < A.κ then A.center ⟨i.val, h⟩ else 0
  have hproj : ∀ x ∈ S,
      ‖x - (Submodule.span ℝ (Set.range a)).starProjection x‖ ≤ ‖x - A.refc x‖ := by
    intro x hx
    obtain ⟨s, hs⟩ := A.exists_of_mem_pairPts T ω ω' hx
    have hxp : x ∈ (A.part s.1).support := by
      rcases hs with h | h
      · exact A.pair_support T ω s h
      · exact A.pair_support T ω' s h
    rw [A.refc_spec s.1 x hxp]
    refine norm_sub_starProjection_le _ x _ (Submodule.subset_span
      ⟨⟨s.1.val, lt_of_lt_of_le s.1.2 A.hκ⟩, ?_⟩)
    simp [a, s.1.2]
  obtain ⟨𝓑3, hl3, hc3⟩ := h64iii d k S a (fun x => ‖x - A.refc x‖) (α / 8) hα'0 hα' hproj
  have hkPl : (k : ℝ) * Pl ≤ k * Pl ^ C := mul_le_mul_of_nonneg_left hPC (by positivity)
  have hd1 : (1 : ℝ) ≤ d + 1 := by have := (d.cast_nonneg : (0 : ℝ) ≤ d); linarith
  have hα4 : 1 ≤ α⁻¹ ^ 4 := one_le_pow₀ (by rw [← one_div]; exact hinv)
  have hα2 : 1 ≤ α⁻¹ ^ 2 := one_le_pow₀ (by rw [← one_div]; exact hinv)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨𝒩, h1, h2⟩ := conv 𝓑1 hc1
    refine ⟨𝒩, h1, h2.trans ?_⟩
    have e1 : Real.log 𝓑1.card ≤ C1 * (d + 1) * (6 ^ C1 * Pl ^ C) :=
      hl1.trans (mul_le_mul_of_nonneg_left (hpow C1 _ hC1.le hC1le (hplog0 _ (by positivity)) hq1)
        (by positivity))
    set W : ℝ := k * (d + 1) * Pl ^ C
    have hW : 0 ≤ W := by positivity
    have a1 : k * Real.log 𝓑1.card ≤ K1 * W := by
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ k)
      calc _ ≤ _ := this
        _ = K1 * W := by simp only [W, hK1def]; ring
    have a2 : 216 * k * Pl ≤ 216 * W := by
      have : (k : ℝ) * Pl ^ C ≤ k * (d + 1) * Pl ^ C := by
        have := mul_le_mul_of_nonneg_left hd1 (by positivity : (0 : ℝ) ≤ k * Pl ^ C)
        nlinarith
      simp only [W]; linarith
    have a3 : (K1 + 216) * W ≤ C * W := mul_le_mul_of_nonneg_right (by simp only [hC]; linarith) hW
    have e3 : C * k * (d + 1) * Pl ^ C = C * W := by simp only [W]; ring
    rw [e3]; linarith
  · obtain ⟨𝒩, h1, h2⟩ := conv 𝓑2 hc2
    refine ⟨𝒩, h1, h2.trans ?_⟩
    have e0 : (α / 8)⁻¹ ^ 4 = 4096 * α⁻¹ ^ 4 := by field_simp; ring
    have e1 : Real.log 𝓑2.card ≤ C1 * (4096 * α⁻¹ ^ 4) * (6 ^ C1 * Pl ^ C) := by
      refine hl2.trans ?_
      rw [e0]
      exact mul_le_mul_of_nonneg_left (hpow C1 _ hC1.le hC1le (hplog0 _ (by positivity)) hq1)
        (by positivity)
    set W : ℝ := k * α⁻¹ ^ 4 * Pl ^ C
    have hW : 0 ≤ W := by positivity
    have a1 : k * Real.log 𝓑2.card ≤ 4096 * K1 * W := by
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ k)
      calc _ ≤ _ := this
        _ = 4096 * K1 * W := by simp only [W, hK1def]; ring
    have a2 : 216 * k * Pl ≤ 216 * W := by
      have : (k : ℝ) * Pl ^ C ≤ k * α⁻¹ ^ 4 * Pl ^ C := by
        have := mul_le_mul_of_nonneg_left hα4 (by positivity : (0 : ℝ) ≤ k * Pl ^ C)
        nlinarith
      simp only [W]; linarith
    have a3 : (4096 * K1 + 216) * W ≤ C * W :=
      mul_le_mul_of_nonneg_right (by simp only [hC]; linarith) hW
    have e3 : C * k * α⁻¹ ^ 4 * Pl ^ C = C * W := by simp only [W]; ring
    rw [e3]; linarith
  · obtain ⟨𝒩, h1, h2⟩ := conv 𝓑3 hc3
    refine ⟨𝒩, h1, h2.trans ?_⟩
    have e0 : (α / 8)⁻¹ ^ 2 = 64 * α⁻¹ ^ 2 := by field_simp; ring
    have e1 : Real.log 𝓑3.card ≤ C2 * (k + 64 * α⁻¹ ^ 2) * (6 ^ C2 * Pl ^ C) := by
      refine hl3.trans ?_
      rw [e0]
      exact mul_le_mul_of_nonneg_left (hpow C2 _ hC2.le hC2le (hplog0 _ (by positivity)) hq3)
        (by positivity)
    set W : ℝ := (k ^ 2 + k * α⁻¹ ^ 2) * Pl ^ C
    have hW : 0 ≤ W := by positivity
    have a1 : k * Real.log 𝓑3.card ≤ 64 * K2 * W := by
      have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ k)
      refine this.trans ?_
      have hle : (k : ℝ) * (k + 64 * α⁻¹ ^ 2) ≤ 64 * (k ^ 2 + k * α⁻¹ ^ 2) := by nlinarith
      have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ K2 * Pl ^ C)
      calc (k : ℝ) * (C2 * (k + 64 * α⁻¹ ^ 2) * (6 ^ C2 * Pl ^ C))
          = (k * (k + 64 * α⁻¹ ^ 2)) * (K2 * Pl ^ C) := by simp only [hK2def]; ring
        _ ≤ 64 * (k ^ 2 + k * α⁻¹ ^ 2) * (K2 * Pl ^ C) := this
        _ = 64 * K2 * W := by simp only [W]; ring
    have a2 : 216 * k * Pl ≤ 216 * W := by
      have hkk : (k : ℝ) ≤ k ^ 2 + k * α⁻¹ ^ 2 := by
        have : (k : ℝ) ≤ k ^ 2 := by nlinarith [hk1]
        have : 0 ≤ (k : ℝ) * α⁻¹ ^ 2 := by positivity
        linarith
      have : (k : ℝ) * Pl ^ C ≤ (k ^ 2 + k * α⁻¹ ^ 2) * Pl ^ C :=
        mul_le_mul_of_nonneg_right hkk hPC0
      simp only [W]; linarith
    have a3 : (64 * K2 + 216) * W ≤ C * W :=
      mul_le_mul_of_nonneg_right (by simp only [hC]; linarith) hW
    have e3 : C * (k ^ 2 + k * α⁻¹ ^ 2) * Pl ^ C = C * W := by simp only [W]; ring
    rw [e3]; linarith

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
  (A.dec j).choose_spec.choose_spec.choose_spec.1 l

lemma t_sum (j : Fin A.κ) : ∑ l, A.t j l = mass (A.part j) :=
  (A.dec j).choose_spec.choose_spec.choose_spec.2.2.1

lemma dec_sum (j : Fin A.κ) : ∑ l, A.t j l • A.B j l = A.part j := by
  have h := (A.dec j).choose_spec.choose_spec.choose_spec.2.2.2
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
    (fun l => (A.dec j).choose_spec.choose_spec.choose_spec.2.1 l) (A.t_sum j) (A.dec_sum j)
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

namespace Hd

lemma plog_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ plog u :=
  Real.log_nonneg (by linarith)

lemma solve_T_gen {A n : ℝ} (hA : 1 ≤ A) (hn : 0 ≤ n) :
    plog (A * ((4 * (n + 2)) ^ 2 * plog A) ^ n) ≤ (4 * (n + 2)) ^ 2 * plog A := by
  set K : ℝ := (4 * (n + 2)) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hL1 := T55.plog_ge_one hA
  have hLd : plog A = Real.log (2 + A) := rfl
  have hL2 : plog A ≤ 2 + A := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + A by linarith); rw [hLd]; linarith
  have hA2 : (0:ℝ) < 2 + A := by linarith
  have h1 : (K * plog A) ^ n ≤ K ^ n * (2 + A) ^ n := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hL2 (by linarith)) hn
  have hKn : 1 ≤ K ^ n := Real.one_le_rpow hK1 hn
  have hAn : 1 ≤ (2 + A) ^ n := Real.one_le_rpow (by linarith) hn
  have hKA : 1 ≤ K ^ n * (2 + A) ^ n := one_le_mul_of_one_le_of_one_le hKn hAn
  have key : 2 + A * (K * plog A) ^ n ≤ 3 * K ^ n * (2 + A) ^ (n + 1) := by
    rw [Real.rpow_add hA2, Real.rpow_one]
    have h2 : A * (K * plog A) ^ n ≤ (2 + A) * (K ^ n * (2 + A) ^ n) :=
      mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    have h3 : 1 ≤ (2 + A) * (K ^ n * (2 + A) ^ n) := by nlinarith only [hKA, hA]
    have e : 3 * K ^ n * ((2 + A) ^ n * (2 + A)) = 3 * ((2 + A) * (K ^ n * (2 + A) ^ n)) := by
      ring
    rw [e]; linarith
  have hlogK : Real.log K ≤ 8 * (n + 2) := by
    rw [hK, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 * (n + 2) by linarith)
    push_cast; linarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  have hlog30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set M : ℝ := Real.log 3 + n * Real.log K with hM
  have hM0 : 0 ≤ M := by positivity
  have hMK : M + n + 1 ≤ K := by
    have : n * Real.log K ≤ n * (8 * (n + 2)) := mul_le_mul_of_nonneg_left hlogK hn
    rw [hK]; nlinarith only [this, hlog3, hn]
  have hML : M ≤ M * plog A := le_mul_of_one_le_right hM0 hL1
  have hfin : (M + n + 1) * plog A ≤ K * plog A := mul_le_mul_of_nonneg_right hMK (by linarith)
  calc plog (A * (K * plog A) ^ n) = Real.log (2 + A * (K * plog A) ^ n) := rfl
    _ ≤ Real.log (3 * K ^ n * (2 + A) ^ (n + 1)) := Real.log_le_log (by positivity) key
    _ = M + (n + 1) * plog A := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_rpow (by linarith), Real.log_rpow hA2, hLd, hM]
    _ ≤ K * plog A := by nlinarith only [hML, hfin]

end Hd

open Classical in
set_option maxHeartbeats 2000000 in

theorem kmedian_of_covers (hDudley : DudleyInequality) (c : ℝ) (hc : 0 ≤ c) :
    ∃ Kf : ℝ, 0 < Kf ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ) [NeZero k] (P : WSet X),
      IsNonneg P → ∀ B : ℝ, (k : ℝ) ≤ B →
      (∀ (A : RefClustering k 1 P (2 ^ 1)) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α →
        α ≤ 1 → ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.errVecs T ω ω') α N ∧
          Real.log N.card ≤ B * plog ((T + k) * k / α) ^ c / α ^ 2) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet X, IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ Kf * (B * ε⁻¹ ^ 2) * plog (B / ε) ^ (c + 2) := by
  obtain ⟨C55, hC55, h55⟩ := theorem_5_5 hDudley (2 ^ 1) (by norm_num)
  set n : ℝ := c + 2 with hn
  have hn0 : 0 ≤ n := by linarith
  set K : ℝ := (4 * (n + 2)) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have h7c : 1 ≤ (7:ℝ) ^ c := Real.one_le_rpow (by norm_num) hc
  set c0 : ℝ := 2 * (C55 + 1) * 7 ^ c with hc0def
  have hc0 : 2 ≤ c0 := by
    have : 1 ≤ C55 + 1 := by linarith
    have := one_le_mul_of_one_le_of_one_le this h7c
    rw [hc0def]; nlinarith only [this]
  set c2 : ℝ := Real.log (c0 + 1) + 2 with hc2def
  have hc2 : 2 ≤ c2 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ c0 + 1 by linarith); linarith
  set Kf : ℝ := 5 * c0 * K ^ n * c2 ^ n with hKf
  have hKn : 0 ≤ K ^ n := by positivity
  have hc2n : 0 ≤ c2 ^ n := by positivity
  refine ⟨Kf, by positivity, ?_⟩
  intro X _ k _ P hP B hkB hcovB ε hε hε2
  obtain ⟨A, hAret⟩ := RefC.exists_ref k 1 P hP
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB1 : 1 ≤ B := le_trans hk1 hkB
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  have he2 : 4 ≤ ε⁻¹ ^ 2 := by rw [sq]; nlinarith only [hei]
  set x : ℝ := B * ε⁻¹ ^ 2 with hx
  set y : ℝ := B / ε with hy
  have hyx : y = B * ε⁻¹ := by rw [hy, div_eq_mul_inv]
  have hy2 : 2 ≤ y := by rw [hyx]; nlinarith only [hB1, hei]
  have hxy : x ≤ y ^ 2 := by
    rw [hyx, hx]
    have : B ≤ B ^ 2 := by nlinarith only [hB1]
    have h0 : 0 ≤ ε⁻¹ ^ 2 := by positivity
    calc B * ε⁻¹ ^ 2 ≤ B ^ 2 * ε⁻¹ ^ 2 := mul_le_mul_of_nonneg_right this h0
      _ = _ := by ring
  have hxB : B ≤ x := by rw [hx]; nlinarith only [hB1, he2]
  have hxk : (k:ℝ) ≤ x := le_trans hkB hxB
  have hx1 : 1 ≤ x := le_trans hk1 hxk
  set A0 : ℝ := c0 * x with hA0
  have hA0x : x ≤ A0 := by rw [hA0]; nlinarith only [hc0, hx1]
  have hA01 : 1 ≤ A0 := le_trans hx1 hA0x
  have hpA := T55.plog_ge_one hA01
  set T : ℝ := A0 * (K * plog A0) ^ n with hTdef
  have hKL : 1 ≤ K * plog A0 := one_le_mul_of_one_le_of_one_le hK1 hpA
  have hcube : 1 ≤ (K * plog A0) ^ n := Real.one_le_rpow hKL hn0
  have hTA : A0 ≤ T := by rw [hTdef]; nlinarith only [hcube, hA01]
  have hkT : (k:ℝ) ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hpT := T55.plog_ge_one hT1
  have hsolve : plog T ≤ K * plog A0 := Hd.solve_T_gen hA01 hn0
  have hT3 : A0 * plog T ^ n ≤ T := by
    rw [hTdef]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hsolve hn0) (by linarith)
  set Λ : ℝ := (7 * plog T) ^ c with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow (by linarith) hc
  have hΛe : Λ * plog T ^ 2 = 7 ^ c * plog T ^ n := by
    rw [hΛ, Real.mul_rpow (by norm_num) (by linarith), hn, Real.rpow_add (by linarith),
      Real.rpow_two]
    ring

  have hbud : T ≥ C55 * (k + B * Λ * ε⁻¹ ^ 2) * plog T ^ 2 := by
    have e1 : B * Λ * ε⁻¹ ^ 2 = Λ * x := by rw [hx]; ring
    have s1 : (k:ℝ) + B * Λ * ε⁻¹ ^ 2 ≤ 2 * (Λ * x) := by
      rw [e1]; nlinarith only [hxk, hΛ1, hx1]
    have hp2 : 0 ≤ plog T ^ 2 := by positivity
    have s3 : C55 * (k + B * Λ * ε⁻¹ ^ 2) * plog T ^ 2 ≤ C55 * (2 * (Λ * x)) * plog T ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left s1 hC55.le) hp2
    have s4 : C55 * (2 * (Λ * x)) * plog T ^ 2 ≤ A0 * plog T ^ n := by
      have e : C55 * (2 * (Λ * x)) * plog T ^ 2 = C55 * (2 * x * (Λ * plog T ^ 2)) := by ring
      have e2 : A0 * plog T ^ n = (C55 + 1) * (2 * x * (Λ * plog T ^ 2)) := by
        rw [hΛe, hA0, hc0def]; ring
      rw [e, e2]
      have : 0 ≤ 2 * x * (Λ * plog T ^ 2) := by positivity
      nlinarith only [this]
    linarith

  have hcov : ∀ (ω ω' : A.Ω T) (α : ℝ), 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
      ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.errVecs T ω ω') α N ∧
        Real.log N.card ≤ B * Λ / α ^ 2 := by
    intro ω ω' α hα0 hα hα1
    obtain ⟨N, hN, hNc⟩ := hcovB A T ω ω' α hT1 hα0 hα1
    refine ⟨N, hN, hNc.trans ?_⟩
    have hTk : 0 < T + k := by linarith
    have hinv : α⁻¹ ≤ 2 * (T + k) := by
      by_contra hcon
      push_neg at hcon
      have h1 : (2 * (T + k)) * (2 * (T + k)) < α⁻¹ * α⁻¹ :=
        mul_lt_mul'' hcon hcon (by positivity) (by positivity)
      have h2 : (α ^ 2)⁻¹ ≤ ((4 * T)⁻¹)⁻¹ := inv_anti₀ (by positivity) hα
      rw [inv_inv] at h2
      have h3 : α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ := by rw [sq, mul_inv]
      nlinarith only [h1, h2, h3, hT1, hk1]
    have harg : 2 + (T + k) * k / α ≤ 4 * (T + k) ^ 3 := by
      rw [div_eq_mul_inv]
      have : (k:ℝ) ≤ T + k := by linarith
      have h1 : (T + k) * k * α⁻¹ ≤ (T + k) * (T + k) * (2 * (T + k)) := by
        apply mul_le_mul _ hinv (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h2 : 1 ≤ (T + k) ^ 3 := one_le_pow₀ (by linarith)
      nlinarith only [h1, h2]
    have hpl : plog ((T + k) * k / α) ≤ 7 * plog T := by
      have := (Hd.lam_bounds hk1 hkT).2
      refine le_trans ?_ this
      exact Real.log_le_log (by positivity) harg
    have hpl0 : 0 ≤ plog ((T + k) * k / α) := Hd.plog_nonneg (by positivity)
    have := Real.rpow_le_rpow hpl0 hpl hc
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith))
      (by positivity)
  have hprob := h55 X k P A B Λ ε T hP hB1 hΛ1 hε hε2 hbud hcov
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
  have hpl := Hd.plog_y (c := c0) (by linarith) (by linarith) hxy hy2
  rw [← hA0] at hpl
  have hpl' : plog A0 ≤ c2 * plog y := by rw [hc2def]; exact hpl
  have hpy := T55.plog_ge_one (by linarith : (1:ℝ) ≤ y)
  have h6 : 5 * T ≤ Kf * x * plog y ^ n := by
    have h1 : plog A0 ^ n ≤ (c2 * plog y) ^ n :=
      Real.rpow_le_rpow (by linarith) hpl' hn0
    rw [Real.mul_rpow (by linarith) (by linarith)] at h1
    have e : 5 * T = 5 * c0 * K ^ n * x * plog A0 ^ n := by
      rw [hTdef, hA0, Real.mul_rpow (by linarith) (by linarith)]; ring
    have e2 : Kf * x * plog y ^ n = 5 * c0 * K ^ n * x * (c2 ^ n * plog y ^ n) := by
      rw [hKf]; ring
    rw [e, e2]
    have : 0 ≤ 5 * c0 * K ^ n * x := by positivity
    exact mul_le_mul_of_nonneg_left h1 this
  linarith

section Embed

lemma wsum_mapDomain {Y Z : Type*} (W : WSet Y) (ψ : Y → Z) (f : Z → ℝ) :
    wsum (W.mapDomain ψ) f = wsum W (f ∘ ψ) := by
  classical
  have h1 : ∀ V : WSet Z, wsum V f = V.sum (fun x w => w * f x) := fun V => rfl
  have h2 : ∀ V : WSet Y, wsum V (f ∘ ψ) = V.sum (fun x w => w * f (ψ x)) := fun V => rfl
  rw [h1, h2, Finsupp.sum_mapDomain_index]
  · intro b; simp
  · intro b m1 m2; ring

lemma mass_mapDomain {Y Z : Type*} (W : WSet Y) (ψ : Y → Z) :
    mass (W.mapDomain ψ) = mass W := wsum_mapDomain W ψ _

lemma mapDomain_nonneg {Y Z : Type*} {W : WSet Y} (hW : IsNonneg W) (ψ : Y → Z) :
    IsNonneg (W.mapDomain ψ) := by
  classical
  intro y
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  exact sum_nonneg fun x _ => by
    show 0 ≤ (Finsupp.single (ψ x) (W x)) y
    rw [Finsupp.single_apply]; split_ifs
    · exact hW x
    · exact le_rfl

variable {Y : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

lemma capCost_mono {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    {D D' : Y → ι → ℝ} (hD : ∀ x ∈ W.support, ∀ i, D x i ≤ D' x i) :
    capCost W D h ≤ capCost W D' h := by
  obtain ⟨a, ha, hac⟩ := capCost_attained hW hh D'
  rw [← hac]
  refine (capCost_le ha D).trans ?_
  unfold assignCost
  exact sum_le_sum fun x hx => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hD x hx i) (ha.nonneg x i)

lemma capCost_smul {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : Y → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    capCost W (fun x i => c * D x i) h = c * capCost W D h := by
  obtain ⟨a, ha, hac⟩ := capCost_attained hW hh D
  obtain ⟨a', ha', hac'⟩ := capCost_attained hW hh (fun x i => c * D x i)
  have e : ∀ b, assignCost W (fun x i => c * D x i) b = c * assignCost W D b := fun b => by
    unfold assignCost; rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  apply le_antisymm
  · rw [← hac, ← e]; exact capCost_le ha _
  · rw [← hac', e]; exact mul_le_mul_of_nonneg_left (capCost_le ha' D) hc

lemma capCost_nonneg' {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    {D : Y → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) : 0 ≤ capCost W D h := by
  refine le_trans ?_ (dualObj_le_capCost hW hh D 0)
  unfold dualObj
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]
  refine wsum_nonneg hW fun x _ => ?_
  unfold dualF
  exact (le_inf'_iff _ _).2 fun i _ => by simpa using hD x i

lemma capCost_mapDomain {Z : Type*} {W : WSet Y} (hW : IsNonneg W) (ψ : Y → Z) {h : ι → ℝ}
    (hh : IsLoad W h) (D : Z → ι → ℝ) :
    capCost (W.mapDomain ψ) D h = capCost W (fun x i => D (ψ x) i) h := by
  have hW' := mapDomain_nonneg hW ψ
  have hh' : IsLoad (W.mapDomain ψ) h := ⟨hh.1, hh.2.trans (mass_mapDomain W ψ).symm⟩
  have e : ∀ β, dualObj (W.mapDomain ψ) D h β = dualObj W (fun x i => D (ψ x) i) h β :=
    fun β => by unfold dualObj; rw [wsum_mapDomain]; rfl
  obtain ⟨β1, hβ1⟩ := exists_dual_optimal hW' hh' D
  obtain ⟨β2, hβ2⟩ := exists_dual_optimal hW hh (fun x i => D (ψ x) i)
  apply le_antisymm
  · rw [← hβ1, e]; exact dualObj_le_capCost hW hh _ β1
  · rw [← hβ2, ← e]; exact dualObj_le_capCost hW' hh' D β2

end Embed

lemma powCost_nonneg' {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} (C : Fin k → Y) :
    ∀ x i, 0 ≤ powCost z C x i := fun x i => by unfold powCost; positivity

lemma coreset_trans {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} [NeZero k] {θ1 θ2 : ℝ}
    (h1 : 0 ≤ θ1) (h2 : 0 ≤ θ2) {P S Q : WSet Y} (hP : IsNonneg P)
    (hPS : IsCapCoreset k z θ1 P S) (hSQ : IsCapCoreset k z θ2 S Q) :
    IsCapCoreset k z ((1 + θ1) * (1 + θ2) - 1) P Q := by
  obtain ⟨hS, hSm, hSc⟩ := hPS
  obtain ⟨hQ, hQm, hQc⟩ := hSQ
  refine ⟨hQ, hQm.trans hSm, fun C h hh => ?_⟩
  have hhS : IsLoad S h := ⟨hh.1, hh.2.trans hSm.symm⟩
  have hhQ : IsLoad Q h := ⟨hh.1, hh.2.trans (hQm.trans hSm).symm⟩
  have a := hSc C h hh
  have b := hQc C h hhS
  have p0 := capCost_nonneg' hP hh (powCost_nonneg' (z := z) C)
  have s0 := capCost_nonneg' hS hhS (powCost_nonneg' (z := z) C)
  have q0 := capCost_nonneg' hQ hhQ (powCost_nonneg' (z := z) C)
  set vP := capCost P (powCost z C) h
  set vS := capCost S (powCost z C) h
  set vQ := capCost Q (powCost z C) h
  rw [abs_le] at a b ⊢
  constructor
  · rcases le_or_gt θ2 1 with ht | ht
    · have e1 : (1 - θ2) * ((1 - θ1) * vP) ≤ (1 - θ2) * vS :=
        mul_le_mul_of_nonneg_left (by linarith [a.1]) (by linarith)
      have e2 : 0 ≤ θ1 * θ2 * vP := by positivity
      nlinarith only [e1, e2, b.1]
    · have : 0 ≤ (θ1 + θ2 + θ1 * θ2 - 1) * vP := mul_nonneg (by nlinarith only [h1, h2, ht]) p0
      nlinarith only [this, q0]
  · have e1 : (1 + θ2) * vS ≤ (1 + θ2) * ((1 + θ1) * vP) :=
      mul_le_mul_of_nonneg_left (by linarith [a.2]) (by linarith)
    nlinarith only [e1, b.2]

theorem coreset_of_embed {Y Z : Type*} [PseudoMetricSpace Y] [PseudoMetricSpace Z] [Nonempty Y]
    {k z : ℕ} [NeZero k] {lam θ : ℝ} (hlam : 1 ≤ lam) (hθ : 0 ≤ θ)
    (ψ : Y → Z) {S : WSet Y} (hS : IsNonneg S)
    (hψ : ∀ x ∈ S.support, ∀ y, dist x y ^ z ≤ dist (ψ x) (ψ y) ^ z ∧
      dist (ψ x) (ψ y) ^ z ≤ lam * dist x y ^ z)
    {Q' : WSet Z} (hQ' : IsCapCoreset k z θ (S.mapDomain ψ) Q')
    (hsup : Q'.support ⊆ (S.mapDomain ψ).support) :
    ∃ Q : WSet Y, IsCapCoreset k z (lam * (1 + θ) - 1) S Q ∧ Q.support ⊆ S.support ∧
      size Q ≤ size Q' := by
  classical
  obtain ⟨hQ'n, hQ'm, hQ'c⟩ := hQ'
  set g : Z → Y := Function.invFunOn ψ S.support with hgdef
  have hg : ∀ y ∈ Q'.support, g y ∈ S.support ∧ ψ (g y) = y := fun y hy => by
    have : y ∈ S.support.image ψ := Finsupp.mapDomain_support (hsup hy)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 this
    have hex : ∃ a ∈ (S.support : Set Y), ψ a = ψ x := ⟨x, hx, rfl⟩
    exact ⟨Function.invFunOn_mem hex, Function.invFunOn_eq hex⟩
  set Q : WSet Y := Q'.mapDomain g with hQdef
  have hQψ : Q.mapDomain ψ = Q' := by
    rw [hQdef, ← Finsupp.mapDomain_comp]
    conv_rhs => rw [← Finsupp.mapDomain_id (v := Q')]
    exact Finsupp.mapDomain_congr fun y hy => (hg y hy).2
  have hQn : IsNonneg Q := mapDomain_nonneg hQ'n g
  have hQsup : Q.support ⊆ S.support := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hx)
    exact (hg y hy).1
  have hQm : mass Q = mass S := by
    rw [show mass Q = mass Q' from mass_mapDomain Q' g, hQ'm, mass_mapDomain]
  refine ⟨Q, ⟨hQn, hQm, fun C h hh => ?_⟩, hQsup, ?_⟩
  · set D := powCost z C with hD
    set D' : Z → Fin k → ℝ := powCost z (fun i => ψ (C i)) with hD'
    have hhQ : IsLoad Q h := ⟨hh.1, hh.2.trans hQm.symm⟩
    have hh' : IsLoad (S.mapDomain ψ) h := ⟨hh.1, hh.2.trans (mass_mapDomain S ψ).symm⟩
    have e1 : capCost Q' D' h = capCost Q (fun x i => D' (ψ x) i) h := by
      rw [← hQψ]; exact capCost_mapDomain hQn ψ hhQ D'
    have e2 : capCost (S.mapDomain ψ) D' h = capCost S (fun x i => D' (ψ x) i) h :=
      capCost_mapDomain hS ψ hh D'
    have hc := hQ'c (fun i => ψ (C i)) h hh'
    rw [← hD', e1, e2] at hc
    have lo : ∀ W : WSet Y, IsNonneg W → IsLoad W h → W.support ⊆ S.support →
        capCost W D h ≤ capCost W (fun x i => D' (ψ x) i) h ∧
          capCost W (fun x i => D' (ψ x) i) h ≤ lam * capCost W D h := by
      intro W hW hhW hsub
      constructor
      · exact capCost_mono hW hhW fun x hx i => (hψ x (hsub hx) (C i)).1
      · rw [← capCost_smul hW hhW D (by linarith)]
        exact capCost_mono hW hhW fun x hx i => (hψ x (hsub hx) (C i)).2
    obtain ⟨q1, q2⟩ := lo Q hQn hhQ hQsup
    obtain ⟨s1, s2⟩ := lo S hS hh subset_rfl
    have s0 := capCost_nonneg' hS hh (powCost_nonneg' (z := z) C)
    have q0 := capCost_nonneg' hQn hhQ (powCost_nonneg' (z := z) C)
    set a := capCost Q D h
    set a' := capCost Q (fun x i => D' (ψ x) i) h
    set sv := capCost S D h
    set sv' := capCost S (fun x i => D' (ψ x) i) h
    rw [abs_le] at hc ⊢
    constructor
    · rcases le_or_gt θ 1 with ht | ht
      · have hA : (1 - θ) * sv ≤ lam * a := by
          have : (1 - θ) * sv ≤ (1 - θ) * sv' := mul_le_mul_of_nonneg_left s1 (by linarith)
          linarith [hc.1]
        have key : lam * ((2 - lam * (1 + θ)) * sv) ≤ (1 - θ) * sv := by
          have : 0 ≤ ((lam - 1) ^ 2 + θ * (lam ^ 2 - 1)) * sv := by
            have : 0 ≤ lam ^ 2 - 1 := by nlinarith only [hlam]
            positivity
          nlinarith only [this]
        have : lam * ((2 - lam * (1 + θ)) * sv) ≤ lam * a := key.trans hA
        have := le_of_mul_le_mul_left this (by linarith)
        linarith
      · have : 0 ≤ (lam * (1 + θ) - 2) * sv := mul_nonneg (by nlinarith only [hlam, ht]) s0
        nlinarith only [this, q0]
    · have : (1 + θ) * sv' ≤ (1 + θ) * (lam * sv) := mul_le_mul_of_nonneg_left s2 (by linarith)
      nlinarith only [this, q1, hc.2]
  · unfold size
    exact (card_le_card Finsupp.mapDomain_support).trans card_image_le

namespace Hd

lemma plog_pow_y {c x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hx : x ≤ y ^ n) (hy : 2 ≤ y) : plog (c * x) ≤ (Real.log (c + 1) + n) * plog y := by
  have hpl := T55.plog_ge_one (by linarith : (1:ℝ) ≤ y)
  have h0 : c * x ≤ c * (2 + y) ^ n :=
    mul_le_mul_of_nonneg_left (hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)) hc
  have h2 : (2 + y) ≤ (2 + y) ^ n := by
    calc (2 + y) = (2 + y) ^ 1 := (pow_one _).symm
      _ ≤ (2 + y) ^ n := pow_le_pow_right₀ (by linarith) hn
  have h1 : 2 + c * x ≤ (c + 1) * (2 + y) ^ n := by nlinarith only [h0, h2, hy]
  have hlc : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  calc plog (c * x) = Real.log (2 + c * x) := rfl
    _ ≤ Real.log ((c + 1) * (2 + y) ^ n) := Real.log_le_log (by positivity) h1
    _ = Real.log (c + 1) + n * plog y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; rfl
    _ ≤ _ := by nlinarith only [hpl, hlc]

lemma plog_rpow_le {w a : ℝ} (hw : 0 ≤ w) (ha : 0 < a) : plog w ^ a ≤ a ^ a * (2 + w) := by
  have h1 : plog w ≤ a * (2 + w) ^ a⁻¹ := by
    have := Real.log_le_rpow_div (show (0:ℝ) ≤ 2 + w by linarith) (inv_pos.2 ha)
    calc plog w = Real.log (2 + w) := rfl
      _ ≤ (2 + w) ^ a⁻¹ / a⁻¹ := this
      _ = a * (2 + w) ^ a⁻¹ := by field_simp
  have h0 : 0 ≤ plog w := plog_nonneg hw
  calc plog w ^ a ≤ (a * (2 + w) ^ a⁻¹) ^ a := Real.rpow_le_rpow h0 h1 ha.le
    _ = a ^ a * ((2 + w) ^ a⁻¹) ^ a := Real.mul_rpow ha.le (by positivity)
    _ = a ^ a * (2 + w) := by rw [Real.rpow_inv_rpow (by linarith) ha.ne']

lemma min_bound {C k s u p L1 L2 : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (hs : 1 ≤ s) (hu : 1 ≤ u)
    (hp : 0 ≤ p) (h1 : L1 ≤ C * k * u ^ 2 * p) (h2 : L2 ≤ C * (k * s ^ 2 + k * u) * p) :
    (u ≤ s → L1 ≤ (2 * C + 1) * (k * s) * p * u) ∧
      (s < u → L2 ≤ (2 * C + 1) * (k * s) * p * u) := by
  have hs0 : 0 ≤ s := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hksup : 0 ≤ k * s * u * p := by positivity
  constructor
  · intro hus
    have : C * k * u ^ 2 * p ≤ C * (k * s * u * p) := by
      have := mul_le_mul_of_nonneg_left hus (by positivity : 0 ≤ C * k * u * p)
      nlinarith only [this]
    nlinarith only [this, h1, hksup, hC]
  · intro hsu
    have e1 : k * s ^ 2 ≤ k * s * u := by
      have := mul_le_mul_of_nonneg_left hsu.le (by positivity : 0 ≤ k * s)
      nlinarith only [this]
    have e2 : k * u ≤ k * s * u := by
      have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ k * u)
      nlinarith only [this]
    have : C * (k * s ^ 2 + k * u) * p ≤ C * (2 * (k * s * u * p)) := by
      have := mul_le_mul_of_nonneg_right (add_le_add e1 e2) hp
      have := mul_le_mul_of_nonneg_left this hC
      nlinarith only [this]
    nlinarith only [this, h2, hksup, hC]

end Hd

lemma coreset_mono {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} [NeZero k] {ε ε' : ℝ}
    (hεε : ε ≤ ε') {P Q : WSet Y} (hP : IsNonneg P) (h : IsCapCoreset k z ε P Q) :
    IsCapCoreset k z ε' P Q := by
  obtain ⟨hQ, hm, hc⟩ := h
  refine ⟨hQ, hm, fun C h hh => (hc C h hh).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hεε (capCost_nonneg' hP hh (powCost_nonneg' (z := z) C))

theorem euc_cover_coreset (hDudley : DudleyInequality) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ Kf : ℝ, 0 < Kf ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)), IsNonneg P →
      ∀ s : ℝ, (s = Real.sqrt k ∨ s = Real.sqrt (d + 1)) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ Kf * ((2 * c + 1) * (k * s) * ε⁻¹ ^ 2) *
          plog ((2 * c + 1) * (k * s) / ε) ^ (c + 2) := by
  obtain ⟨C62, hC62, h62⟩ := lemma_6_2
  obtain ⟨Kf, hKf, hKO⟩ := kmedian_of_covers hDudley C62 hC62.le
  refine ⟨C62, hC62.le, Kf, hKf, ?_⟩
  intro d k _ P hP s hs ε hε hε2
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs1 : 1 ≤ s := by
    rcases hs with rfl | rfl
    · exact Real.one_le_sqrt.2 hk1
    · exact Real.one_le_sqrt.2 (by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hss : s ^ 2 = k ∨ s ^ 2 = d + 1 := by
    rcases hs with rfl | rfl
    · left; exact Real.sq_sqrt (by linarith)
    · right; exact Real.sq_sqrt (by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hB : (k : ℝ) ≤ (2 * C62 + 1) * (k * s) := by
    have : (k:ℝ) ≤ k * s := by nlinarith only [hk1, hs1]
    nlinarith only [this, hC62, hk1, hs1]
  refine hKO (Euc d) k P hP _ hB ?_ ε hε hε2
  intro A T ω ω' α hT hα0 hα1
  have h := h62 d k P (2 ^ 1) A T ω ω' α hT hα0 hα1
  dsimp only at h
  obtain ⟨⟨N1, n1, b1⟩, ⟨N2, n2, b2⟩, ⟨N3, n3, b3⟩⟩ := h
  set p := plog ((T + ↑k) * ↑k / α) ^ C62 with hp
  have hp0 : 0 ≤ p := Real.rpow_nonneg (Hd.plog_nonneg (by positivity)) _
  set u := α⁻¹ ^ 2 with hu
  have hu1 : 1 ≤ u := one_le_pow₀ (by rw [le_inv_comm₀ (by norm_num) hα0]; simpa using hα1)
  have hdiv : ∀ L : ℝ, (2 * C62 + 1) * (k * s) * L / α ^ 2 = (2 * C62 + 1) * (k * s) * L * u := by
    intro L; rw [hu, inv_pow, div_eq_mul_inv]
  rw [show α⁻¹ ^ 4 = u ^ 2 by rw [hu]; ring] at b2
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d

  have b' : ∃ N : Finset _, IsNet (A.errVecs T ω ω') α N ∧
      Real.log N.card ≤ C62 * (k * s ^ 2 + k * u) * p := by
    rcases hss with h | h
    · refine ⟨N3, n3, b3.trans (le_of_eq ?_)⟩
      rw [h, hu]; ring
    · refine ⟨N1, n1, b1.trans ?_⟩
      rw [h]
      have : (k:ℝ) * (d + 1) ≤ k * (d + 1) + k * u := by nlinarith only [hk1, hu1]
      have := mul_le_mul_of_nonneg_right this hp0
      have := mul_le_mul_of_nonneg_left this hC62.le
      nlinarith only [this]
  obtain ⟨N', n', b''⟩ := b'
  obtain ⟨c1, c2⟩ := Hd.min_bound hC62.le (by linarith) hs1 hu1 hp0 b2 b''
  rcases le_or_gt u s with hus | hsu
  · exact ⟨N2, n2, (c1 hus).trans (le_of_eq (hdiv p).symm)⟩
  · exact ⟨N', n', (c2 hsu).trans (le_of_eq (hdiv p).symm)⟩

theorem euc_clean (hDudley : DudleyInequality) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ K : ℝ, 0 < K ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)), IsNonneg P →
      ∀ s : ℝ, (s = Real.sqrt k ∨ s = Real.sqrt (d + 1)) →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ K * (k * s * ε⁻¹ ^ 2) * plog (k * s ^ 2 / ε) ^ (c + 2) := by
  obtain ⟨c, hc, Kf, hKf, h⟩ := euc_cover_coreset hDudley
  set c3 : ℝ := Real.log (2 * c + 1 + 1) + 1 with hc3
  have hc30 : 1 ≤ c3 := by have := Real.log_nonneg (show (1:ℝ) ≤ 2 * c + 1 + 1 by linarith); linarith
  refine ⟨c, hc, Kf * (2 * c + 1) * c3 ^ (c + 2), by positivity, ?_⟩
  intro d k _ P hP s hs ε hε hε2
  obtain ⟨Q, hQ, hQs, hQz⟩ := h d k P hP s hs ε hε hε2
  refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hs1 : 1 ≤ s := by
    rcases hs with rfl | rfl
    · exact Real.one_le_sqrt.2 hk1
    · exact Real.one_le_sqrt.2 (by have : (0:ℝ) ≤ d := Nat.cast_nonneg d; linarith)
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  set x : ℝ := k * s / ε with hx
  set y : ℝ := k * s ^ 2 / ε with hy
  have hks : 1 ≤ (k:ℝ) * s := one_le_mul_of_one_le_of_one_le hk1 hs1
  have hks2 : (k:ℝ) * s ≤ k * s ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith only [hs1]) (by linarith)
  have hy2 : 2 ≤ y := by
    have : 1 ≤ (k:ℝ) * s ^ 2 := le_trans hks hks2
    rw [hy, div_eq_mul_inv]; nlinarith only [this, hei]
  have hxy : x ≤ y ^ 1 := by
    rw [pow_one, hx, hy]
    exact div_le_div_of_nonneg_right hks2 hε.le
  have hx0 : 0 ≤ x := by positivity
  have hpl := Hd.plog_pow_y (c := 2 * c + 1) le_rfl (by linarith) hx0 hxy hy2
  push_cast at hpl
  rw [← hc3] at hpl
  have e : (2 * c + 1) * (k * s) / ε = (2 * c + 1) * x := by rw [hx]; ring
  rw [e]
  have h1 : plog ((2 * c + 1) * x) ^ (c + 2) ≤ (c3 * plog y) ^ (c + 2) :=
    Real.rpow_le_rpow (Hd.plog_nonneg (by positivity)) (by linarith) (by linarith)
  rw [Real.mul_rpow (by linarith) (Hd.plog_nonneg (by linarith))] at h1
  have h0 : 0 ≤ Kf * ((2 * c + 1) * (k * s) * ε⁻¹ ^ 2) := by positivity
  calc Kf * ((2 * c + 1) * (k * s) * ε⁻¹ ^ 2) * plog ((2 * c + 1) * x) ^ (c + 2)
      ≤ Kf * ((2 * c + 1) * (k * s) * ε⁻¹ ^ 2) * (c3 ^ (c + 2) * plog y ^ (c + 2)) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by ring

theorem thm61_small (hDudley : DudleyInequality) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ K : ℝ, 0 < K ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ K * (k * Real.sqrt k * ε⁻¹ ^ 2) * plog (k / ε) ^ (c + 2) := by
  obtain ⟨c, hc, K, hK, h⟩ := euc_clean hDudley
  refine ⟨c, hc, K * 3 ^ (c + 2), by positivity, ?_⟩
  intro d k _ P hP ε hε hε2
  obtain ⟨Q, hQ, hQs, hQz⟩ := h d k P hP _ (Or.inl rfl) ε hε hε2
  refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  rw [Real.sq_sqrt (by linarith)]
  have hy2 : 2 ≤ (k:ℝ) / ε := by rw [div_eq_mul_inv]; nlinarith only [hk1, hei]
  have hxy : (k:ℝ) * k / ε ≤ ((k:ℝ) / ε) ^ 2 := by
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, sq, sq]
    have : ε⁻¹ ≤ ε⁻¹ * ε⁻¹ := by nlinarith only [hei]
    have h0 : (0:ℝ) ≤ k * k := by positivity
    calc (k:ℝ) * k * ε⁻¹ ≤ k * k * (ε⁻¹ * ε⁻¹) := mul_le_mul_of_nonneg_left this h0
      _ = k * k * (ε * ε)⁻¹ := by rw [mul_inv]
  have hpl := Hd.plog_pow_y (c := 1) (by norm_num) (by norm_num) (by positivity) hxy hy2
  rw [one_mul] at hpl
  have hl2 : Real.log ((1:ℝ) + 1) + ((2:ℕ):ℝ) ≤ 3 := by
    have := Real.log_two_lt_d9; norm_num; linarith
  have hpy := T55.plog_ge_one (by linarith : (1:ℝ) ≤ k / ε)
  have hpl' : plog ((k:ℝ) * k / ε) ≤ 3 * plog (k / ε) :=
    hpl.trans (mul_le_mul_of_nonneg_right hl2 (by linarith))
  have h1 : plog ((k:ℝ) * k / ε) ^ (c + 2) ≤ (3 * plog (k / ε)) ^ (c + 2) :=
    Real.rpow_le_rpow (Hd.plog_nonneg (by positivity)) hpl' (by linarith)
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
  have h0 : 0 ≤ K * (k * Real.sqrt k * ε⁻¹ ^ 2) := by positivity
  calc K * (k * Real.sqrt k * ε⁻¹ ^ 2) * plog ((k:ℝ) * k / ε) ^ (c + 2)
      ≤ K * (k * Real.sqrt k * ε⁻¹ ^ 2) * (3 ^ (c + 2) * plog (k / ε) ^ (c + 2)) :=
        mul_le_mul_of_nonneg_left h1 h0
    _ = _ := by ring

lemma plog_mono {a b : ℝ} (ha : 0 ≤ a) (h : a ≤ b) : plog a ≤ plog b :=
  Real.log_le_log (by linarith) (by linarith)

lemma plog_le_self {y : ℝ} (hy : 0 ≤ y) : plog y ≤ 2 + y := by
  have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + y by linarith)
  show Real.log (2 + y) ≤ 2 + y; linarith

lemma log_card_bound {K c k η ε card : ℝ} (hK : 0 < K) (hc : 0 ≤ c) (hk : 1 ≤ k)
    (hε : 0 < ε) (hε2 : ε < 1 / 2) (hη : η = ε / 10) (hcard : 1 ≤ card)
    (hS : card ≤ K * (k * Real.sqrt k * η⁻¹ ^ 2) * plog (k * k / η) ^ (c + 2)) :
    Real.log card ≤ (Real.log (2 * K * (c + 2) ^ (c + 2) + 1) + 4) *
      (Real.log (10 + 1) + 1) * plog (k / ε) := by
  have hη0 : 0 < η := by rw [hη]; positivity
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  set w : ℝ := k / η with hw
  have hηi : η⁻¹ = 10 * ε⁻¹ := by rw [hη]; field_simp
  have hwe : w = 10 * (k / ε) := by rw [hw, div_eq_mul_inv, hηi, div_eq_mul_inv]; ring
  have hkw : k ≤ w := by rw [hwe, div_eq_mul_inv]; nlinarith only [hk, hei]
  have hw2 : 2 ≤ w := by rw [hwe, div_eq_mul_inv]; nlinarith only [hk, hei]
  have hsk : Real.sqrt k ≤ k := by
    have h1 := Real.sq_sqrt (show (0:ℝ) ≤ k by linarith)
    have h2 : 1 ≤ Real.sqrt k := Real.one_le_sqrt.2 hk
    nlinarith only [h1, h2]
  have hsk0 : 0 ≤ Real.sqrt k := Real.sqrt_nonneg _
  have h1 : k * Real.sqrt k * η⁻¹ ^ 2 ≤ w ^ 2 := by
    have : k * Real.sqrt k ≤ k * k := mul_le_mul_of_nonneg_left hsk (by linarith)
    have e : w ^ 2 = k * k * η⁻¹ ^ 2 := by rw [hw, div_eq_mul_inv]; ring
    rw [e]; exact mul_le_mul_of_nonneg_right this (by positivity)
  have hkk : k * k / η = k * w := by rw [hw]; ring
  have h2 : plog (k * k / η) ^ (c + 2) ≤ (c + 2) ^ (c + 2) * (2 * w ^ 2) := by
    rw [hkk]
    refine (Hd.plog_rpow_le (by positivity) (by linarith)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : k * w ≤ w * w := mul_le_mul_of_nonneg_right hkw (by linarith)
    nlinarith only [this, hw2]
  set c7 : ℝ := 2 * K * (c + 2) ^ (c + 2) + 1 with hc7
  have hc7' : 0 ≤ 2 * K * (c + 2) ^ (c + 2) := by positivity
  have hc71 : 1 ≤ c7 := by linarith
  have hcw : card ≤ c7 * w ^ 4 := by
    have hp0 : 0 ≤ plog (k * k / η) ^ (c + 2) :=
      Real.rpow_nonneg (Hd.plog_nonneg (by positivity)) _
    have : K * (k * Real.sqrt k * η⁻¹ ^ 2) * plog (k * k / η) ^ (c + 2) ≤
        K * w ^ 2 * ((c + 2) ^ (c + 2) * (2 * w ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 hK.le) h2 hp0 (by positivity)
    have e : K * w ^ 2 * ((c + 2) ^ (c + 2) * (2 * w ^ 2)) =
        (2 * K * (c + 2) ^ (c + 2)) * w ^ 4 := by ring
    have hw4 : 0 ≤ w ^ 4 := by positivity
    nlinarith only [this, e, hS, hw4]
  have hlog : Real.log card ≤ Real.log c7 + 4 * Real.log w := by
    have e : Real.log (c7 * w ^ 4) = Real.log c7 + 4 * Real.log w := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; push_cast; ring
    rw [← e]
    exact Real.log_le_log (by linarith) hcw
  have hlw : Real.log w ≤ plog w := Real.log_le_log (by linarith) (by linarith)
  have hpw := T55.plog_ge_one (by linarith : (1:ℝ) ≤ w)
  have hlc : 0 ≤ Real.log c7 := Real.log_nonneg hc71
  have hy2 : 2 ≤ k / ε := by rw [div_eq_mul_inv]; nlinarith only [hk, hei]
  have hpw' : plog w ≤ (Real.log (10 + 1) + 1) * plog (k / ε) := by
    have := Hd.plog_pow_y (c := 10) (x := k / ε) (y := k / ε) (n := 1) le_rfl (by norm_num)
      (by linarith) (by rw [pow_one]) hy2
    rw [← hwe] at this; exact_mod_cast this
  have hA : Real.log card ≤ (Real.log c7 + 4) * plog w := by nlinarith only [hlog, hlw, hpw, hlc]
  have hA2 : 0 ≤ Real.log c7 + 4 := by linarith
  calc Real.log card ≤ (Real.log c7 + 4) * plog w := hA
    _ ≤ (Real.log c7 + 4) * ((Real.log (10 + 1) + 1) * plog (k / ε)) :=
        mul_le_mul_of_nonneg_left hpw' hA2
    _ = _ := by ring

open Classical in
set_option maxHeartbeats 4000000 in

theorem thm61_large (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) :
    ∃ cb : ℝ, 0 ≤ cb ∧ ∃ Kb : ℝ, 0 < Kb ∧ ∀ (d k : ℕ) [NeZero k] (P : WSet (Euc d)),
      IsNonneg P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ Kb * (k * ε⁻¹ ^ 3) * plog (k / ε) ^ cb := by
  obtain ⟨c, hc, K, hK, h⟩ := euc_clean hDudley
  obtain ⟨CTE, hCTE, hte⟩ := hTE
  set c8 : ℝ := (Real.log (2 * K * (c + 2) ^ (c + 2) + 1) + 4) * (Real.log (10 + 1) + 1)
    with hc8
  have hc80 : 0 ≤ c8 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 * K * (c + 2) ^ (c + 2) + 1 by
      have : 0 ≤ 2 * K * (c + 2) ^ (c + 2) := by positivity
      linarith)
    have := Real.log_nonneg (show (1:ℝ) ≤ 10 + 1 by norm_num)
    rw [hc8]; positivity
  set c9 : ℝ := CTE * c8 + 1 with hc9
  have hc91 : 1 ≤ c9 := by have : 0 ≤ CTE * c8 := by positivity
                           linarith
  set c10 : ℝ := Real.log (2000 * c9 + 1) + 4 with hc10
  have hc101 : 1 ≤ c10 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ 2000 * c9 + 1 by linarith); linarith
  set Kb : ℝ := 1000 * K * c9 * c10 ^ (c + 2) + 1 with hKb
  have hKb1 : 1 ≤ Kb := by have : 0 ≤ 1000 * K * c9 * c10 ^ (c + 2) := by positivity
                           linarith
  refine ⟨c + 3, by linarith, Kb, by linarith, ?_⟩
  intro d k _ P hP ε hε hε2
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  set η : ℝ := ε / 10 with hη
  have hη0 : 0 < η := by positivity
  have hη20 : η ≤ 1 / 20 := by rw [hη]; linarith
  have hη2 : η < 1 / 2 := by linarith
  have hηi : η⁻¹ = 10 * ε⁻¹ := by rw [hη]; field_simp
  have hy2 : 2 ≤ (k:ℝ) / ε := by rw [div_eq_mul_inv]; nlinarith only [hk1, hei]
  set Pk : ℝ := plog (k / ε) with hPk
  have hPk1 : 1 ≤ Pk := T55.plog_ge_one (by linarith)
  have hPkc : 1 ≤ Pk ^ (c + 3) := Real.one_le_rpow hPk1 (by linarith)
  have he3 : 1 ≤ ε⁻¹ ^ 3 := one_le_pow₀ (by linarith)
  have htarget : 1 ≤ Kb * (k * ε⁻¹ ^ 3) * Pk ^ (c + 3) :=
    one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hKb1 (one_le_mul_of_one_le_of_one_le hk1 he3)) hPkc
  obtain ⟨S, hSc, hSs, hSz⟩ := h d k P hP _ (Or.inl rfl) η hη0 hη2
  rw [Real.sq_sqrt (by linarith)] at hSz
  have hSnn : IsNonneg S := hSc.1
  by_cases hS2 : S.support.card < 2
  · refine ⟨S, coreset_mono (by linarith) hP hSc, hSs, ?_⟩
    have : (size S : ℝ) ≤ 1 := by
      unfold size; exact_mod_cast (by omega : S.support.card ≤ 1)
    linarith
  push_neg at hS2
  obtain ⟨m, hm, ψ, hψ⟩ := hte d S.support hS2 η hη0 hη2
  set S' := S.mapDomain ψ with hS'
  have hS'nn := mapDomain_nonneg hSnn ψ
  obtain ⟨Q', hQ'c, hQ's, hQ'z⟩ := h m k S' hS'nn _ (Or.inr rfl) η hη0 hη2
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  rw [Real.sq_sqrt (by linarith)] at hQ'z
  have hψ' : ∀ x ∈ S.support, ∀ y, dist x y ^ 1 ≤ dist (ψ x) (ψ y) ^ 1 ∧
      dist (ψ x) (ψ y) ^ 1 ≤ (1 + η) * dist x y ^ 1 := by
    intro x hx y; simp only [pow_one, dist_eq_norm]; exact hψ x hx y
  obtain ⟨Q, hQc, hQs, hQz⟩ := coreset_of_embed (lam := 1 + η) (θ := η) (by linarith)
    hη0.le ψ hSnn hψ' hQ'c hQ's
  have hθ2 : 0 ≤ (1 + η) * (1 + η) - 1 := by nlinarith only [hη0]
  have hPQ := coreset_trans hη0.le hθ2 hP hSc hQc
  refine ⟨Q, coreset_mono ?_ hP hPQ, hQs.trans hSs, ?_⟩
  · have hεη : ε = 10 * η := by rw [hη]; ring
    have h1 := mul_le_mul_of_nonneg_left hη20 hη0.le
    have h2 := mul_le_mul_of_nonneg_left hη20 (mul_nonneg hη0.le hη0.le)
    rw [hεη]
    nlinarith only [h1, h2, hη0]

  have hcard1 : (1:ℝ) ≤ S.support.card := by exact_mod_cast (by omega : 1 ≤ S.support.card)
  have hL := log_card_bound hK hc hk1 hε hε2 hη hcard1 hSz
  rw [← hc8, ← hPk] at hL
  have hm1 : (m:ℝ) + 1 ≤ c9 * η⁻¹ ^ 2 * Pk := by
    have h1 : (m:ℝ) ≤ CTE * η⁻¹ ^ 2 * (c8 * Pk) :=
      hm.trans (mul_le_mul_of_nonneg_left hL (by positivity))
    have h2 : 1 ≤ η⁻¹ ^ 2 * Pk :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by rw [hηi]; nlinarith only [hei])) hPk1
    have e : c9 * η⁻¹ ^ 2 * Pk = CTE * η⁻¹ ^ 2 * (c8 * Pk) + η⁻¹ ^ 2 * Pk := by rw [hc9]; ring
    rw [e]; linarith
  have hsq : Real.sqrt ((m:ℝ) + 1) ≤ c9 * η⁻¹ * Pk := by
    have h0 : 0 ≤ c9 * η⁻¹ * Pk := by positivity
    rw [Real.sqrt_le_left h0]
    have : c9 * η⁻¹ ^ 2 * Pk ≤ (c9 * η⁻¹ * Pk) ^ 2 := by
      have e : (c9 * η⁻¹ * Pk) ^ 2 = (c9 * Pk) * (c9 * η⁻¹ ^ 2 * Pk) := by ring
      rw [e]
      have : 1 ≤ c9 * Pk := one_le_mul_of_one_le_of_one_le hc91 hPk1
      have h3 : 0 ≤ c9 * η⁻¹ ^ 2 * Pk := by positivity
      nlinarith only [this, h3]
    linarith
  have hPk2 : Pk ≤ 2 * ((k:ℝ) / ε) := by have := plog_le_self (show (0:ℝ) ≤ k / ε by linarith)
                                         linarith
  have harg : (k:ℝ) * ((m:ℝ) + 1) / η ≤ 2000 * c9 * ((k:ℝ) / ε) ^ 4 := by
    rw [div_eq_mul_inv]
    have h1 : (k:ℝ) * ((m:ℝ) + 1) * η⁻¹ ≤ k * (c9 * η⁻¹ ^ 2 * Pk) * η⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by linarith)) (by positivity)
    have h2 : (k:ℝ) * (c9 * η⁻¹ ^ 2 * Pk) * η⁻¹ = 1000 * c9 * (k * ε⁻¹ ^ 3) * Pk := by
      rw [hηi]; ring
    have h3 : 1000 * c9 * (k * ε⁻¹ ^ 3) * Pk ≤ 1000 * c9 * (k * ε⁻¹ ^ 3) * (2 * (k / ε)) :=
      mul_le_mul_of_nonneg_left hPk2 (by positivity)
    have h4 : 1000 * c9 * (k * ε⁻¹ ^ 3) * (2 * (k / ε)) = 2000 * c9 * (k * k * ε⁻¹ ^ 4) := by
      rw [div_eq_mul_inv]; ring
    have h5 : (k:ℝ) * k * ε⁻¹ ^ 4 ≤ ((k:ℝ) / ε) ^ 4 := by
      rw [div_pow, div_eq_mul_inv, ← inv_pow]
      have : (k:ℝ) * k ≤ k ^ 4 := by
        have h := le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ k * k) (one_le_mul_of_one_le_of_one_le hk1 hk1)
        nlinarith only [h]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0:ℝ) ≤ 2000 * c9)
    linarith
  have hpl : plog ((k:ℝ) * ((m:ℝ) + 1) / η) ≤ c10 * Pk := by
    refine (plog_mono (by positivity) harg).trans ?_
    have := Hd.plog_pow_y (c := 2000 * c9) (x := ((k:ℝ) / ε) ^ 4) (y := (k:ℝ) / ε) (n := 4)
      (by norm_num) (by positivity) (by positivity) le_rfl hy2
    rw [hc10]; push_cast at this; exact this
  have hpl2 : plog ((k:ℝ) * ((m:ℝ) + 1) / η) ^ (c + 2) ≤ c10 ^ (c + 2) * Pk ^ (c + 2) := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (Hd.plog_nonneg (by positivity)) hpl (by linarith)
  have hQ'z2 : (size Q' : ℝ) ≤ K * (k * (c9 * η⁻¹ * Pk) * η⁻¹ ^ 2) * (c10 ^ (c + 2) * Pk ^ (c + 2)) := by
    refine hQ'z.trans (mul_le_mul ?_ hpl2 (Real.rpow_nonneg (Hd.plog_nonneg (by positivity)) _)
      (by positivity))
    refine mul_le_mul_of_nonneg_left ?_ hK.le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by linarith)) (by positivity)
  have hPe : Pk ^ (c + 3) = Pk * Pk ^ (c + 2) := by
    rw [show c + 3 = (c + 2) + 1 by ring, Real.rpow_add (by linarith), Real.rpow_one]; ring
  have e : K * (k * (c9 * η⁻¹ * Pk) * η⁻¹ ^ 2) * (c10 ^ (c + 2) * Pk ^ (c + 2)) =
      (1000 * K * c9 * c10 ^ (c + 2)) * (k * ε⁻¹ ^ 3) * Pk ^ (c + 3) := by
    rw [hPe, hηi]; ring
  have hfin : (1000 * K * c9 * c10 ^ (c + 2)) * (k * ε⁻¹ ^ 3) * Pk ^ (c + 3) ≤
      Kb * (k * ε⁻¹ ^ 3) * Pk ^ (c + 3) := by
    have : 0 ≤ (k * ε⁻¹ ^ 3) * Pk ^ (c + 3) := by positivity
    rw [hKb]; nlinarith only [this]
  have hQz' : (size Q : ℝ) ≤ size Q' := by exact_mod_cast hQz
  linarith

open Classical in

theorem thm61 (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ 2 * min (Real.sqrt k) ε⁻¹) * plog (k / ε) ^ C := by
  obtain ⟨ca, hca, Ka, hKa, hA⟩ := thm61_small hDudley
  obtain ⟨cb, hcb, Kb, hKb, hB⟩ := thm61_large hTE hDudley
  set C : ℝ := Ka + Kb + ca + cb + 2 with hC
  refine ⟨C, by positivity, ?_⟩
  intro d k hk P hP ε hε hε2
  haveI : NeZero k := ⟨by omega⟩
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  have hy2 : 2 ≤ (k:ℝ) / ε := by rw [div_eq_mul_inv]; nlinarith only [hk1, hei]
  have hPk1 : 1 ≤ plog (k / ε) := T55.plog_ge_one (by linarith)
  rcases le_or_gt (Real.sqrt k) ε⁻¹ with hs | hs
  · obtain ⟨Q, hQ, hQs, hQz⟩ := hA d k P hP ε hε hε2
    refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
    rw [min_eq_left hs]
    have h1 : plog (k / ε) ^ (ca + 2) ≤ plog (k / ε) ^ C :=
      Real.rpow_le_rpow_of_exponent_le hPk1 (by rw [hC]; linarith)
    have h0 : 0 ≤ k * Real.sqrt k * ε⁻¹ ^ 2 := by positivity
    have h2 : Ka * (k * Real.sqrt k * ε⁻¹ ^ 2) ≤ C * (k * ε⁻¹ ^ 2 * Real.sqrt k) := by
      rw [show (k:ℝ) * ε⁻¹ ^ 2 * Real.sqrt k = k * Real.sqrt k * ε⁻¹ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) h0
    exact mul_le_mul h2 h1 (Real.rpow_nonneg (by linarith) _) (by positivity)
  · obtain ⟨Q, hQ, hQs, hQz⟩ := hB d k P hP ε hε hε2
    refine ⟨Q, hQ, hQs, hQz.trans ?_⟩
    rw [min_eq_right hs.le]
    have h1 : plog (k / ε) ^ cb ≤ plog (k / ε) ^ C :=
      Real.rpow_le_rpow_of_exponent_le hPk1 (by rw [hC]; linarith)
    have h0 : 0 ≤ (k:ℝ) * ε⁻¹ ^ 3 := by positivity
    have h2 : Kb * (k * ε⁻¹ ^ 3) ≤ C * (k * ε⁻¹ ^ 2 * ε⁻¹) := by
      rw [show (k:ℝ) * ε⁻¹ ^ 2 * ε⁻¹ = k * ε⁻¹ ^ 3 by ring]
      exact mul_le_mul_of_nonneg_right (by rw [hC]; linarith) h0
    exact mul_le_mul h2 h1 (Real.rpow_nonneg (by linarith) _) (by positivity)

theorem theorem_6_1 (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ 2 * min (Real.sqrt k) ε⁻¹) * plog (k / ε) ^ C :=
  thm61 hTE hDudley

end CapCoreset
end

open CapCoreset
theorem solution (hTE : TerminalEmbeddingLemma) (hDudley : DudleyInequality) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d k : ℕ), 1 ≤ k → ∀ P : WSet (Euc d), IsNonneg P →
      ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ Q : WSet (Euc d), IsCapCoreset k 1 ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ C * (k * ε⁻¹ ^ 2 * min (Real.sqrt k) ε⁻¹) * plog (k / ε) ^ C := by
  exact CapCoreset.theorem_6_1 hTE hDudley
