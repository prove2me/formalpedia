-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.transfer_lemma
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:20:23.841929+00:00
-- url     : https://prove2.me/submissions/825739ed-3d78-40f5-8b5e-f7acb9a3c273

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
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

end wsum

lemma wsum_fsub (W : WSet X) (f g : X → ℝ) :
    wsum W (fun x => f x - g x) = wsum W f - wsum W g := by
  simp [wsum, mul_sub, Finset.sum_sub_distrib]

lemma wsum_const (W : WSet X) (c : ℝ) : wsum W (fun _ => c) = c * mass W := by
  simp [wsum, mass, Finset.mul_sum, mul_comm]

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

open CapCoreset
theorem solution {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι] {P Q : WSet X} (hP : IsNonneg P) (hQ : IsNonneg Q)
    (hmass : mass Q = mass P) {D : X → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i)
    {h : ι → ℝ} (hh : IsLoad P h) {OPT ε : ℝ} (hOPT : 0 < OPT)
    (hOPTle : OPT ≤ uncCost P D) (hε : 0 < ε) (hε8 : ε < 1 / 8)
    (h12 : ∀ β, |wsum Q (dualF D β) - wsum P (dualF D β)| ≤
      ε * Real.sqrt (OPT * (OPT + wsum P (assignL D β) + wsum Q (assignL D β)))) :
    |capCost Q D h - capCost P D h| ≤ 8 * ε * capCost P D h := by
  exact CapCoreset.transfer_lemma hP hQ hmass hD hh hOPT hOPTle hε hε8 h12
