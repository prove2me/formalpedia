-- Prove2me | solution 1 for JakulinBratko.eq4_conditional_mutual_information
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:33:28.771268+00:00
-- url     : https://prove2.me/submissions/d7880919-00e5-43db-a57d-dc063c99b9c4

import Definitions.hex_a0.hex_cc.Def_JakulinBratko_IsLaw
import Definitions.hex_40.hex_fe.Def_JakulinBratko_H
import Definitions.hex_b6.hex_36.Def_JakulinBratko_condI
import Definitions.hex_0a.hex_8d.Def_JakulinBratko_condEntSum
import Definitions.hex_e6.hex_2e.Def_JakulinBratko_cmiSum
import Theorems.hex_8e.hex_ad.Thm_JakulinBratko_condI_eq_alternating_sum

set_option autoImplicit false
set_option maxHeartbeats 8000000

namespace P2M09d109JakulinCMI
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma sum_marg_function (P : (∀ i, α i) → ℝ) (S : Finset ι)
    (f : (∀ i : S, α i) → ℝ) :
    (∑ s, marg P S s * f s) = ∑ a, P a * f (S.restrict a) := by
  classical
  simp only [marg, Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp

lemma H_full (P : (∀ i, α i) → ℝ) (S : Finset ι) :
    H P S = -∑ a, P a * Real.logb 2 (marg P S (S.restrict a)) := by
  exact congrArg Neg.neg (sum_marg_function P S (fun s => Real.logb 2 (marg P S s)))

lemma marg_pos_of_pos (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (S : Finset ι) (a : ∀ i, α i) (ha : 0 < P a) :
    0 < marg P S (fun i => a i) := by
  apply lt_of_lt_of_le ha
  exact Finset.single_le_sum (fun b hb => hP.1 b) (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)

lemma chain_rule (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (R Y : Finset ι) :
    condEntSum P R Y = H P (R ∪ Y) - H P Y := by
  classical
  unfold condEntSum
  rw [sum_marg_function, H_full, H_full]
  change -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i) / marg P Y (fun i => a i))) =
    -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)))
  have hsum : (∑ a, P a * Real.logb 2
      (marg P (R ∪ Y) (fun i => a i) / marg P Y (fun i => a i))) =
      (∑ a, P a * Real.logb 2 (marg P (R ∪ Y) (fun i => a i))) -
        ∑ a, P a * Real.logb 2 (marg P Y (fun i => a i)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hzero : P a = 0
    · simp [hzero]
    · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hzero)
      rw [Real.logb_div (ne_of_gt (marg_pos_of_pos P hP (R ∪ Y) a hp))
        (ne_of_gt (marg_pos_of_pos P hP Y a hp))]
      ring
  rw [hsum]
  ring

lemma cmi_entropy (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (R Y Z : Finset ι) :
    cmiSum P R Y Z = H P (R ∪ Z) + H P (Y ∪ Z) - H P Z - H P (R ∪ Y ∪ Z) := by
  classical
  unfold cmiSum
  rw [sum_marg_function, H_full, H_full, H_full, H_full]
  change (∑ a, P a * Real.logb 2 (marg P (R ∪ Y ∪ Z) (fun i => a i) * marg P Z (fun i => a i) /
    (marg P (R ∪ Z) (fun i => a i) * marg P (Y ∪ Z) (fun i => a i)))) =
      -(∑ a, P a * Real.logb 2 (marg P (R ∪ Z) (fun i => a i))) +
      -(∑ a, P a * Real.logb 2 (marg P (Y ∪ Z) (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P Z (fun i => a i))) -
      -(∑ a, P a * Real.logb 2 (marg P (R ∪ Y ∪ Z) (fun i => a i)))
  have hsum : (∑ a, P a * Real.logb 2
      (marg P (R ∪ Y ∪ Z) (fun i => a i) * marg P Z (fun i => a i) /
        (marg P (R ∪ Z) (fun i => a i) * marg P (Y ∪ Z) (fun i => a i)))) =
      (∑ a, P a * Real.logb 2 (marg P (R ∪ Y ∪ Z) (fun i => a i))) +
        (∑ a, P a * Real.logb 2 (marg P Z (fun i => a i))) -
        (∑ a, P a * Real.logb 2 (marg P (R ∪ Z) (fun i => a i))) -
        ∑ a, P a * Real.logb 2 (marg P (Y ∪ Z) (fun i => a i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hzero : P a = 0
    · simp [hzero]
    · have hp : 0 < P a := lt_of_le_of_ne (hP.1 a) (Ne.symm hzero)
      have hR := ne_of_gt (marg_pos_of_pos P hP (R ∪ Z) a hp)
      have hY := ne_of_gt (marg_pos_of_pos P hP (Y ∪ Z) a hp)
      have hZ := ne_of_gt (marg_pos_of_pos P hP Z a hp)
      have hU := ne_of_gt (marg_pos_of_pos P hP (R ∪ Y ∪ Z) a hp)
      rw [Real.logb_div (mul_ne_zero hU hZ) (mul_ne_zero hR hY),
        Real.logb_mul hU hZ, Real.logb_mul hR hY]
      ring
  rw [hsum]
  ring

end P2M09d109JakulinCMI
namespace P2M09d109JakulinCMI
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma marg_nonneg (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (S : Finset ι) (s : ∀ i : S, α i) : 0 ≤ marg P S s :=
  Finset.sum_nonneg (fun a ha => hP.1 a)

lemma marg_sum_one (P : (∀ i, α i) → ℝ) (hP : IsLaw P) (S : Finset ι) :
    (∑ s, marg P S s) = 1 := by
  have h := sum_marg_function P S (fun _ => 1)
  simpa [hP.2] using h

lemma marg_le_of_subset (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    {R S : Finset ι} (hRS : R ⊆ S) (s : ∀ i : S, α i) :
    marg P S s ≤ marg P R (Finset.restrict₂ hRS s) := by
  unfold marg
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    funext i
    exact congrFun (Finset.mem_filter.mp ha).2 ⟨i.val, hRS i.property⟩
  · intro a ha hnot
    exact hP.1 a

noncomputable def unionEquiv (R Y : Finset ι) (hRY : Disjoint R Y) :
    ((∀ i : R, α i) × (∀ i : Y, α i)) ≃ (∀ i : ↥(R ∪ Y), α i) where
  toFun := fun p i =>
    if hi : i.val ∈ R then p.1 ⟨i.val, hi⟩
    else p.2 ⟨i.val, (Finset.mem_union.mp i.property).resolve_left hi⟩
  invFun := fun z => (Finset.restrict₂ Finset.subset_union_left z,
    Finset.restrict₂ Finset.subset_union_right z)
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      change (if hi : i.val ∈ R then _ else _) = p.1 i
      rw [dif_pos i.property]
    · funext i
      have hi : i.val ∉ R := fun hi => Finset.disjoint_left.mp hRY hi i.property
      change (if hi : i.val ∈ R then _ else _) = p.2 i
      rw [dif_neg hi]
  right_inv := by
    intro z
    funext i
    change (if hi : i.val ∈ R then _ else _) = z i
    split <;> rfl


end P2M09d109JakulinCMI
namespace P2M09d109JakulinCMI
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma gibbs {Z : Type*} [Fintype Z] [DecidableEq Z] (m q : Z → ℝ)
    (hm : ∀ z : Z, 0 ≤ m z) (hq : ∀ z : Z, 0 ≤ q z) (hm1 : ∑ z : Z, m z = 1) (hq1 : ∑ z : Z, q z = 1)
    (hsupp : ∀ z : Z, 0 < m z → 0 < q z) :
    0 ≤ ∑ z : Z, m z * Real.log (m z / q z) ∧
      ((∑ z : Z, m z * Real.log (m z / q z) = 0) → m = q) := by
  classical
  have hper : ∀ z : Z, m z - q z ≤ m z * Real.log (m z / q z) := by
    intro z
    by_cases hmz : m z = 0
    · rw [hmz]
      simp only [zero_mul, zero_sub]
      linarith [hq z]
    · have hmp : 0 < m z := lt_of_le_of_ne (hm z) (Ne.symm hmz)
      have hqp : 0 < q z := hsupp z hmp
      have h1 := Real.log_le_sub_one_of_pos (div_pos hqp hmp)
      have h2 : m z * Real.log (m z / q z) = -m z * Real.log (q z / m z) := by
        rw [Real.log_div (ne_of_gt hmp) (ne_of_gt hqp)]
        rw [Real.log_div (ne_of_gt hqp) (ne_of_gt hmp)]
        ring
      have h3 : m z * (q z / m z - 1) = q z - m z := by
        field_simp [hmp]
      rw [h2]
      nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt hmp), h3]
  constructor
  · have hsum : (∑ z : Z, (m z - q z)) ≤ ∑ z : Z, m z * Real.log (m z / q z) := by
      refine Finset.sum_le_sum (fun z hz => hper z)
    rw [Finset.sum_sub_distrib, hm1, hq1] at hsum
    simpa using hsum
  · intro h
    funext z
    have hterm : m z * Real.log (m z / q z) = m z - q z := by
      have hnonneg : ∀ w : Z, 0 ≤ m w * Real.log (m w / q w) - (m w - q w) := by
        intro w
        linarith [hper w]
      have hsum0 : (∑ w : Z, (m w * Real.log (m w / q w) - (m w - q w))) = 0 := by
        rw [Finset.sum_sub_distrib, h, Finset.sum_sub_distrib, hm1, hq1]
        ring
      have hz0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w hw => hnonneg w)).mp hsum0 z (Finset.mem_univ z)
      linarith
    by_cases hmz : m z = 0
    · rw [hmz] at hterm ⊢
      linarith
    · have hmp : 0 < m z := lt_of_le_of_ne (hm z) (Ne.symm hmz)
      have hqp : 0 < q z := hsupp z hmp
      by_contra hne
      have hne' : q z / m z ≠ 1 := by
        intro hq
        apply hne
        have : q z = m z := by
          have hq1' : q z / m z * m z = 1 * m z := congrArg (fun t => t * m z) hq
          rwa [div_mul_cancel₀ (q z) hmz, one_mul] at hq1'
        exact this.symm
      have hlt := Real.log_lt_sub_one_of_pos (div_pos hqp hmp) hne'
      have h2 : m z * Real.log (m z / q z) = -m z * Real.log (q z / m z) := by
        rw [Real.log_div (ne_of_gt hmp) (ne_of_gt hqp)]
        rw [Real.log_div (ne_of_gt hqp) (ne_of_gt hmp)]
        ring
      have h3 : m z * (q z / m z - 1) = q z - m z := by
        field_simp [hmp]
      have hmul : m z * Real.log (q z / m z) < m z * (q z / m z - 1) :=
        mul_lt_mul_of_pos_left hlt hmp
      rw [h2] at hterm
      nlinarith [hterm, hmul, h3]



end P2M09d109JakulinCMI
namespace P2M09d109JakulinCMI
open JakulinBratko
open scoped BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

lemma marg_unionEquiv (P : (∀ i, α i) → ℝ) (R Z : Finset ι) (hRZ : Disjoint R Z)
    (r : ∀ i : R, α i) (z : ∀ i : Z, α i) :
    marg P (R ∪ Z) (unionEquiv R Z hRZ (r, z)) =
      ∑ a with R.restrict a = r ∧ Z.restrict a = z, P a := by
  unfold marg
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  let e := unionEquiv (α := α) R Z hRZ
  have hrestrict : e (R.restrict a, Z.restrict a) = (R ∪ Z).restrict a :=
    e.apply_symm_apply ((R ∪ Z).restrict a)
  rw [← hrestrict]
  constructor
  · intro h
    exact Prod.mk.inj (e.injective h)
  · rintro ⟨hr, hz⟩
    exact congrArg e (Prod.ext hr hz)

lemma sum_union_right_slice (P : (∀ i, α i) → ℝ) (R Z : Finset ι)
    (hRZ : Disjoint R Z) (z : ∀ i : Z, α i) :
    (∑ r : (∀ i : R, α i), marg P (R ∪ Z) (unionEquiv R Z hRZ (r, z))) =
      marg P Z z := by
  classical
  simp_rw [marg_unionEquiv]
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  unfold marg
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz : Z.restrict a = z <;> simp [hz]

noncomputable def condProduct (P : (∀ i, α i) → ℝ) (R Y Z : Finset ι)
    (f : ∀ i : ↥(R ∪ (Y ∪ Z)), α i) : ℝ :=
    marg P (R ∪ Z) (Finset.restrict₂
      (Finset.union_subset Finset.subset_union_left
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right)) f) *
      marg P (Y ∪ Z) (Finset.restrict₂ Finset.subset_union_right f) /
        marg P Z (Finset.restrict₂
          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right) f)

lemma condProduct_sum_one (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (R Y Z : Finset ι) (hRY : Disjoint R Y) (hRZ : Disjoint R Z) :
    (∑ f, condProduct P R Y Z f) = 1 := by
  classical
  have hRYZ : Disjoint R (Y ∪ Z) := Finset.disjoint_union_right.mpr ⟨hRY, hRZ⟩
  let e := unionEquiv (α := α) R (Y ∪ Z) hRYZ
  let hZu : Z ⊆ R ∪ (Y ∪ Z) :=
    Finset.Subset.trans Finset.subset_union_right Finset.subset_union_right
  let hRZu : R ∪ Z ⊆ R ∪ (Y ∪ Z) :=
    Finset.union_subset Finset.subset_union_left hZu
  have hyz (r : ∀ i : R, α i) (yz : ∀ i : ↥(Y ∪ Z), α i) :
      Finset.restrict₂ Finset.subset_union_right (e (r, yz)) = yz :=
    congrArg Prod.snd (e.left_inv (r, yz))
  have hz (r : ∀ i : R, α i) (yz : ∀ i : ↥(Y ∪ Z), α i) :
      Finset.restrict₂ hZu (e (r, yz)) = Finset.restrict₂ Finset.subset_union_right yz :=
    congrArg (Finset.restrict₂ Finset.subset_union_right) (hyz r yz)
  have hrz (r : ∀ i : R, α i) (yz : ∀ i : ↥(Y ∪ Z), α i) :
      Finset.restrict₂ hRZu (e (r, yz)) =
        unionEquiv R Z hRZ (r, Finset.restrict₂ Finset.subset_union_right yz) := by
    funext i
    change (if hi : i.val ∈ R then _ else _) = (if hi : i.val ∈ R then _ else _)
    split <;> rfl
  calc
    (∑ f, condProduct P R Y Z f) =
        ∑ p : (∀ i : R, α i) × (∀ i : ↥(Y ∪ Z), α i),
          marg P (R ∪ Z) (unionEquiv R Z hRZ
            (p.1, Finset.restrict₂ Finset.subset_union_right p.2)) *
            marg P (Y ∪ Z) p.2 /
              marg P Z (Finset.restrict₂ Finset.subset_union_right p.2) := by
      apply (Fintype.sum_equiv e _ _ ?_).symm
      intro p
      rcases p with ⟨r, yz⟩
      unfold condProduct
      rw [hyz, hz, hrz]
    _ = ∑ yz : (∀ i : ↥(Y ∪ Z), α i), marg P (Y ∪ Z) yz := by
      rw [Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro yz hyzmem
      change (∑ r, marg P (R ∪ Z) (unionEquiv R Z hRZ
          (r, Finset.restrict₂ Finset.subset_union_right yz)) * marg P (Y ∪ Z) yz /
          marg P Z (Finset.restrict₂ Finset.subset_union_right yz)) = marg P (Y ∪ Z) yz
      rw [← Finset.sum_div, ← Finset.sum_mul, sum_union_right_slice]
      by_cases hz0 : marg P Z (Finset.restrict₂ Finset.subset_union_right yz) = 0
      · have hYZ0 : marg P (Y ∪ Z) yz = 0 :=
          le_antisymm (by simpa only [hz0] using
            marg_le_of_subset P hP Finset.subset_union_right yz)
            (marg_nonneg P hP (Y ∪ Z) yz)
        simp [hz0, hYZ0]
      · field_simp
    _ = 1 := marg_sum_one P hP (Y ∪ Z)

lemma cmi_nonneg (P : (∀ i, α i) → ℝ) (hP : IsLaw P)
    (R Y Z : Finset ι) (hRY : Disjoint R Y) (hRZ : Disjoint R Z) :
    0 ≤ cmiSum P R Y Z := by
  classical
  let m := marg P (R ∪ (Y ∪ Z))
  let q := condProduct P R Y Z
  have hm (f) : 0 ≤ m f := marg_nonneg P hP _ f
  have hq (f) : 0 ≤ q f := div_nonneg
    (mul_nonneg (marg_nonneg P hP _ _) (marg_nonneg P hP _ _))
    (marg_nonneg P hP _ _)
  have hsupp (f) (hf : 0 < m f) : 0 < q f :=
    div_pos (mul_pos
      (lt_of_lt_of_le hf (marg_le_of_subset P hP _ f))
      (lt_of_lt_of_le hf (marg_le_of_subset P hP _ f)))
      (lt_of_lt_of_le hf (marg_le_of_subset P hP _ f))
  have hg := gibbs m q hm hq (marg_sum_one P hP _)
    (condProduct_sum_one P hP R Y Z hRY hRZ) hsupp
  have hC : cmiSum P R Y Z = (∑ f, m f * Real.log (m f / q f)) / Real.log 2 := by
    unfold cmiSum
    rw [sum_marg_function]
    dsimp [m, q, condProduct]
    rw [sum_marg_function, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a ha
    change P a * Real.logb 2 (marg P (R ∪ Y ∪ Z) (fun i => a i) *
      marg P Z (fun i => a i) / (marg P (R ∪ Z) (fun i => a i) *
        marg P (Y ∪ Z) (fun i => a i))) =
      (P a * Real.log (marg P (R ∪ (Y ∪ Z)) (fun i => a i) /
        (marg P (R ∪ Z) (fun i => a i) * marg P (Y ∪ Z) (fun i => a i) /
          marg P Z (fun i => a i)))) / Real.log 2
    have hAssoc : marg P (R ∪ Y ∪ Z) (fun i => a i) =
        marg P (R ∪ (Y ∪ Z)) (fun i => a i) :=
      congrArg (fun S : Finset ι => marg P S (fun i => a i)) (Finset.union_assoc R Y Z)
    rw [hAssoc, div_div_eq_mul_div]
    simp only [Real.logb]
    ring
  rw [hC]
  exact div_nonneg hg.1 (le_of_lt (Real.log_pos (by norm_num : (1 : ℝ) < 2)))

end P2M09d109JakulinCMI
open JakulinBratko P2M09d109JakulinCMI


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    (P : (∀ i, α i) → ℝ) (hP : IsLaw P) :
    (∀ R Y Z : Finset ι, Disjoint R Y → Disjoint R Z → Disjoint Y Z →
      cmiSum P R Y Z = condEntSum P R Z + condEntSum P Y Z - condEntSum P (R ∪ Y) Z ∧
      cmiSum P R Y Z = condEntSum P R Z - condEntSum P R (Y ∪ Z) ∧
      cmiSum P R Y Z = H P (R ∪ Z) + H P (Y ∪ Z) - H P Z - H P (R ∪ Y ∪ Z) ∧
      0 ≤ cmiSum P R Y Z) ∧
    ∀ A B D : ι, A ≠ B → A ≠ D → B ≠ D →
      cmiSum P {A} {B} {D} = condI P D {A, B}  := by
  classical
  constructor
  · intro R Y Z hRY hRZ hYZ
    have hcm := cmi_entropy P hP R Y Z
    have hcr := chain_rule P hP R Z
    have hcy := chain_rule P hP Y Z
    have hcu := chain_rule P hP (R ∪ Y) Z
    have hcyr := chain_rule P hP R (Y ∪ Z)
    rw [← Finset.union_assoc] at hcyr
    exact ⟨by linarith, by linarith, hcm, cmi_nonneg P hP R Y Z hRY hRZ⟩
  · intro A B D hAB hAD hBD
    have hcond := JakulinBratko.condI_eq_alternating_sum P hP D {A, B}
      (by simp [Ne.symm hAD, Ne.symm hBD])
    have hpow : ({B} : Finset ι).powerset = {∅, {B}} := by
      ext T
      simp [Finset.mem_powerset, Finset.subset_singleton_iff]
    simp [Finset.sum_powerset_insert, hpow, hAB] at hcond
    rw [cmi_entropy P hP]
    simp only [Finset.singleton_union, Finset.union_singleton,
      Finset.insert_union, Finset.union_insert, Finset.union_empty]
    simp only [Finset.insert_comm, Finset.pair_comm] at hcond ⊢
    have hperm : ({B, D, A} : Finset ι) = {A, D, B} := by
      ext i
      simp [or_comm, or_left_comm, or_assoc]
    simp only [hperm] at hcond ⊢
    linarith

#print axioms solution
