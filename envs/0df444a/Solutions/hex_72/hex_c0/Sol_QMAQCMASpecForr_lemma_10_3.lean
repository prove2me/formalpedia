-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_10_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:32:14.961167+00:00
-- url     : https://prove2.me/submissions/9294d560-33da-4441-a76b-a3f37f40cec5

import Mathlib
import Definitions.hex_af.hex_0b.Def_QMAQCMASpecForr_Boson

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace C104

variable {n : ℕ}

lemma occ_sum {k : ℕ} (u : Fock n k) : ∑ x, occ u x = k := u.2

lemma fock_ext {k : ℕ} {u v : Fock n k} (h : ∀ x, occ u x = occ v x) : u = v := by
  apply Subtype.ext
  funext x
  exact Fin.ext (h x)

lemma occ_le {k : ℕ} (u : Fock n k) (x : Cube n) : occ u x ≤ k :=
  calc occ u x ≤ ∑ z, occ u z :=
        Finset.single_le_sum (f := fun z => occ u z) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    _ = k := occ_sum u

lemma occ_add_le {k : ℕ} (u : Fock n k) {x y : Cube n} (hxy : x ≠ y) :
    occ u x + occ u y ≤ k := by
  have h := Finset.sum_le_sum_of_subset (f := fun z => occ u z)
    (Finset.subset_univ ({x, y} : Finset (Cube n)))
  rw [Finset.sum_pair hxy, occ_sum] at h
  exact h

/-- The relation "`u = v + e_y`" between occupation tuples. -/
abbrev Rel {k k' : ℕ} (y : Cube n) (u : Fock n k') (v : Fock n k) : Prop :=
  ∀ x, occ u x = occ v x + (if x = y then 1 else 0)

lemma adagM_apply {k k' : ℕ} (y : Cube n) (u : Fock n k') (v : Fock n k) :
    adagM (k := k) (k' := k') y u v =
      if Rel y u v then ((Real.sqrt ((occ v y : ℝ) + 1) : ℝ) : ℂ) else 0 := rfl

lemma aM_apply {k k' : ℕ} (y : Cube n) (v : Fock n k) (u : Fock n k') :
    aM (k := k) (k' := k') y v u =
      if Rel y u v then ((Real.sqrt ((occ v y : ℝ) + 1) : ℝ) : ℂ) else 0 := by
  unfold aM
  rw [Matrix.conjTranspose_apply, adagM_apply]
  split_ifs <;> simp [Complex.conj_ofReal]

lemma sum_ite_eq_add (f : Cube n → ℕ) (y : Cube n) :
    ∑ x, (f x + (if x = y then 1 else 0)) = ∑ x, f x + 1 := by
  rw [Finset.sum_add_distrib]
  simp

/-- `w + e_y`. -/
def addOne {k : ℕ} (w : Fock n k) (y : Cube n) : Fock n (k + 1) :=
  ⟨fun x => ⟨occ w x + (if x = y then 1 else 0), by
      have := occ_le w x
      split_ifs <;> omega⟩, by
    show ∑ x, (occ w x + (if x = y then 1 else 0)) = k + 1
    rw [sum_ite_eq_add, occ_sum]⟩

lemma occ_addOne {k : ℕ} (w : Fock n k) (y x : Cube n) :
    occ (addOne w y) x = occ w x + (if x = y then 1 else 0) := rfl

lemma rel_iff_addOne {k : ℕ} (y : Cube n) (u : Fock n (k + 1)) (w : Fock n k) :
    Rel y u w ↔ u = addOne w y := by
  constructor
  · intro h
    apply fock_ext
    intro x
    rw [h x, occ_addOne]
  · rintro rfl x
    rfl

/-- `u − e_y` (for `u_y ≥ 1`). -/
def subOne {k : ℕ} (u : Fock n k) (y : Cube n) (h : 1 ≤ occ u y) : Fock n (k - 1) :=
  ⟨fun x => ⟨occ u x - (if x = y then 1 else 0), by
      have h0 := occ_le u x
      have hk : 1 ≤ k := le_trans h (occ_le u y)
      split_ifs with hx
      · subst hx
        omega
      · have := occ_add_le u hx
        omega⟩, by
    show ∑ x, (occ u x - (if x = y then 1 else 0)) = k - 1
    have h1 : ∑ x, (occ u x - (if x = y then 1 else 0)) + 1 = k := by
      rw [← sum_ite_eq_add (fun x => occ u x - (if x = y then 1 else 0)) y]
      refine Eq.trans ?_ (occ_sum u)
      apply Finset.sum_congr rfl
      intro x _
      split_ifs with hx
      · subst hx
        omega
      · omega
    omega⟩

lemma occ_subOne {k : ℕ} (u : Fock n k) (y : Cube n) (h : 1 ≤ occ u y) (x : Cube n) :
    occ (subOne u y h) x = occ u x - (if x = y then 1 else 0) := rfl

lemma rel_iff_subOne {k : ℕ} (y : Cube n) (u : Fock n k) (v : Fock n (k - 1)) :
    Rel y u v ↔ ∃ h : 1 ≤ occ u y, v = subOne u y h := by
  constructor
  · intro hr
    have h1 : 1 ≤ occ u y := by
      have := hr y
      simp only [if_true] at this
      omega
    refine ⟨h1, ?_⟩
    apply fock_ext
    intro x
    rw [occ_subOne, hr x]
    omega
  · rintro ⟨h1, rfl⟩ x
    rw [occ_subOne]
    split_ifs with hx
    · subst hx
      omega
    · omega

/-- Sum over the unique `v = u + e_y`. -/
lemma sum_rel_left {k : ℕ} (y : Cube n) (w : Fock n k) (f : Fock n (k + 1) → ℂ) :
    ∑ u : Fock n (k + 1), (if Rel y u w then f u else 0) = f (addOne w y) := by
  rw [Finset.sum_eq_single (addOne w y)]
  · rw [if_pos ((rel_iff_addOne y _ w).mpr rfl)]
  · intro u _ hu
    rw [if_neg]
    intro hr
    exact hu ((rel_iff_addOne y u w).mp hr)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Sum over the unique `v = u − e_y`. -/
lemma sum_rel_right {k : ℕ} (y : Cube n) (u : Fock n k) (g : Fock n (k - 1) → ℂ) :
    ∑ v : Fock n (k - 1), (if Rel y u v then g v else 0) =
      if h : 1 ≤ occ u y then g (subOne u y h) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (subOne u y h)]
    · rw [if_pos ((rel_iff_subOne y u _).mpr ⟨h, rfl⟩)]
    · intro v _ hv
      rw [if_neg]
      intro hr
      obtain ⟨h', hv'⟩ := (rel_iff_subOne y u v).mp hr
      exact hv hv'
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · apply Finset.sum_eq_zero
    intro v _
    rw [if_neg]
    intro hr
    obtain ⟨h', _⟩ := (rel_iff_subOne y u v).mp hr
    exact h h'


lemma sqrt_nat_mul_self (a : ℕ) :
    ((Real.sqrt (a : ℝ) : ℝ) : ℂ) * ((Real.sqrt (a : ℝ) : ℝ) : ℂ) = (a : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg a)]
  push_cast
  rfl

/-- The canonical commutation relation `ã_x ã†_w = ã†_w ã_x + δ_{xw}` (entrywise, sector `m`). -/
lemma ccr1_entry (m : ℕ) (x w : Cube n) (u u' : Fock n m) :
    (aM (k := m) (k' := m + 1) x * adagM (k := m) (k' := m + 1) w) u u' =
      (adagM (k := m - 1) (k' := m) w * aM (k := m - 1) (k' := m) x) u u' +
        (if x = w ∧ u = u' then 1 else 0) := by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [aM_apply, adagM_apply]
  have hL : ∑ v : Fock n (m + 1),
      (if Rel x v u then ((Real.sqrt ((occ u x : ℝ) + 1) : ℝ) : ℂ) else 0) *
        (if Rel w v u' then ((Real.sqrt ((occ u' w : ℝ) + 1) : ℝ) : ℂ) else 0) =
      ((Real.sqrt ((occ u x : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel w (addOne u x) u' then ((Real.sqrt ((occ u' w : ℝ) + 1) : ℝ) : ℂ) else 0) := by
    rw [← sum_rel_left x u (fun v => ((Real.sqrt ((occ u x : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel w v u' then ((Real.sqrt ((occ u' w : ℝ) + 1) : ℝ) : ℂ) else 0))]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  have hR : ∑ v : Fock n (m - 1),
      (if Rel w u v then ((Real.sqrt ((occ v w : ℝ) + 1) : ℝ) : ℂ) else 0) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0) =
      if h : 1 ≤ occ u w then
        ((Real.sqrt ((occ (subOne u w h) w : ℝ) + 1) : ℝ) : ℂ) *
          (if Rel x u' (subOne u w h) then
            ((Real.sqrt ((occ (subOne u w h) x : ℝ) + 1) : ℝ) : ℂ) else 0)
      else 0 := by
    rw [← sum_rel_right w u (fun v => ((Real.sqrt ((occ v w : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0))]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  rw [hL, hR]
  by_cases hxw : x = w
  · subst hxw
    have hiff : Rel x (addOne u x) u' ↔ u = u' := by
      constructor
      · intro h
        apply fock_ext
        intro z
        have := h z
        rw [occ_addOne] at this
        omega
      · rintro rfl z
        rfl
    by_cases huu : u = u'
    · subst huu
      rw [if_pos (hiff.mpr rfl), if_pos ⟨rfl, rfl⟩]
      by_cases h1 : 1 ≤ occ u x
      · rw [dif_pos h1]
        have hrel : Rel x u (subOne u x h1) := by
          intro z
          rw [occ_subOne]
          split_ifs with hz
          · subst hz
            omega
          · omega
        rw [if_pos hrel, occ_subOne]
        simp only [if_true]
        have e1 : ((occ u x - 1 : ℕ) : ℝ) + 1 = (occ u x : ℝ) := by
          rw [Nat.cast_sub h1]
          push_cast
          ring
        rw [e1]
        have e2 := sqrt_nat_mul_self (occ u x + 1)
        have e3 := sqrt_nat_mul_self (occ u x)
        push_cast at e2 e3
        rw [e2, e3]
      · rw [dif_neg h1]
        have h0 : occ u x = 0 := by omega
        rw [h0]
        simp
    · rw [if_neg (fun h => huu (hiff.mp h)), if_neg (fun h => huu h.2)]
      simp only [mul_zero, add_zero]
      split_ifs with h1 h2
      · exfalso
        apply huu
        apply fock_ext
        intro z
        have := h2 z
        rw [occ_subOne] at this
        split_ifs at this with hz
        · subst hz
          omega
        · omega
      · simp
      · rfl
  · rw [if_neg (show ¬ (x = w ∧ u = u') from fun h => hxw h.1), add_zero]
    by_cases h1 : 1 ≤ occ u w
    · rw [dif_pos h1]
      have hiff : Rel w (addOne u x) u' ↔ Rel x u' (subOne u w h1) := by
        constructor
        · intro h z
          have := h z
          rw [occ_addOne] at this
          rw [occ_subOne]
          by_cases hzw : z = w
          · subst hzw
            simp only [if_true, if_neg (Ne.symm hxw)] at this ⊢
            omega
          · by_cases hzx : z = x
            · subst hzx
              simp only [if_true, if_neg hzw] at this ⊢
              omega
            · simp only [if_neg hzw, if_neg hzx] at this ⊢
              omega
        · intro h z
          have := h z
          rw [occ_subOne] at this
          rw [occ_addOne]
          by_cases hzw : z = w
          · subst hzw
            simp only [if_true, if_neg (Ne.symm hxw)] at this ⊢
            omega
          · by_cases hzx : z = x
            · subst hzx
              simp only [if_true, if_neg hzw] at this ⊢
              omega
            · simp only [if_neg hzw, if_neg hzx] at this ⊢
              omega
      by_cases hc : Rel w (addOne u x) u'
      · rw [if_pos hc, if_pos (hiff.mp hc)]
        have hw' : occ u' w + 1 = occ u w := by
          have := hc w
          rw [occ_addOne] at this
          simp only [if_true, if_neg (Ne.symm hxw)] at this
          omega
        rw [occ_subOne, occ_subOne]
        simp only [if_true, if_neg hxw, Nat.sub_zero]
        have e1 : ((occ u w - 1 : ℕ) : ℝ) + 1 = (occ u w : ℝ) := by
          rw [Nat.cast_sub h1]
          push_cast
          ring
        have e2 : ((occ u' w : ℕ) : ℝ) + 1 = (occ u w : ℝ) := by
          rw [← hw']
          push_cast
          ring
        rw [e1, e2]
        ring
      · rw [if_neg hc, if_neg (fun h => hc (hiff.mpr h))]
        simp
    · rw [dif_neg h1]
      have hc : ¬ Rel w (addOne u x) u' := by
        intro h
        have := h w
        rw [occ_addOne] at this
        simp only [if_true, if_neg (Ne.symm hxw)] at this
        omega
      rw [if_neg hc]
      simp


lemma adag_adag_entry (m : ℕ) (a b : Cube n) (u : Fock n (m + 1)) (v : Fock n (m - 1)) :
    (adagM (k := m) (k' := m + 1) a * adagM (k := m - 1) (k' := m) b) u v =
      if h : 1 ≤ occ u a then
        ((Real.sqrt ((occ (subOne u a h) a : ℝ) + 1) : ℝ) : ℂ) *
          (if Rel b (subOne u a h) v then ((Real.sqrt ((occ v b : ℝ) + 1) : ℝ) : ℂ) else 0)
      else 0 := by
  rw [Matrix.mul_apply]
  simp only [adagM_apply]
  rw [← sum_rel_right (k := m + 1) a u (fun t => ((Real.sqrt ((occ t a : ℝ) + 1) : ℝ) : ℂ) *
      (if Rel b t v then ((Real.sqrt ((occ v b : ℝ) + 1) : ℝ) : ℂ) else 0))]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp

/-- Creation operators commute: `ã†_a ã†_b = ã†_b ã†_a` (entrywise). -/
lemma ccr2_entry (m : ℕ) (a b : Cube n) (u : Fock n (m + 1)) (v : Fock n (m - 1)) :
    (adagM (k := m) (k' := m + 1) a * adagM (k := m - 1) (k' := m) b) u v =
      (adagM (k := m) (k' := m + 1) b * adagM (k := m - 1) (k' := m) a) u v := by
  rw [adag_adag_entry, adag_adag_entry]
  by_cases hab : a = b
  · subst hab
    rfl
  · -- the common condition `u = v + e_a + e_b`
    by_cases hP : ∀ z, occ u z = occ v z + (if z = a then 1 else 0) + (if z = b then 1 else 0)
    · have hua : 1 ≤ occ u a := by
        have := hP a
        simp only [if_true] at this
        omega
      have hub : 1 ≤ occ u b := by
        have := hP b
        simp only [if_true] at this
        omega
      rw [dif_pos hua, dif_pos hub]
      have hr1 : Rel b (subOne u a hua) v := by
        intro z
        rw [occ_subOne, hP z]
        split_ifs <;> omega
      have hr2 : Rel a (subOne u b hub) v := by
        intro z
        rw [occ_subOne, hP z]
        split_ifs <;> omega
      rw [if_pos hr1, if_pos hr2, occ_subOne, occ_subOne]
      simp only [if_true]
      have hva : occ u a = occ v a + 1 := by
        have := hP a
        simp only [if_true, if_neg hab] at this
        omega
      have hvb : occ u b = occ v b + 1 := by
        have := hP b
        simp only [if_true, if_neg (Ne.symm hab)] at this
        omega
      have e1 : ((occ u a - 1 : ℕ) : ℝ) + 1 = (occ v a : ℝ) + 1 := by
        rw [hva]
        push_cast
        ring
      have e2 : ((occ u b - 1 : ℕ) : ℝ) + 1 = (occ v b : ℝ) + 1 := by
        rw [hvb]
        push_cast
        ring
      rw [e1, e2]
      ring
    · have hL : ∀ h : 1 ≤ occ u a, ¬ Rel b (subOne u a h) v := by
        intro h hr
        apply hP
        intro z
        have := hr z
        rw [occ_subOne] at this
        by_cases hza : z = a
        · subst hza
          simp only [if_true, if_neg hab] at this ⊢
          omega
        · by_cases hzb : z = b
          · subst hzb
            simp only [if_true, if_neg hza] at this ⊢
            omega
          · simp only [if_neg hza, if_neg hzb] at this ⊢
            omega
      have hR : ∀ h : 1 ≤ occ u b, ¬ Rel a (subOne u b h) v := by
        intro h hr
        apply hP
        intro z
        have := hr z
        rw [occ_subOne] at this
        by_cases hza : z = a
        · subst hza
          simp only [if_true, if_neg hab] at this ⊢
          omega
        · by_cases hzb : z = b
          · subst hzb
            simp only [if_true, if_neg hza] at this ⊢
            omega
          · simp only [if_neg hza, if_neg hzb] at this ⊢
            omega
      rw [dite_eq_right_iff.mpr (fun h => by rw [if_neg (hL h), mul_zero]),
        dite_eq_right_iff.mpr (fun h => by rw [if_neg (hR h), mul_zero])]


/-- `ã_x ã†_w = ã†_w ã_x + δ_{xw}` as matrices on the `m`-boson sector. -/
lemma ccr1 (m : ℕ) (x w : Cube n) :
    aM (k := m) (k' := m + 1) x * adagM (k := m) (k' := m + 1) w =
      adagM (k := m - 1) (k' := m) w * aM (k := m - 1) (k' := m) x +
        (if x = w then (1 : Matrix (Fock n m) (Fock n m) ℂ) else 0) := by
  ext u u'
  rw [ccr1_entry, Matrix.add_apply]
  congr 1
  by_cases hxw : x = w
  · subst hxw
    simp only [true_and, if_true, Matrix.one_apply]
  · simp [hxw]

/-- `ã†_a ã†_b = ã†_b ã†_a`. -/
lemma ccr2 (m : ℕ) (a b : Cube n) :
    adagM (k := m) (k' := m + 1) a * adagM (k := m - 1) (k' := m) b =
      adagM (k := m) (k' := m + 1) b * adagM (k := m - 1) (k' := m) a := by
  ext u v
  exact ccr2_entry m a b u v

lemma neg_one_pow_card {α : Type} (s : Finset α) :
    ((-1 : ℂ) ^ s.card) = if Odd s.card then -1 else 1 := by
  split_ifs with h
  · exact h.neg_one_pow
  · rw [Nat.not_odd_iff_even] at h
    exact h.neg_one_pow

lemma sgnC_eq_prod (x y : Cube n) : sgnC x y = ∏ b, (if x b && y b then (-1 : ℂ) else 1) := by
  unfold sgnC dotC
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rw [neg_one_pow_card]
  simp only [decide_eq_true_eq]

lemma sgnC_xor (z w y : Cube n) : sgnC z (xorC w y) = sgnC z w * sgnC z y := by
  rw [sgnC_eq_prod, sgnC_eq_prod, sgnC_eq_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro b _
  unfold xorC
  cases z b <;> cases w b <;> cases y b <;> simp

lemma dotC_comm (x y : Cube n) : dotC x y = dotC y x := by
  unfold dotC
  congr 3
  ext i
  simp [Bool.and_comm]

lemma xorC_invol (y : Cube n) : Function.Involutive (fun w : Cube n => xorC w y) := by
  intro w
  funext i
  simp [xorC]

lemma adagM_same (k : ℕ) (y : Cube n) : adagM (k := k) (k' := k) y = 0 := by
  ext u v
  rw [adagM_apply, if_neg]
  · rfl
  · intro h
    have h1 : ∑ x, occ u x = ∑ x, (occ v x + (if x = y then 1 else 0)) :=
      Finset.sum_congr rfl (fun x _ => h x)
    rw [sum_ite_eq_add, occ_sum, occ_sum] at h1
    omega


/-- Orthogonality of characters: `∑_x (−1)^{x·y} = 2^n [y = 0]`. -/
lemma sum_sgnC (y : Cube n) : ∑ x : Cube n, sgnC x y = if y = zeroC n then (2 : ℂ) ^ n else 0 := by
  simp_rw [sgnC_eq_prod]
  have h := Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset Bool)
    (fun b c => if c && y b then (-1 : ℂ) else 1)
  rw [Fintype.piFinset_univ] at h
  rw [h]
  have hb : ∀ b : Fin n, (∑ c : Bool, (if c && y b then (-1 : ℂ) else 1)) =
      if y b then 0 else 2 := by
    intro b
    cases hy : y b <;> simp [hy] <;> norm_num
  simp_rw [hb]
  split_ifs with hy
  · subst hy
    simp [zeroC]
  · have : ∃ b, y b = true := by
      by_contra hc
      push Not at hc
      apply hy
      funext b
      simpa [zeroC] using hc b
    obtain ⟨b, hb⟩ := this
    apply Finset.prod_eq_zero (Finset.mem_univ b)
    simp [hb]


lemma xorC_eq_zero_iff (y y' : Cube n) : xorC y y' = zeroC n ↔ y = y' := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [xorC, zeroC] at this
    cases hy : y i <;> cases hy' : y' i <;> simp_all
  · rintro rfl
    funext i
    simp [xorC, zeroC]

lemma sum_sgnC_mul (y y' : Cube n) :
    ∑ x : Cube n, sgnC x y * sgnC x y' = if y = y' then (2 : ℂ) ^ n else 0 := by
  simp_rw [← sgnC_xor]
  rw [sum_sgnC]
  by_cases h : y = y'
  · rw [if_pos ((xorC_eq_zero_iff y y').mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((xorC_eq_zero_iff y y').mp h')), if_neg h]

lemma star_sgnC (x y : Cube n) : star (sgnC x y) = sgnC x y := by
  unfold sgnC
  split_ifs <;> simp

lemma adagP_conj {k k' : ℕ} (x : Cube n) :
    (adagP (k := k) (k' := k') x)ᴴ =
      ((Real.sqrt (2 ^ n))⁻¹ : ℂ) • ∑ y, sgnC x y • aM (k := k) (k' := k') y := by
  unfold adagP aM
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  congr 1
  · simp [Complex.star_def, Complex.conj_ofReal]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Matrix.conjTranspose_smul, star_sgnC]

lemma aM_zero_sector (y : Cube n) : aM (k := 0) (k' := 0) y = 0 := by
  ext u v
  rw [aM_apply, Matrix.zero_apply]
  rw [if_neg]
  intro hr
  have h1 := hr y
  have h2 := occ_le v y
  simp only [if_true] at h1
  have h3 := occ_le u y
  omega


/-! ## Position-space commutation relations -/

lemma adagP_conj' {k k' : ℕ} (x : Cube n) :
    (adagP (k := k) (k' := k') x)ᴴ = aP (k := k) (k' := k') x := by
  rw [adagP_conj]; rfl

lemma aP_conj {k k' : ℕ} (x : Cube n) :
    (aP (k := k) (k' := k') x)ᴴ = adagP (k := k) (k' := k') x := by
  rw [← adagP_conj', Matrix.conjTranspose_conjTranspose]

lemma sgnC_comm (x y : Cube n) : sgnC x y = sgnC y x := by
  unfold sgnC; rw [dotC_comm]

lemma prod_expand {α β γ : Type} [Fintype β] (c : ℂ) (f g : Cube n → ℂ)
    (A : Cube n → Matrix α β ℂ) (B : Cube n → Matrix β γ ℂ) :
    (c • ∑ a, f a • A a) * (c • ∑ b, g b • B b) =
      (c * c) • ∑ a, ∑ b, (f a * g b) • (A a * B b) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

lemma sum_sgnC_mul' (x y : Cube n) :
    ∑ a : Cube n, sgnC x a * sgnC y a = if x = y then (2 : ℂ) ^ n else 0 := by
  simp_rw [sgnC_comm x, sgnC_comm y]
  exact sum_sgnC_mul x y

/-- `â_x â†_y = â†_y â_x` for `x ≠ y` (sector `m`). -/
lemma pos_ccr (m : ℕ) (x y : Cube n) (hxy : x ≠ y) :
    aP (k := m) (k' := m + 1) x * adagP (k := m) (k' := m + 1) y =
      adagP (k := m - 1) (k' := m) y * aP (k := m - 1) (k' := m) x := by
  unfold aP adagP
  rw [prod_expand, prod_expand]
  congr 1
  simp_rw [ccr1, smul_add, Finset.sum_add_distrib]
  have h0 : ∑ a : Cube n, ∑ b : Cube n, (sgnC x a * sgnC y b) •
      (if a = b then (1 : Matrix (Fock n m) (Fock n m) ℂ) else 0) = 0 := by
    simp_rw [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_smul, sum_sgnC_mul', if_neg hxy, zero_smul]
  rw [h0, add_zero, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm]

lemma pos_ccr' (m : ℕ) (x y : Cube n) (hxy : x ≠ y) :
    aP (k := m + 1) (k' := m + 1 + 1) x * adagP (k := m + 1) (k' := m + 1 + 1) y =
      adagP (k := m) (k' := m + 1) y * aP (k := m) (k' := m + 1) x :=
  pos_ccr (m + 1) x y hxy

/-- Momentum annihilators commute. -/
lemma aM_comm (m : ℕ) (a b : Cube n) :
    aM (k := m) (k' := m + 1) a * aM (k := m + 1) (k' := m + 1 + 1) b =
      aM (k := m) (k' := m + 1) b * aM (k := m + 1) (k' := m + 1 + 1) a := by
  have h := ccr2 (m + 1) b a
  have h' := congrArg Matrix.conjTranspose h
  simp only [Matrix.conjTranspose_mul] at h'
  exact h'

/-- Position annihilators commute. -/
lemma aP_comm (m : ℕ) (x y : Cube n) :
    aP (k := m) (k' := m + 1) x * aP (k := m + 1) (k' := m + 1 + 1) y =
      aP (k := m) (k' := m + 1) y * aP (k := m + 1) (k' := m + 1 + 1) x := by
  unfold aP
  rw [prod_expand, prod_expand]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [aM_comm, mul_comm]

lemma aP_zero_sector (y : Cube n) : aP (k := 0) (k' := 0) y = 0 := by
  unfold aP
  simp [aM_zero_sector]

lemma aP_zero_sector' (y : Cube n) : aP (k := 0 - 1) (k' := 0) y = 0 := aP_zero_sector y

/-! ## Products of annihilators between sectors -/

/-- The "identity" between the sectors `j` and `k` (zero unless `j = k`). -/
def idS (j k : ℕ) : Matrix (Fock n j) (Fock n k) ℂ :=
  fun u w => if ∀ x, occ u x = occ w x then 1 else 0

lemma idS_self (j : ℕ) : (idS j j : Matrix (Fock n j) (Fock n j) ℂ) = 1 := by
  ext u w
  unfold idS
  rw [Matrix.one_apply]
  by_cases h : u = w
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (fock_ext h')

lemma idS_ne {j k : ℕ} (h : j ≠ k) : (idS j k : Matrix (Fock n j) (Fock n k) ℂ) = 0 := by
  ext u w
  unfold idS
  rw [if_neg, Matrix.zero_apply]
  intro h'
  apply h
  rw [← occ_sum u, ← occ_sum w]
  exact Finset.sum_congr rfl (fun x _ => h' x)

/-- `â_{z 0} â_{z 1} ⋯ â_{z (v-1)}` from sector `k` to sector `j`. -/
noncomputable def annT : (v : ℕ) → (Fin v → Cube n) → (j k : ℕ) → Matrix (Fock n j) (Fock n k) ℂ
  | 0, _, j, k => idS j k
  | v + 1, z, j, k => aP (k := j) (k' := j + 1) (z 0) * annT v (Fin.tail z) (j + 1) k

/-- The same with momentum annihilators. -/
noncomputable def annMT : (v : ℕ) → (Fin v → Cube n) → (j k : ℕ) → Matrix (Fock n j) (Fock n k) ℂ
  | 0, _, j, k => idS j k
  | v + 1, z, j, k => aM (k := j) (k' := j + 1) (z 0) * annMT v (Fin.tail z) (j + 1) k

/-- (L1) moving an annihilator from the right end to the left end. -/
lemma annT_aP (v : ℕ) : ∀ (z : Fin v → Cube n) (j k : ℕ) (y : Cube n),
    annT v z j k * aP (k := k) (k' := k + 1) y =
      aP (k := j) (k' := j + 1) y * annT v z (j + 1) (k + 1) := by
  induction v with
  | zero =>
    intro z j k y
    simp only [annT]
    by_cases h : j = k
    · subst h
      rw [idS_self, idS_self, Matrix.one_mul, Matrix.mul_one]
    · rw [idS_ne h, idS_ne (by omega : j + 1 ≠ k + 1), Matrix.zero_mul, Matrix.mul_zero]
  | succ v ih =>
    intro z j k y
    simp only [annT]
    rw [Matrix.mul_assoc, ih, ← Matrix.mul_assoc, aP_comm, Matrix.mul_assoc]

/-- (L2) moving an annihilator `â_y` past creators `â†_{z i}`, `y ∉ z`. -/
lemma aP_annT_conj (v : ℕ) : ∀ (z : Fin v → Cube n) (y : Cube n), (∀ i, y ≠ z i) →
    ∀ (j k : ℕ), k = j + v →
    aP (k := k) (k' := k + 1) y * (annT v z (j + 1) (k + 1))ᴴ =
      (annT v z j k)ᴴ * aP (k := j) (k' := j + 1) y := by
  induction v with
  | zero =>
    intro z y _ j k hk
    simp only [Nat.add_zero] at hk
    subst hk
    simp only [annT]
    rw [idS_self, idS_self, Matrix.conjTranspose_one, Matrix.conjTranspose_one, Matrix.mul_one,
      Matrix.one_mul]
  | succ v ih =>
    intro z y hy j k hk
    simp only [annT, Matrix.conjTranspose_mul, aP_conj]
    have ih' := ih (Fin.tail z) y (fun i => hy i.succ) (j + 1) k (by omega)
    rw [← Matrix.mul_assoc, ih', Matrix.mul_assoc, pos_ccr' j y (z 0) (hy 0), Matrix.mul_assoc]

/-- (L2b) `â_y` annihilates `â†_{z} |vac⟩` when `y ∉ z`. -/
lemma aP_annT_conj_zero (v : ℕ) (z : Fin v → Cube n) (y : Cube n) (hy : ∀ i, y ≠ z i) :
    aP (k := v - 1) (k' := v) y * (annT v z 0 v)ᴴ = 0 := by
  cases v with
  | zero =>
    show aP (k := 0) (k' := 0) y * _ = 0
    rw [aP_zero_sector, Matrix.zero_mul]
  | succ v =>
    show aP (k := v) (k' := v + 1) y * (aP (k := 0) (k' := 0 + 1) (z 0) *
      annT v (Fin.tail z) (0 + 1) (v + 1))ᴴ = 0
    rw [Matrix.conjTranspose_mul, aP_conj, ← Matrix.mul_assoc,
      aP_annT_conj v (Fin.tail z) y (fun i => hy i.succ) 0 v (by omega), Matrix.mul_assoc,
      pos_ccr 0 y (z 0) (hy 0)]
    rw [aP_zero_sector', Matrix.mul_zero, Matrix.mul_zero]

lemma nPprod_zero {ℓ : ℕ} (z : Fin 0 → Cube n) : nPprod (ℓ := ℓ) z = 1 := by
  simp [nPprod]

lemma nPprod_succ {ℓ v : ℕ} (z : Fin (v + 1) → Cube n) :
    nPprod (ℓ := ℓ) z = nP (ℓ := ℓ) (z 0) * nPprod (ℓ := ℓ) (Fin.tail z) := by
  unfold nPprod
  rw [List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
  rfl

/-- Normal ordering: for distinct `z`, `n̂_{z₁} ⋯ n̂_{z_v} = (â_{z₁} ⋯ â_{z_v})† (â_{z₁} ⋯ â_{z_v})`. -/
lemma normal_order (v : ℕ) : ∀ (z : Fin v → Cube n), Function.Injective z →
    (∀ (j ℓ : ℕ), ℓ = j + v → nPprod (ℓ := ℓ) z = (annT v z j ℓ)ᴴ * annT v z j ℓ) ∧
    (∀ ℓ : ℕ, ℓ < v → nPprod (ℓ := ℓ) z = 0) := by
  induction v with
  | zero =>
    intro z _
    refine ⟨?_, fun ℓ h => absurd h (Nat.not_lt_zero _)⟩
    intro j ℓ hℓ
    simp only [Nat.add_zero] at hℓ
    subst hℓ
    rw [nPprod_zero]
    simp only [annT]
    rw [idS_self, Matrix.conjTranspose_one, Matrix.mul_one]
  | succ v ih =>
    intro z hz
    have htail : Function.Injective (Fin.tail z) := by
      intro a b h
      exact Fin.succ_injective _ (hz h)
    have hy : ∀ i : Fin v, z 0 ≠ Fin.tail z i := by
      intro i h
      exact Fin.succ_ne_zero i (hz h).symm
    obtain ⟨ihP, ihQ⟩ := ih (Fin.tail z) htail
    refine ⟨?_, ?_⟩
    · intro j ℓ hℓ
      subst hℓ
      rw [nPprod_succ, ihP (j + 1) (j + (v + 1)) (by omega)]
      show adagP (k := j + v) (k' := j + v + 1) (z 0) * aP (k := j + v) (k' := j + v + 1) (z 0) *
          ((annT v (Fin.tail z) (j + 1) (j + v + 1))ᴴ * annT v (Fin.tail z) (j + 1) (j + v + 1)) =
        (aP (k := j) (k' := j + 1) (z 0) * annT v (Fin.tail z) (j + 1) (j + v + 1))ᴴ *
          (aP (k := j) (k' := j + 1) (z 0) * annT v (Fin.tail z) (j + 1) (j + v + 1))
      have key : (aP (k := j) (k' := j + 1) (z 0) * annT v (Fin.tail z) (j + 1) (j + v + 1))ᴴ =
          adagP (k := j + v) (k' := j + v + 1) (z 0) * (annT v (Fin.tail z) j (j + v))ᴴ := by
        rw [← annT_aP, Matrix.conjTranspose_mul, aP_conj]
      rw [key, Matrix.mul_assoc, ← Matrix.mul_assoc (aP (k := j + v) (k' := j + v + 1) (z 0)),
        aP_annT_conj v (Fin.tail z) (z 0) hy j (j + v) rfl]
      simp only [Matrix.mul_assoc]
    · intro ℓ hℓ
      rw [nPprod_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with h | h
      · rw [ihQ ℓ h, Matrix.mul_zero]
      · subst h
        rw [ihP 0 ℓ (by omega)]
        show adagP (k := ℓ - 1) (k' := ℓ) (z 0) * aP (k := ℓ - 1) (k' := ℓ) (z 0) *
          ((annT ℓ (Fin.tail z) 0 ℓ)ᴴ * annT ℓ (Fin.tail z) 0 ℓ) = 0
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (aP (k := ℓ - 1) (k' := ℓ) (z 0)),
          aP_annT_conj_zero ℓ (Fin.tail z) (z 0) hy, Matrix.zero_mul, Matrix.mul_zero]


/-! ## Expansion into momentum annihilators and entry bounds -/

lemma annT_expand (v : ℕ) : ∀ (z : Fin v → Cube n) (j k : ℕ),
    annT v z j k = ((Real.sqrt (2 ^ n))⁻¹ : ℂ) ^ v •
      ∑ β : Fin v → Cube n, (∏ i, sgnC (z i) (β i)) • annMT v β j k := by
  induction v with
  | zero =>
    intro z j k
    simp [annT, annMT]
  | succ v ih =>
    intro z j k
    simp only [annT, annMT]
    rw [ih]
    unfold aP
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul, pow_succ',
      ← (Fin.consEquiv (fun _ => Cube n)).sum_comp, Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro β' _
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      Fin.tail_cons, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rfl

lemma cnt_succ {v : ℕ} (β : Fin (v + 1) → Cube n) (x : Cube n) :
    cnt β x = (if β 0 = x then 1 else 0) + cnt (Fin.tail β) x := by
  unfold cnt
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  rfl

lemma cnt_zero (β : Fin 0 → Cube n) (x : Cube n) : cnt β x = 0 := by
  unfold cnt
  simp

lemma annMT_succ_apply {v : ℕ} (β : Fin (v + 1) → Cube n) (j k : ℕ) (m : Fock n j)
    (w : Fock n k) :
    annMT (v + 1) β j k m w = ((Real.sqrt ((occ m (β 0) : ℝ) + 1) : ℝ) : ℂ) *
      annMT v (Fin.tail β) (j + 1) k (addOne m (β 0)) w := by
  simp only [annMT]
  rw [Matrix.mul_apply]
  simp only [aM_apply]
  rw [← sum_rel_left (β 0) m (fun m' => ((Real.sqrt ((occ m (β 0) : ℝ) + 1) : ℝ) : ℂ) *
      annMT v (Fin.tail β) (j + 1) k m' w)]
  apply Finset.sum_congr rfl
  intro m' _
  split_ifs <;> simp

/-- (P1) support of the momentum annihilation product. -/
lemma annMT_support (v : ℕ) : ∀ (β : Fin v → Cube n) (j k : ℕ) (m : Fock n j) (w : Fock n k),
    annMT v β j k m w ≠ 0 → ∀ x, occ w x = occ m x + cnt β x := by
  induction v with
  | zero =>
    intro β j k m w h x
    simp only [annMT, idS] at h
    rw [cnt_zero, Nat.add_zero]
    split_ifs at h with h1
    · exact (h1 x).symm
    · exact absurd rfl h
  | succ v ih =>
    intro β j k m w h x
    rw [annMT_succ_apply] at h
    have h2 : annMT v (Fin.tail β) (j + 1) k (addOne m (β 0)) w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h
      exact h rfl
    have := ih (Fin.tail β) (j + 1) k (addOne m (β 0)) w h2 x
    rw [occ_addOne] at this
    rw [this, cnt_succ]
    by_cases hx : x = β 0
    · subst hx
      simp
      omega
    · rw [if_neg hx, if_neg (Ne.symm hx)]
      omega

/-- (P2) size of an entry of the momentum annihilation product. -/
lemma annMT_norm_le (v : ℕ) : ∀ (β : Fin v → Cube n) (j k : ℕ) (m : Fock n j) (w : Fock n k),
    ‖annMT v β j k m w‖ ≤ ∏ i, Real.sqrt (occ w (β i) : ℝ) := by
  induction v with
  | zero =>
    intro β j k m w
    simp only [annMT, idS, Finset.univ_eq_empty, Finset.prod_empty]
    split_ifs <;> simp
  | succ v ih =>
    intro β j k m w
    rw [annMT_succ_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Fin.prod_univ_succ]
    by_cases h0 : annMT v (Fin.tail β) (j + 1) k (addOne m (β 0)) w = 0
    · rw [h0, norm_zero, mul_zero]
      exact mul_nonneg (Real.sqrt_nonneg _) (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))
    · have hs := annMT_support v (Fin.tail β) (j + 1) k (addOne m (β 0)) w h0 (β 0)
      rw [occ_addOne, if_pos rfl] at hs
      have h1 : Real.sqrt ((occ m (β 0) : ℝ) + 1) ≤ Real.sqrt (occ w (β 0) : ℝ) := by
        apply Real.sqrt_le_sqrt
        have : occ m (β 0) + 1 ≤ occ w (β 0) := by omega
        exact_mod_cast this
      exact mul_le_mul h1 (ih (Fin.tail β) (j + 1) k (addOne m (β 0)) w) (norm_nonneg _)
        (Real.sqrt_nonneg _)

lemma norm_prod_sgnC {v : ℕ} (z β : Fin v → Cube n) : ‖∏ i, sgnC (z i) (β i)‖ = 1 := by
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  unfold sgnC
  split_ifs <;> simp

lemma norm_cc : ‖((Real.sqrt (2 ^ n))⁻¹ : ℂ)‖ = (Real.sqrt (2 ^ n))⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma annT_entry_le (v : ℕ) (z : Fin v → Cube n) (j k : ℕ) (m : Fock n j) (w : Fock n k) :
    ‖annT v z j k m w‖ ≤ (Real.sqrt (2 ^ n))⁻¹ ^ v * ∑ β : Fin v → Cube n, ‖annMT v β j k m w‖ := by
  rw [annT_expand, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul, norm_pow, norm_cc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro β _
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_prod_sgnC, one_mul]

/-- `‖(B†B)_{uw}‖ ≤ 2^{-nv} ∑_{α,β} ∑_m |A_α(m,u)| |A_β(m,w)|`. -/
lemma entry_le (v : ℕ) (z : Fin v → Cube n) (j ℓ : ℕ) (u w : Fock n ℓ) :
    ‖((annT v z j ℓ)ᴴ * annT v z j ℓ) u w‖ ≤
      ((2 : ℝ) ^ n)⁻¹ ^ v * ∑ α : Fin v → Cube n, ∑ β : Fin v → Cube n, ∑ m : Fock n j,
        ‖annMT v α j ℓ m u‖ * ‖annMT v β j ℓ m w‖ := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have hc : ((2 : ℝ) ^ n)⁻¹ ^ v = (Real.sqrt (2 ^ n))⁻¹ ^ v * (Real.sqrt (2 ^ n))⁻¹ ^ v := by
    rw [← mul_pow, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [hc]
  have h1 : ∀ m : Fock n j, ‖(annT v z j ℓ)ᴴ u m * annT v z j ℓ m w‖ ≤
      ((Real.sqrt (2 ^ n))⁻¹ ^ v * ∑ α : Fin v → Cube n, ‖annMT v α j ℓ m u‖) *
      ((Real.sqrt (2 ^ n))⁻¹ ^ v * ∑ β : Fin v → Cube n, ‖annMT v β j ℓ m w‖) := by
    intro m
    rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
    exact mul_le_mul (annT_entry_le v z j ℓ m u) (annT_entry_le v z j ℓ m w) (norm_nonneg _)
      (by positivity)
  refine (Finset.sum_le_sum (fun m _ => h1 m)).trans (le_of_eq ?_)
  have h2 : ∀ m : Fock n j,
      ((Real.sqrt (2 ^ n))⁻¹ ^ v * ∑ α : Fin v → Cube n, ‖annMT v α j ℓ m u‖) *
      ((Real.sqrt (2 ^ n))⁻¹ ^ v * ∑ β : Fin v → Cube n, ‖annMT v β j ℓ m w‖) =
      (Real.sqrt (2 ^ n))⁻¹ ^ v * (Real.sqrt (2 ^ n))⁻¹ ^ v *
        ∑ α : Fin v → Cube n, ∑ β : Fin v → Cube n, ‖annMT v α j ℓ m u‖ * ‖annMT v β j ℓ m w‖ := by
    intro m
    rw [mul_mul_mul_comm, Finset.sum_mul_sum]
  simp_rw [h2]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro α _
  rw [Finset.sum_comm]

/-! ## Combinatorics of the expansion -/

/-- `u − cnt α = w − cnt β` for some intermediate tuple `m` in sector `j`. -/
def Cond {v ℓ : ℕ} (j : ℕ) (u w : Fock n ℓ) (α β : Fin v → Cube n) : Prop :=
  ∃ m : Fock n j, (∀ x, occ u x = occ m x + cnt α x) ∧ (∀ x, occ w x = occ m x + cnt β x)

lemma pair_le (v j ℓ : ℕ) (u w : Fock n ℓ) (α β : Fin v → Cube n) :
    ∑ m : Fock n j, ‖annMT v α j ℓ m u‖ * ‖annMT v β j ℓ m w‖ ≤
      if Cond j u w α β then
        (∏ i, Real.sqrt (occ u (α i) : ℝ)) * (∏ i, Real.sqrt (occ w (β i) : ℝ))
      else 0 := by
  by_cases h : ∃ m : Fock n j, annMT v α j ℓ m u ≠ 0 ∧ annMT v β j ℓ m w ≠ 0
  · obtain ⟨m₀, h1, h2⟩ := h
    have hc : Cond j u w α β :=
      ⟨m₀, annMT_support v α j ℓ m₀ u h1, annMT_support v β j ℓ m₀ w h2⟩
    rw [if_pos hc, Finset.sum_eq_single m₀]
    · exact mul_le_mul (annMT_norm_le v α j ℓ m₀ u) (annMT_norm_le v β j ℓ m₀ w) (norm_nonneg _)
        (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))
    · intro m _ hm
      by_cases h3 : annMT v α j ℓ m u = 0
      · rw [h3, norm_zero, zero_mul]
      · exfalso
        apply hm
        apply fock_ext
        intro x
        have e1 := annMT_support v α j ℓ m u h3 x
        have e2 := annMT_support v α j ℓ m₀ u h1 x
        omega
    · intro hm
      exact absurd (Finset.mem_univ _) hm
  · push_neg at h
    have h0 : ∑ m : Fock n j, ‖annMT v α j ℓ m u‖ * ‖annMT v β j ℓ m w‖ = 0 := by
      apply Finset.sum_eq_zero
      intro m _
      by_cases h3 : annMT v α j ℓ m u = 0
      · rw [h3, norm_zero, zero_mul]
      · rw [h m h3, norm_zero, mul_zero]
    rw [h0]
    split_ifs
    · exact mul_nonneg (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))
        (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))
    · exact le_rfl

lemma cond_pos {v j ℓ : ℕ} {u w : Fock n ℓ} {α β : Fin v → Cube n} (h : Cond j u w α β)
    (i : Fin v) : 0 < occ u (α i) := by
  obtain ⟨m, h1, _⟩ := h
  rw [h1 (α i)]
  have : 0 < cnt α (α i) := by
    unfold cnt
    apply Finset.card_pos.mpr
    exact ⟨i, by simp⟩
  omega

lemma cond_eq {v j ℓ : ℕ} {u w : Fock n ℓ} {α β : Fin v → Cube n} (h : Cond j u w α β)
    (x : Cube n) : occ u x + cnt β x = occ w x + cnt α x := by
  obtain ⟨m, h1, h2⟩ := h
  rw [h1 x, h2 x]
  ring

lemma sum_cnt {v : ℕ} (α : Fin v → Cube n) : ∑ x, cnt α x = v := by
  unfold cnt
  rw [← Finset.card_eq_sum_card_fiberwise (fun i _ => Finset.mem_univ (α i))]
  simp

lemma cnt_zero_add_nz {v : ℕ} (α : Fin v → Cube n) :
    cnt α (zeroC n) + (Finset.univ.filter fun i => ¬ α i = zeroC n).card = v := by
  unfold cnt
  rw [Finset.card_filter_add_card_filter_not]
  simp

lemma sum_erase_cnt {v : ℕ} (α : Fin v → Cube n) :
    ∑ x ∈ Finset.univ.erase (zeroC n), cnt α x =
      (Finset.univ.filter fun i => ¬ α i = zeroC n).card := by
  have h1 := Finset.add_sum_erase (Finset.univ : Finset (Cube n)) (fun x => cnt α x)
    (Finset.mem_univ (zeroC n))
  rw [sum_cnt] at h1
  have h2 := cnt_zero_add_nz α
  omega

lemma l1_le {v j ℓ : ℕ} {u w : Fock n ℓ} {α β : Fin v → Cube n} (h : Cond j u w α β) :
    l1dist u w ≤ 2 * ((Finset.univ.filter fun i => ¬ α i = zeroC n).card +
      (Finset.univ.filter fun i => ¬ β i = zeroC n).card) ∧ l1dist u w ≤ 2 * v := by
  have hF : ∀ x, Int.natAbs ((occ u x : ℤ) - (occ w x : ℤ)) ≤ cnt α x + cnt β x := by
    intro x
    have := cond_eq h x
    omega
  constructor
  · unfold l1dist
    rw [← Finset.add_sum_erase (Finset.univ : Finset (Cube n)) _ (Finset.mem_univ (zeroC n))]
    have h1 : ∑ x ∈ Finset.univ.erase (zeroC n), Int.natAbs ((occ u x : ℤ) - (occ w x : ℤ)) ≤
        ∑ x ∈ Finset.univ.erase (zeroC n), (cnt α x + cnt β x) :=
      Finset.sum_le_sum (fun x _ => hF x)
    rw [Finset.sum_add_distrib, sum_erase_cnt, sum_erase_cnt] at h1
    have h0 := cond_eq h (zeroC n)
    have ha := cnt_zero_add_nz α
    have hb := cnt_zero_add_nz β
    have h00 : Int.natAbs ((occ u (zeroC n) : ℤ) - (occ w (zeroC n) : ℤ)) ≤
        (Finset.univ.filter fun i => ¬ α i = zeroC n).card +
          (Finset.univ.filter fun i => ¬ β i = zeroC n).card := by
      omega
    omega
  · unfold l1dist
    have h1 : ∑ x, Int.natAbs ((occ u x : ℤ) - (occ w x : ℤ)) ≤ ∑ x, (cnt α x + cnt β x) :=
      Finset.sum_le_sum (fun x _ => hF x)
    rw [Finset.sum_add_distrib, sum_cnt, sum_cnt] at h1
    omega

lemma card_cnt_le {v : ℕ} (κ : Cube n → ℕ) :
    (Finset.univ.filter fun β : Fin v → Cube n => ∀ x, cnt β x = κ x).card ≤ v.factorial := by
  by_cases hne : (Finset.univ.filter fun β : Fin v → Cube n => ∀ x, cnt β x = κ x).Nonempty
  · obtain ⟨β₀, hβ₀⟩ := hne
    rw [Finset.mem_filter] at hβ₀
    calc _ ≤ (Finset.univ.image fun σ : Equiv.Perm (Fin v) => β₀ ∘ σ).card := by
          apply Finset.card_le_card
          intro β hβ
          rw [Finset.mem_filter] at hβ
          rw [Finset.mem_image]
          have hfib : ∀ x, Fintype.card {i // β i = x} = Fintype.card {i // β₀ i = x} := by
            intro x
            rw [Fintype.card_subtype, Fintype.card_subtype]
            have h1 := hβ.2 x
            have h2 := hβ₀.2 x
            unfold cnt at h1 h2
            rw [h1, h2]
          let e : ∀ x, {i // β i = x} ≃ {i // β₀ i = x} := fun x =>
            Fintype.equivOfCardEq (hfib x)
          refine ⟨Equiv.ofFiberEquiv e, Finset.mem_univ _, ?_⟩
          funext i
          exact Equiv.ofFiberEquiv_map e i
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin v))).card := Finset.card_image_le
      _ = v.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma count_le (v j ℓ : ℕ) (u w : Fock n ℓ) (S : Finset (Cube n))
    (hS : ∀ x, 0 < occ u x → x ∈ S)
    (P : (Fin v → Cube n) → (Fin v → Cube n) → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hP : ∀ α β, Cond j u w α β → P α β ≤ M) :
    ∑ α : Fin v → Cube n, ∑ β : Fin v → Cube n, (if Cond j u w α β then P α β else 0) ≤
      M * ((S.card : ℝ) ^ v * v.factorial) := by
  have hβ : ∀ α : Fin v → Cube n,
      ∑ β : Fin v → Cube n, (if Cond j u w α β then P α β else 0) ≤
        if α ∈ Fintype.piFinset (fun _ => S) then M * v.factorial else 0 := by
    intro α
    have hsub : (Finset.univ.filter fun β => Cond j u w α β) ⊆
        Finset.univ.filter fun β : Fin v → Cube n =>
          ∀ x, cnt β x = occ w x + cnt α x - occ u x := by
      intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ ⊢
      intro x
      have := cond_eq hβ x
      omega
    have hcard := (Finset.card_le_card hsub).trans (card_cnt_le _)
    calc ∑ β, (if Cond j u w α β then P α β else 0)
        ≤ ∑ β, (if Cond j u w α β then M else 0) := by
          apply Finset.sum_le_sum
          intro β _
          split_ifs with hc
          · exact hP α β hc
          · exact le_rfl
      _ = M * ((Finset.univ.filter fun β => Cond j u w α β).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            mul_comm]
      _ ≤ _ := by
          split_ifs with hα
          · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hM
          · have : (Finset.univ.filter fun β => Cond j u w α β) = ∅ := by
              apply Finset.filter_false_of_mem
              intro β _ hc
              apply hα
              rw [Fintype.mem_piFinset]
              intro i
              exact hS _ (cond_pos hc i)
            rw [this, Finset.card_empty, Nat.cast_zero, mul_zero]
  calc _ ≤ ∑ α : Fin v → Cube n,
          (if α ∈ Fintype.piFinset (fun _ => S) then M * v.factorial else 0) :=
        Finset.sum_le_sum (fun α _ => hβ α)
    _ = M * v.factorial * (Fintype.piFinset (fun _ : Fin v => S)).card := by
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ = M * ((S.card : ℝ) ^ v * v.factorial) := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        push_cast
        ring

/-! ## Size of a term -/

lemma prod_le_split {v : ℕ} (f : Fin v → ℕ) (ℓ r : ℕ) (T : Finset (Fin v))
    (hf : ∀ i, f i ≤ ℓ) (hT : ∀ i ∈ T, f i ≤ r) : ∏ i, f i ≤ r ^ T.card * ℓ ^ (v - T.card) := by
  rw [← Finset.prod_mul_prod_compl T]
  apply Nat.mul_le_mul
  · exact Finset.prod_le_pow_card T f r hT
  · have := Finset.prod_le_pow_card Tᶜ f ℓ (fun i _ => hf i)
    rwa [Finset.card_compl, Fintype.card_fin] at this

lemma mag_le {v : ℕ} (f g : Fin v → ℕ) (ℓ r d : ℕ) (Tf Tg : Finset (Fin v))
    (hf : ∀ i, f i ≤ ℓ) (hg : ∀ i, g i ≤ ℓ) (hTf : ∀ i ∈ Tf, f i ≤ r) (hTg : ∀ i ∈ Tg, g i ≤ r)
    (hd : d ≤ Tf.card + Tg.card) (hdv : d ≤ v) :
    (∏ i, f i) * (∏ i, g i) ≤ ℓ ^ (2 * v - d) * r ^ d := by
  by_cases hrl : r ≤ ℓ
  · have h1 := prod_le_split f ℓ r Tf hf hTf
    have h2 := prod_le_split g ℓ r Tg hg hTg
    have ha : Tf.card ≤ v := by simpa using Finset.card_le_univ Tf
    have hb : Tg.card ≤ v := by simpa using Finset.card_le_univ Tg
    obtain ⟨e, he⟩ : ∃ e, Tf.card + Tg.card = d + e := ⟨Tf.card + Tg.card - d, by omega⟩
    have hv : e + ((v - Tf.card) + (v - Tg.card)) = 2 * v - d := by omega
    calc (∏ i, f i) * (∏ i, g i)
        ≤ (r ^ Tf.card * ℓ ^ (v - Tf.card)) * (r ^ Tg.card * ℓ ^ (v - Tg.card)) :=
          Nat.mul_le_mul h1 h2
      _ = r ^ (Tf.card + Tg.card) * ℓ ^ ((v - Tf.card) + (v - Tg.card)) := by ring
      _ = r ^ d * (r ^ e * ℓ ^ ((v - Tf.card) + (v - Tg.card))) := by rw [he]; ring
      _ ≤ r ^ d * (ℓ ^ e * ℓ ^ ((v - Tf.card) + (v - Tg.card))) := by
          apply Nat.mul_le_mul_left
          apply Nat.mul_le_mul_right
          exact Nat.pow_le_pow_left hrl e
      _ = ℓ ^ (2 * v - d) * r ^ d := by rw [← pow_add, hv]; ring
  · push_neg at hrl
    have h1 : ∏ i, f i ≤ ℓ ^ v := by
      simpa using Finset.prod_le_pow_card Finset.univ f ℓ (fun i _ => hf i)
    have h2 : ∏ i, g i ≤ ℓ ^ v := by
      simpa using Finset.prod_le_pow_card Finset.univ g ℓ (fun i _ => hg i)
    calc (∏ i, f i) * (∏ i, g i) ≤ ℓ ^ v * ℓ ^ v := Nat.mul_le_mul h1 h2
      _ = ℓ ^ (2 * v - d) * ℓ ^ d := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ ℓ ^ (2 * v - d) * r ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrl.le d)

lemma qec_occ_le {ℓ r : ℕ} {o : ℝ} {u : Fock n ℓ} (hu : IsQEC r o u) {x : Cube n}
    (hx : x ≠ zeroC n) : occ u x ≤ r := by
  have h1 := occ_add_le u hx
  have h2 : (ℓ : ℝ) ≤ (occ u (zeroC n) : ℝ) + r := by linarith [hu.1]
  have h3 : ℓ ≤ occ u (zeroC n) + r := by exact_mod_cast h2
  omega

lemma small_support {ℓ R : ℕ} {o : ℝ} {u : Fock n ℓ} (hu : IsQEC R o u) :
    ∃ S : Finset (Cube n), S.card ≤ R + 1 ∧ zeroC n ∈ S ∧ ∀ z, 0 < occ u z → z ∈ S := by
  let U := Finset.univ.erase (zeroC n)
  let T := U.filter fun z => 0 < occ u z
  have hsum : (∑ z ∈ U, occ u z) + occ u (zeroC n) = ℓ := by
    unfold U
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact u.property
  have hℓ : ℓ ≤ occ u (zeroC n) + R := by
    exact_mod_cast (sub_le_iff_le_add.mp hu.1)
  have hT : T.card ≤ R := by
    calc
      T.card = ∑ _z ∈ T, 1 := by simp
      _ ≤ ∑ z ∈ T, occ u z :=
        Finset.sum_le_sum fun z hz => (Finset.mem_filter.mp hz).2
      _ ≤ ∑ z ∈ U, occ u z :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ R := by omega
  refine ⟨insert (zeroC n) T, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hT 1),
    Finset.mem_insert_self _ _, ?_⟩
  intro z hz
  by_cases h : z = zeroC n
  · exact Finset.mem_insert.mpr (.inl h)
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, hz⟩))

/-! ## Lemma 10.3: counting the creation tuples -/

/-- Modes outside `F` visited by `α`. -/
def SF' {v : ℕ} (F : Finset (Cube n)) (α : Fin v → Cube n) : Finset (Cube n) :=
  (Finset.univ.image α) \ F

lemma card_cube : Fintype.card (Cube n) = 2 ^ n := by
  simp [Cube]

lemma sum_SF_le (v : ℕ) (F : Finset (Cube n)) :
    ∑ α : Fin v → Cube n, ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card ≤
      ((v : ℝ) + 1) * ((v : ℝ) + F.card) ^ v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun α => SF' F α) (t := Finset.univ.powerset)
    (fun α _ => Finset.mem_powerset.mpr (Finset.subset_univ _))]
  have h1 : ∀ S ∈ (Finset.univ : Finset (Cube n)).powerset,
      ∑ α ∈ Finset.univ.filter (fun α : Fin v → Cube n => SF' F α = S),
        ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card ≤
      (if S.card ≤ v then ((S.card : ℝ) + F.card) ^ v else 0) * ((2 : ℝ) ^ n)⁻¹ ^ S.card := by
    intro S _
    rw [Finset.sum_congr rfl (fun α hα => by rw [(Finset.mem_filter.mp hα).2]),
      Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    split_ifs with hS
    · have hsub : Finset.univ.filter (fun α : Fin v → Cube n => SF' F α = S) ⊆
          Fintype.piFinset (fun _ => S ∪ F) := by
        intro α hα
        rw [Finset.mem_filter] at hα
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : α i ∈ F
        · exact Finset.mem_union_right _ hi
        · apply Finset.mem_union_left
          rw [← hα.2]
          unfold SF'
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
      have hc := Finset.card_le_card hsub
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
      have hc2 : ((S ∪ F).card : ℝ) ≤ (S.card : ℝ) + F.card := by
        exact_mod_cast Finset.card_union_le S F
      calc ((Finset.univ.filter (fun α : Fin v → Cube n => SF' F α = S)).card : ℝ)
          ≤ (((S ∪ F).card ^ v : ℕ) : ℝ) := by exact_mod_cast hc
        _ ≤ ((S.card : ℝ) + F.card) ^ v := by
          push_cast
          exact pow_le_pow_left₀ (by positivity) hc2 v
    · have : Finset.univ.filter (fun α : Fin v → Cube n => SF' F α = S) = ∅ := by
        apply Finset.filter_false_of_mem
        intro α _ hα
        apply hS
        rw [← hα]
        unfold SF'
        calc ((Finset.univ.image α) \ F).card ≤ (Finset.univ.image α).card :=
              Finset.card_le_card Finset.sdiff_subset
          _ ≤ (Finset.univ : Finset (Fin v)).card := Finset.card_image_le
          _ = v := by simp
      rw [this, Finset.card_empty, Nat.cast_zero]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_powerset_apply_card (fun D => (if D ≤ v then ((D : ℝ) + F.card) ^ v else 0) *
    ((2 : ℝ) ^ n)⁻¹ ^ D)]
  rw [Finset.card_univ, card_cube]
  have h2 : ∀ D ∈ Finset.range (2 ^ n + 1), ((2 ^ n).choose D) •
      ((if D ≤ v then ((D : ℝ) + F.card) ^ v else 0) * ((2 : ℝ) ^ n)⁻¹ ^ D) ≤
      if D ≤ v then ((v : ℝ) + F.card) ^ v else 0 := by
    intro D _
    rw [nsmul_eq_mul]
    split_ifs with hD
    · have hch : (((2 ^ n).choose D : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ D ≤ 1 := by
        have := Nat.choose_le_pow (2 ^ n) D
        have h3 : (((2 ^ n).choose D : ℕ) : ℝ) ≤ ((2 : ℝ) ^ n) ^ D := by exact_mod_cast this
        rw [inv_pow]
        rw [mul_inv_le_iff₀ (by positivity), one_mul]
        exact h3
      have hDv : ((D : ℝ) + F.card) ^ v ≤ ((v : ℝ) + F.card) ^ v := by
        apply pow_le_pow_left₀ (by positivity)
        have : (D : ℝ) ≤ v := by exact_mod_cast hD
        linarith
      calc (((2 ^ n).choose D : ℕ) : ℝ) * (((D : ℝ) + F.card) ^ v * ((2 : ℝ) ^ n)⁻¹ ^ D)
          = ((((2 ^ n).choose D : ℕ) : ℝ) * ((2 : ℝ) ^ n)⁻¹ ^ D) * ((D : ℝ) + F.card) ^ v := by
            ring
        _ ≤ 1 * ((v : ℝ) + F.card) ^ v := by
            apply mul_le_mul hch hDv (by positivity) (by norm_num)
        _ = _ := one_mul _
    · simp
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : (Finset.range (2 ^ n + 1)).filter (fun D => D ≤ v) ⊆ Finset.range (v + 1) := by
    intro D hD
    rw [Finset.mem_filter] at hD
    exact Finset.mem_range.mpr (by omega)
  have h4 := Finset.card_le_card this
  rw [Finset.card_range] at h4
  have h5 : (((Finset.range (2 ^ n + 1)).filter (fun D => D ≤ v)).card : ℝ) ≤ ((v + 1 : ℕ) : ℝ) := by
    exact_mod_cast h4
  push_cast at h5
  exact h5

lemma prod_sqrt_le_split {v : ℕ} (f : Fin v → ℕ) (p : Fin v → Prop) [DecidablePred p] (a b : ℝ)
    (ha : ∀ i, p i → (f i : ℝ) ≤ a) (hb : ∀ i, ¬ p i → (f i : ℝ) ≤ b) :
    ∏ i, Real.sqrt (f i : ℝ) ≤
      Real.sqrt a ^ (Finset.univ.filter p).card *
        Real.sqrt b ^ (Finset.univ.filter fun i => ¬ p i).card := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ p]
  apply mul_le_mul
  · calc ∏ i ∈ Finset.univ.filter p, Real.sqrt (f i : ℝ)
        ≤ ∏ _i ∈ Finset.univ.filter p, Real.sqrt a := by
          apply Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _)
          intro i hi
          exact Real.sqrt_le_sqrt (ha i (Finset.mem_filter.mp hi).2)
      _ = _ := Finset.prod_const _
  · calc ∏ i ∈ Finset.univ.filter (fun i => ¬ p i), Real.sqrt (f i : ℝ)
        ≤ ∏ _i ∈ Finset.univ.filter (fun i => ¬ p i), Real.sqrt b := by
          apply Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _)
          intro i hi
          exact Real.sqrt_le_sqrt (hb i (Finset.mem_filter.mp hi).2)
      _ = _ := Finset.prod_const _
  · exact Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)
  · positivity

/-- The pairing estimate `2|S| ≤ #{i : α i ∉ F} + #{x ∈ S : cnt odd}`. -/
lemma two_card_SF_le {v : ℕ} (F : Finset (Cube n)) (α : Fin v → Cube n) :
    2 * (SF' F α).card ≤ (Finset.univ.filter fun i => α i ∉ F).card +
      ((SF' F α).filter fun x => Odd (cnt α x)).card := by
  have hsum : (Finset.univ.filter fun i => α i ∉ F).card = ∑ x ∈ SF' F α, cnt α x := by
    rw [Finset.card_eq_sum_card_fiberwise (f := α) (t := SF' F α)]
    · apply Finset.sum_congr rfl
      intro x hx
      unfold cnt
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rw [h]
        exact (Finset.mem_sdiff.mp hx).2
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hi⟩
  rw [hsum, Finset.card_filter]
  rw [show 2 * (SF' F α).card = ∑ x ∈ SF' F α, 2 by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x hx
  have hpos : 1 ≤ cnt α x := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hx).1
    unfold cnt
    apply Finset.card_pos.mpr
    exact ⟨i, by simp [hi]⟩
  split_ifs with hodd
  · omega
  · rw [Nat.not_odd_iff_even] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega

/-- Size of a term times its counting weight. -/
lemma mag_alpha {ℓ r v : ℕ} (F : Finset (Cube n)) (h0 : zeroC n ∈ F) (w : Fock n ℓ)
    (α : Fin v → Cube n) (hw : IsQEC r ((v : ℝ) / 4) w) (hF : ∀ x ∉ F, occ w x = cnt α x)
    (t Λ : ℝ) (ht : 1 ≤ t) (ht8 : t ^ 8 = 2 ^ n) (hΛℓ : Real.sqrt ℓ ≤ Λ)
    (hΛr : t ^ 4 * Real.sqrt r ≤ Λ) :
    (∏ i, Real.sqrt (occ w (α i) : ℝ)) * ((2 : ℝ) ^ n) ^ (SF' F α).card ≤ t ^ v * Λ ^ v := by
  set k := (Finset.univ.filter fun i => α i = zeroC n).card with hk
  have hk' : (Finset.univ.filter fun i => ¬ α i = zeroC n).card = v - k := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin v)))
      (fun i => α i = zeroC n)
    rw [Finset.card_univ, Fintype.card_fin] at this
    omega
  have hkv : k ≤ v := by
    have := Finset.card_le_univ (Finset.univ.filter fun i => α i = zeroC n)
    rw [Fintype.card_fin] at this
    exact this
  have hprod : ∏ i, Real.sqrt (occ w (α i) : ℝ) ≤ Real.sqrt ℓ ^ k * Real.sqrt r ^ (v - k) := by
    rw [← hk']
    apply prod_sqrt_le_split (fun i => occ w (α i)) (fun i => α i = zeroC n)
    · intro i _
      exact_mod_cast occ_le w _
    · intro i hi
      exact_mod_cast qec_occ_le hw hi
  have hS : 8 * (SF' F α).card ≤ 4 * (v - k) + v := by
    have h1 := two_card_SF_le F α
    have h2 : (Finset.univ.filter fun i => α i ∉ F).card ≤ v - k := by
      rw [← hk']
      apply Finset.card_le_card
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro h
      exact hi (h ▸ h0)
    have h3 : ((SF' F α).filter fun x => Odd (cnt α x)).card ≤ numOdd w := by
      unfold numOdd
      apply Finset.card_le_card
      intro x hx
      rw [Finset.mem_filter] at hx
      have hxF := (Finset.mem_sdiff.mp hx.1).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => hxF (h ▸ h0), ?_⟩
      rw [hF x hxF]
      exact hx.2
    have h4 : 4 * numOdd w ≤ v := by
      have := hw.2
      have h5 : (4 * numOdd w : ℝ) ≤ v := by linarith
      exact_mod_cast h5
    omega
  have hpow : ((2 : ℝ) ^ n) ^ (SF' F α).card ≤ t ^ (4 * (v - k) + v) := by
    rw [← ht8, ← pow_mul]
    exact pow_le_pow_right₀ ht (by omega)
  calc (∏ i, Real.sqrt (occ w (α i) : ℝ)) * ((2 : ℝ) ^ n) ^ (SF' F α).card
      ≤ (Real.sqrt ℓ ^ k * Real.sqrt r ^ (v - k)) * t ^ (4 * (v - k) + v) :=
        mul_le_mul hprod hpow (by positivity) (by positivity)
    _ = t ^ v * (Real.sqrt ℓ ^ k * (t ^ 4 * Real.sqrt r) ^ (v - k)) := by
        rw [pow_add, mul_pow, ← pow_mul]
        ring
    _ ≤ t ^ v * (Λ ^ k * Λ ^ (v - k)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul (pow_le_pow_left₀ (Real.sqrt_nonneg _) hΛℓ k)
          (pow_le_pow_left₀ (by positivity) hΛr (v - k)) (by positivity)
          (pow_nonneg ((Real.sqrt_nonneg _).trans hΛℓ) _)
    _ = t ^ v * Λ ^ v := by
        rw [← pow_add, Nat.add_sub_cancel' hkv]

/-! ## Schur test and the column sums -/

open scoped Matrix.Norms.L2Operator in
lemma opNorm_le_of_vec {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (B : ℝ)
    (hB : 0 ≤ B) (h : ∀ v : ι → ℂ, ∑ i, ‖(A *ᵥ v) i‖ ^ 2 ≤ B ^ 2 * ∑ i, ‖v i‖ ^ 2) :
    ‖A‖ ≤ B := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hB
  intro x
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  have hx := h (WithLp.ofLp x)
  calc Real.sqrt (∑ i, ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x) i‖ ^ 2)
      = Real.sqrt (∑ i, ‖(A *ᵥ WithLp.ofLp x) i‖ ^ 2) := rfl
    _ ≤ Real.sqrt (B ^ 2 * ∑ i, ‖(WithLp.ofLp x) i‖ ^ 2) := Real.sqrt_le_sqrt hx
    _ = B * Real.sqrt (∑ i, ‖x i‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]

lemma schur {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (K : ℝ) (hK : 0 ≤ K)
    (hcol : ∀ u, ∑ w, ‖H w u‖ ≤ K) (hrow : ∀ w, ∑ u, ‖H w u‖ ≤ K) : opNorm H ≤ K := by
  have key : ∀ x : ι → ℂ, ∑ w, ‖(H *ᵥ x) w‖ ^ 2 ≤ K ^ 2 * ∑ u, ‖x u‖ ^ 2 := by
    intro x
    have h1 : ∀ w, ‖(H *ᵥ x) w‖ ^ 2 ≤ (∑ u, ‖H w u‖) * (∑ u, ‖H w u‖ * ‖x u‖ ^ 2) := by
      intro w
      have hn : ‖(H *ᵥ x) w‖ ≤ ∑ u, ‖H w u‖ * ‖x u‖ := by
        rw [Matrix.mulVec, dotProduct]
        refine (norm_sum_le _ _).trans ?_
        exact Finset.sum_le_sum (fun u _ => (norm_mul _ _).le)
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun u => Real.sqrt ‖H w u‖)
        (fun u => Real.sqrt ‖H w u‖ * ‖x u‖)
      have e1 : ∀ u, Real.sqrt ‖H w u‖ * (Real.sqrt ‖H w u‖ * ‖x u‖) = ‖H w u‖ * ‖x u‖ := by
        intro u
        rw [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)]
      have e2 : ∀ u, Real.sqrt ‖H w u‖ ^ 2 = ‖H w u‖ := fun u => Real.sq_sqrt (norm_nonneg _)
      have e3 : ∀ u, (Real.sqrt ‖H w u‖ * ‖x u‖) ^ 2 = ‖H w u‖ * ‖x u‖ ^ 2 := by
        intro u
        rw [mul_pow, e2]
      simp only [e1, e2, e3] at hcs
      calc ‖(H *ᵥ x) w‖ ^ 2 ≤ (∑ u, ‖H w u‖ * ‖x u‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hn 2
        _ ≤ _ := hcs
    calc ∑ w, ‖(H *ᵥ x) w‖ ^ 2
        ≤ ∑ w, (∑ u, ‖H w u‖) * (∑ u, ‖H w u‖ * ‖x u‖ ^ 2) :=
          Finset.sum_le_sum (fun w _ => h1 w)
      _ ≤ ∑ w, K * (∑ u, ‖H w u‖ * ‖x u‖ ^ 2) :=
          Finset.sum_le_sum (fun w _ => mul_le_mul_of_nonneg_right (hrow w)
            (Finset.sum_nonneg (fun u _ => by positivity)))
      _ = K * ∑ u, (∑ w, ‖H w u‖) * ‖x u‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro u _
          rw [Finset.sum_mul]
      _ ≤ K * ∑ u, K * ‖x u‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun u _ =>
            mul_le_mul_of_nonneg_right (hcol u) (by positivity))) hK
      _ = K ^ 2 * ∑ u, ‖x u‖ ^ 2 := by
          rw [← Finset.mul_sum]
          ring
  unfold opNorm
  exact opNorm_le_of_vec H K hK key

lemma qec_entry {ℓ : ℕ} (r o : ℝ) (N : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) (w u : Fock n ℓ) :
    ‖(QEC (n := n) (ℓ := ℓ) r o * N * QEC (n := n) (ℓ := ℓ) r o :
      Matrix (Fock n ℓ) (Fock n ℓ) ℂ) w u‖ =
      if IsQEC r o w ∧ IsQEC r o u then ‖N w u‖ else 0 := by
  unfold QEC QMAQCMASpecForr.Con QE
  rw [Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  unfold IsQEC
  split_ifs <;> simp_all

lemma prod_sqrt_le_pow {ℓ v : ℕ} (u : Fock n ℓ) (β : Fin v → Cube n) :
    ∏ i, Real.sqrt (occ u (β i) : ℝ) ≤ Real.sqrt ℓ ^ v := by
  calc ∏ i, Real.sqrt (occ u (β i) : ℝ) ≤ ∏ _i : Fin v, Real.sqrt ℓ := by
        apply Finset.prod_le_prod (fun i _ => Real.sqrt_nonneg _)
        intro i _
        apply Real.sqrt_le_sqrt
        exact_mod_cast occ_le u _
    _ = Real.sqrt ℓ ^ v := by simp

lemma pair_w_le {v j ℓ r : ℕ} (u : Fock n ℓ) (F : Finset (Cube n)) (h0 : zeroC n ∈ F)
    (hFu : ∀ x, 0 < occ u x → x ∈ F) (α β : Fin v → Cube n)
    (t Λ : ℝ) (ht : 1 ≤ t) (ht8 : t ^ 8 = 2 ^ n) (hΛℓ : Real.sqrt ℓ ≤ Λ)
    (hΛr : t ^ 4 * Real.sqrt r ≤ Λ) :
    ∑ w : Fock n ℓ, (if IsQEC r ((v : ℝ) / 4) w then
      (if Cond j w u α β then
        (∏ i, Real.sqrt (occ w (α i) : ℝ)) * (∏ i, Real.sqrt (occ u (β i) : ℝ)) else 0) else 0) ≤
      if ∀ i, β i ∈ F then
        Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v * ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card) else 0 := by
  have hΛ0 : 0 ≤ Λ := (Real.sqrt_nonneg _).trans hΛℓ
  have hR0 : 0 ≤ if ∀ i, β i ∈ F then
      Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v * ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card) else 0 := by
    split_ifs <;> positivity
  by_cases hex : ∃ w₀ : Fock n ℓ, IsQEC r ((v : ℝ) / 4) w₀ ∧ Cond j w₀ u α β
  · obtain ⟨w₀, hq₀, hc₀⟩ := hex
    obtain ⟨m₀, hm1, hm2⟩ := hc₀
    have huniq : ∀ w : Fock n ℓ, Cond j w u α β → w = w₀ := by
      intro w hc
      obtain ⟨m, h1, h2⟩ := hc
      apply fock_ext
      intro x
      have := hm2 x
      have := h2 x
      have := hm1 x
      have := h1 x
      omega
    rw [Finset.sum_eq_single w₀]
    · rw [if_pos hq₀, if_pos ⟨m₀, hm1, hm2⟩]
      have hvalid : ∀ i, β i ∈ F := by
        intro i
        apply hFu
        rw [hm2 (β i)]
        have : 0 < cnt β (β i) := by
          unfold cnt
          exact Finset.card_pos.mpr ⟨i, by simp⟩
        omega
      rw [if_pos hvalid]
      have hF : ∀ x ∉ F, occ w₀ x = cnt α x := by
        intro x hx
        have hu0 : occ u x = 0 := by
          by_contra h
          exact hx (hFu x (Nat.pos_of_ne_zero h))
        have := hm2 x
        have := hm1 x
        omega
      have hmag := mag_alpha F h0 w₀ α hq₀ hF t Λ ht ht8 hΛℓ hΛr
      have hpos : (0 : ℝ) < ((2 : ℝ) ^ n) ^ (SF' F α).card := by positivity
      have hA : ∏ i, Real.sqrt (occ w₀ (α i) : ℝ) ≤
          t ^ v * Λ ^ v * ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card := by
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
        exact hmag
      calc (∏ i, Real.sqrt (occ w₀ (α i) : ℝ)) * (∏ i, Real.sqrt (occ u (β i) : ℝ))
          ≤ (t ^ v * Λ ^ v * ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card) * Real.sqrt ℓ ^ v :=
            mul_le_mul hA (prod_sqrt_le_pow u β)
              (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _)) (by positivity)
        _ = _ := by ring
    · intro w _ hw
      split_ifs with h1 h2
      · exact absurd (huniq w h2) hw
      · rfl
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h
  · push_neg at hex
    rw [Finset.sum_eq_zero]
    · exact hR0
    · intro w _
      split_ifs with h1 h2
      · exact absurd h2 (hex w h1)
      · rfl
      · rfl

lemma col_le (v j ℓ r : ℕ) (z : Fin v → Cube n) (u : Fock n ℓ) (hu : IsQEC r ((v : ℝ) / 4) u)
    (t Λ : ℝ) (ht : 1 ≤ t) (ht8 : t ^ 8 = 2 ^ n) (hΛℓ : Real.sqrt ℓ ≤ Λ)
    (hΛr : t ^ 4 * Real.sqrt r ≤ Λ) :
    ∑ w : Fock n ℓ, (if IsQEC r ((v : ℝ) / 4) w then
      ‖((annT v z j ℓ)ᴴ * annT v z j ℓ) w u‖ else 0) ≤
    ((2 : ℝ) ^ n)⁻¹ ^ v * (((r : ℝ) + 1) ^ v * (Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v *
      (((v : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) ^ v)))) := by
  obtain ⟨F, hF1, h0, hFu⟩ := small_support hu
  have hΛ0 : 0 ≤ Λ := (Real.sqrt_nonneg _).trans hΛℓ
  set c : ℝ := ((2 : ℝ) ^ n)⁻¹ ^ v with hc
  have hc0 : 0 ≤ c := by positivity
  -- Step 1: termwise bound
  have h1 : ∀ w : Fock n ℓ, (if IsQEC r ((v : ℝ) / 4) w then
      ‖((annT v z j ℓ)ᴴ * annT v z j ℓ) w u‖ else 0) ≤
      c * ∑ α : Fin v → Cube n, ∑ β : Fin v → Cube n,
        (if IsQEC r ((v : ℝ) / 4) w then (if Cond j w u α β then
          (∏ i, Real.sqrt (occ w (α i) : ℝ)) * (∏ i, Real.sqrt (occ u (β i) : ℝ)) else 0)
          else 0) := by
    intro w
    split_ifs with hq
    · refine (entry_le v z j ℓ w u).trans ?_
      apply mul_le_mul_of_nonneg_left _ hc0
      apply Finset.sum_le_sum
      intro α _
      apply Finset.sum_le_sum
      intro β _
      exact pair_le v j ℓ w u α β
    · simp
  refine (Finset.sum_le_sum (fun w _ => h1 w)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hc0
  -- Step 2: exchange the sums and use `pair_w_le`
  rw [Finset.sum_comm]
  have h2 : ∀ α : Fin v → Cube n, ∑ w : Fock n ℓ, ∑ β : Fin v → Cube n,
      (if IsQEC r ((v : ℝ) / 4) w then (if Cond j w u α β then
        (∏ i, Real.sqrt (occ w (α i) : ℝ)) * (∏ i, Real.sqrt (occ u (β i) : ℝ)) else 0)
        else 0) ≤
      (F.card : ℝ) ^ v * (Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v * ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card)) := by
    intro α
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (fun β _ => pair_w_le (j := j) u F h0 hFu α β t Λ ht ht8 hΛℓ hΛr)).trans
      (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have : Finset.univ.filter (fun β : Fin v → Cube n => ∀ i, β i ∈ F) =
        Fintype.piFinset (fun _ => F) := by
      ext β
      simp [Fintype.mem_piFinset]
    rw [this, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  refine (Finset.sum_le_sum (fun α _ => h2 α)).trans ?_
  have hF1' : (F.card : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hF1
  have hsum := sum_SF_le v F
  have hsum' : ∑ α : Fin v → Cube n, ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card ≤
      ((v : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) ^ v := by
    refine hsum.trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc ∑ α : Fin v → Cube n,
        (F.card : ℝ) ^ v * (Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v * ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card))
      = (F.card : ℝ) ^ v * (Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v *
          ∑ α : Fin v → Cube n, ((2 : ℝ) ^ n)⁻¹ ^ (SF' F α).card)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ ((r : ℝ) + 1) ^ v * (Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v *
          (((v : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) ^ v))) := by
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) hF1' v) _ (by positivity)
          (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left hsum' (by positivity)

lemma geom_aux (v : ℕ) (hv : 4 ≤ v) : ((v : ℝ) + 1) * (3 / 4 : ℝ) ^ v ≤ 2 := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    push_cast
    have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
    have h34 : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ m := by positivity
    calc ((m : ℝ) + 1 + 1) * (3 / 4 : ℝ) ^ (m + 1)
        = (3 / 4 : ℝ) * ((m : ℝ) + 2) * (3 / 4 : ℝ) ^ m := by ring
      _ ≤ ((m : ℝ) + 1) * (3 / 4 : ℝ) ^ m := by
          apply mul_le_mul_of_nonneg_right _ h34
          linarith
      _ ≤ 2 := ih

lemma poly_aux (r v : ℕ) (hr : 1 ≤ r) (hv : 4 ≤ v) :
    ((r : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) * ((r : ℝ) + 1 + (v : ℝ) / 2 + (v : ℝ) / 4) ≤
      (3 / 4 : ℝ) * (4 * (v : ℝ) * ((r : ℝ) ^ 3 + (v : ℝ) * (r : ℝ) ^ 2)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hv' : (4 : ℝ) ≤ v := by exact_mod_cast hv
  have h1 : (r : ℝ) + 1 ≤ 2 * r := by linarith
  have h2 : (v : ℝ) + ((r : ℝ) + 1) ≤ 3 / 2 * v * r := by nlinarith
  have h3 : (r : ℝ) + 1 + (v : ℝ) / 2 + (v : ℝ) / 4 ≤ r + v := by linarith
  calc ((r : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) * ((r : ℝ) + 1 + (v : ℝ) / 2 + (v : ℝ) / 4)
      ≤ (2 * r) * (3 / 2 * v * r) * (r + v) := by
        apply mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3
          (by positivity) (by positivity)
    _ = (3 / 4 : ℝ) * (4 * (v : ℝ) * ((r : ℝ) ^ 3 + (v : ℝ) * (r : ℝ) ^ 2)) := by ring

theorem main103 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (r v : ℕ) (hr : 1 ≤ r) (hv : 4 ≤ v)
    (hℓv : 2 * v ≤ ℓ)
    (h70 : 2 ≤ Real.sqrt ((2 : ℝ) ^ (n + 1) / ℓ) * ((r : ℝ) + 1 + (v : ℝ) / 2 + (v : ℝ) / 4))
    (z : Fin v → Cube n) (hz : Function.Injective z) :
    opNorm (QEC (ℓ := ℓ) (r : ℝ) ((v : ℝ) / 4) * nPprod z * QEC (r : ℝ) ((v : ℝ) / 4)) ≤
      2 * (4 * (v : ℝ) * ((r : ℝ) ^ 3 + (v : ℝ) * (r : ℝ) ^ 2) * Real.sqrt ℓ /
        (2 : ℝ) ^ ((n : ℝ) / 4)) ^ v := by
  obtain ⟨hP, -⟩ := normal_order v z hz
  obtain ⟨j, hj⟩ : ∃ j, ℓ = j + v := ⟨ℓ - v, by omega⟩
  have hN : nPprod (ℓ := ℓ) z = (annT v z j ℓ)ᴴ * annT v z j ℓ := hP j ℓ hj
  set t : ℝ := (2 : ℝ) ^ ((n : ℝ) / 8) with ht_def
  have ht : 1 ≤ t := Real.one_le_rpow (by norm_num) (by positivity)
  have ht0 : 0 < t := by linarith
  have ht8 : t ^ 8 = 2 ^ n := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [show (n : ℝ) / 8 * ((8 : ℕ) : ℝ) = (n : ℕ) by push_cast; ring, Real.rpow_natCast]
  have ht2 : (2 : ℝ) ^ ((n : ℝ) / 4) = t ^ 2 := by
    rw [ht_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    ring
  set c0 : ℝ := (r : ℝ) + 1 + (v : ℝ) / 2 + (v : ℝ) / 4 with hc0
  have hc0pos : 0 ≤ c0 := by positivity
  set Λ : ℝ := t ^ 4 * c0 with hΛ
  have hsq2n : Real.sqrt ((2 : ℝ) ^ n) = t ^ 4 := by
    rw [← ht8, show t ^ 8 = (t ^ 4) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsqℓ : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓpos
  have hΛℓ : Real.sqrt ℓ ≤ Λ := by
    have e : Real.sqrt ((2 : ℝ) ^ (n + 1) / ℓ) = Real.sqrt 2 * t ^ 4 / Real.sqrt ℓ := by
      rw [Real.sqrt_div' _ hℓpos.le, pow_succ, Real.sqrt_mul (by positivity), hsq2n]
      ring
    rw [e] at h70
    have h2 : 2 * Real.sqrt ℓ ≤ Real.sqrt 2 * t ^ 4 * c0 := by
      have := mul_le_mul_of_nonneg_right h70 hsqℓ.le
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hsqℓ.ne'] at this
      linarith
    have hs2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have : Real.sqrt 2 * t ^ 4 * c0 ≤ 2 * (t ^ 4 * c0) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right hs2 (by positivity)
    rw [hΛ]
    linarith
  have hΛr : t ^ 4 * Real.sqrt r ≤ Λ := by
    rw [hΛ]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have : Real.sqrt r ≤ r := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg v
    rw [hc0]
    linarith
  set K : ℝ := ((2 : ℝ) ^ n)⁻¹ ^ v * (((r : ℝ) + 1) ^ v * (Real.sqrt ℓ ^ v * (t ^ v * Λ ^ v *
      (((v : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) ^ v)))) with hK
  have hK0 : 0 ≤ K := by positivity
  have hherm : ∀ a b : Fock n ℓ, ‖((annT v z j ℓ)ᴴ * annT v z j ℓ) a b‖ =
      ‖((annT v z j ℓ)ᴴ * annT v z j ℓ) b a‖ := by
    intro a b
    have h := congrFun (congrFun (show ((annT v z j ℓ)ᴴ * annT v z j ℓ)ᴴ =
      (annT v z j ℓ)ᴴ * annT v z j ℓ by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]) a) b
    rw [Matrix.conjTranspose_apply] at h
    rw [← h, norm_star]
  have hop : opNorm (QEC (ℓ := ℓ) (r : ℝ) ((v : ℝ) / 4) * nPprod z * QEC (r : ℝ) ((v : ℝ) / 4))
      ≤ K := by
    apply schur _ K hK0
    · intro u
      simp_rw [qec_entry, hN]
      by_cases hu : IsQEC (r : ℝ) ((v : ℝ) / 4) u
      · simp only [hu, and_true]
        exact col_le v j ℓ r z u hu t Λ ht ht8 hΛℓ hΛr
      · simp only [hu, and_false, if_false, Finset.sum_const_zero]
        exact hK0
    · intro w
      simp_rw [qec_entry, hN]
      by_cases hw : IsQEC (r : ℝ) ((v : ℝ) / 4) w
      · simp only [hw, true_and]
        simp_rw [hherm w]
        exact col_le v j ℓ r z w hw t Λ ht ht8 hΛℓ hΛr
      · simp only [hw, false_and, if_false, Finset.sum_const_zero]
        exact hK0
  refine hop.trans ?_
  -- arithmetic
  have hT : ((2 : ℝ) ^ n)⁻¹ * t * t ^ 4 ≤ (t ^ 2)⁻¹ := by
    rw [← ht8]
    have h1 : t ^ 2 ≤ t ^ 3 := pow_le_pow_right₀ ht (by norm_num)
    have e : (t ^ 8)⁻¹ * t * t ^ 4 = (t ^ 3)⁻¹ := by
      field_simp
    rw [e]
    exact inv_anti₀ (by positivity) h1
  have hA := poly_aux r v hr hv
  have hgeom := geom_aux v hv
  set B : ℝ := 4 * (v : ℝ) * ((r : ℝ) ^ 3 + (v : ℝ) * (r : ℝ) ^ 2) with hB
  have hB0 : 0 ≤ B := by positivity
  have eK : K = ((v : ℝ) + 1) * (((2 : ℝ) ^ n)⁻¹ * t * t ^ 4) ^ v *
      (((r : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) * c0) ^ v * Real.sqrt ℓ ^ v := by
    rw [hK, hΛ]
    simp only [mul_pow]
    ring
  have eT : 2 * (B * Real.sqrt ℓ / (2 : ℝ) ^ ((n : ℝ) / 4)) ^ v =
      2 * ((t ^ 2)⁻¹) ^ v * B ^ v * Real.sqrt ℓ ^ v := by
    rw [ht2, div_eq_mul_inv, mul_pow, mul_pow]
    ring
  rw [eK, eT]
  have hX0 : 0 ≤ ((2 : ℝ) ^ n)⁻¹ * t * t ^ 4 := by positivity
  have hA0 : 0 ≤ ((r : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) * c0 := by positivity
  calc ((v : ℝ) + 1) * (((2 : ℝ) ^ n)⁻¹ * t * t ^ 4) ^ v *
        (((r : ℝ) + 1) * ((v : ℝ) + ((r : ℝ) + 1)) * c0) ^ v * Real.sqrt ℓ ^ v
      ≤ ((v : ℝ) + 1) * ((t ^ 2)⁻¹) ^ v * ((3 / 4 : ℝ) * B) ^ v * Real.sqrt ℓ ^ v := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul _ (pow_le_pow_left₀ hA0 hA v) (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX0 hT v) (by positivity)
    _ = (((v : ℝ) + 1) * (3 / 4 : ℝ) ^ v) * (((t ^ 2)⁻¹) ^ v * B ^ v * Real.sqrt ℓ ^ v) := by
        rw [mul_pow]
        ring
    _ ≤ 2 * (((t ^ 2)⁻¹) ^ v * B ^ v * Real.sqrt ℓ ^ v) :=
        mul_le_mul_of_nonneg_right hgeom (by positivity)
    _ = 2 * ((t ^ 2)⁻¹) ^ v * B ^ v * Real.sqrt ℓ ^ v := by ring

end C104

/-- **Lemma 10.3** (corrected). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r v : ℕ) (hr : 1 ≤ r) (hv : 4 ≤ v)
    (hℓv : 2 * v ≤ ℓ)
    (h70 : 2 ≤ Real.sqrt ((2 : ℝ) ^ (n + 1) / ℓ) * ((r : ℝ) + 1 + (v : ℝ) / 2 + (v : ℝ) / 4))
    (z : Fin v → Cube n) (hz : Function.Injective z) :
    opNorm (QEC (ℓ := ℓ) (r : ℝ) ((v : ℝ) / 4) * nPprod z * QEC (r : ℝ) ((v : ℝ) / 4)) ≤
      2 * (4 * (v : ℝ) * ((r : ℝ) ^ 3 + (v : ℝ) * (r : ℝ) ^ 2) * Real.sqrt ℓ /
        (2 : ℝ) ^ ((n : ℝ) / 4)) ^ v :=
  C104.main103 n ℓ hℓ r v hr hv hℓv h70 z hz
