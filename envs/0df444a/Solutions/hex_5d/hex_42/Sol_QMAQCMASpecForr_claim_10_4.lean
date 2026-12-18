-- Prove2me | solution 1 for QMAQCMASpecForr.claim_10_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:11:51.905021+00:00
-- url     : https://prove2.me/submissions/d30ac35c-6a08-4b53-aad0-c53b94f76cb5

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
    ∃ S : Finset (Cube n), S.card ≤ R + 1 ∧ ∀ z, 0 < occ u z → z ∈ S := by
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
  refine ⟨insert (zeroC n) T, (Finset.card_insert_le _ _).trans (Nat.add_le_add_right hT 1), ?_⟩
  intro z hz
  by_cases h : z = zeroC n
  · exact Finset.mem_insert.mpr (.inl h)
  · exact Finset.mem_insert.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩, hz⟩))

/-! ## Final estimate -/

lemma final_arith (n ℓ r v d : ℕ) (hℓ : 1 ≤ ℓ) (hrv : 1 ≤ r ∨ v = 0) (hdv : d ≤ v) (K : ℝ)
    (hK : K ≤ ((2 : ℝ) ^ n)⁻¹ ^ v * (Real.sqrt ((ℓ : ℝ) ^ (2 * v - d) * (r : ℝ) ^ d) *
      (((r : ℝ) + 1) ^ v * v.factorial))) :
    K ≤ (v.factorial : ℝ) * (2 * (r : ℝ)) ^ ((v : ℝ) + (d : ℝ) / 2) *
          (ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) / (2 : ℝ) ^ (n * v) := by
  rcases hrv with hr | hv0
  · have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hr1' : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    have hsq : Real.sqrt ((ℓ : ℝ) ^ (2 * v - d) * (r : ℝ) ^ d) =
        (ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) * (r : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hℓ0.le, ← Real.rpow_mul hr0.le]
      congr 2
      · rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · ring
    have h2r : (2 * (r : ℝ)) ^ ((v : ℝ) + (d : ℝ) / 2) =
        (2 * (r : ℝ)) ^ v * (2 * (r : ℝ)) ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast]
    have hpow : ((2 : ℝ) ^ n)⁻¹ ^ v = 1 / (2 : ℝ) ^ (n * v) := by
      rw [pow_mul, inv_pow, one_div]
    have hr1 : ((r : ℝ) + 1) ^ v ≤ (2 * (r : ℝ)) ^ v := by
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hrd : (r : ℝ) ^ ((d : ℝ) / 2) ≤ (2 * (r : ℝ)) ^ ((d : ℝ) / 2) :=
      Real.rpow_le_rpow hr0.le (by linarith) (by positivity)
    have hA : 0 ≤ (ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) := by positivity
    have hB : 0 ≤ (r : ℝ) ^ ((d : ℝ) / 2) := by positivity
    have hF : 0 ≤ (v.factorial : ℝ) := by positivity
    rw [hsq, hpow] at hK
    rw [h2r]
    calc K ≤ 1 / (2 : ℝ) ^ (n * v) * ((ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) *
          (r : ℝ) ^ ((d : ℝ) / 2) * (((r : ℝ) + 1) ^ v * v.factorial)) := hK
      _ ≤ 1 / (2 : ℝ) ^ (n * v) * ((ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) *
          (2 * (r : ℝ)) ^ ((d : ℝ) / 2) * ((2 * (r : ℝ)) ^ v * v.factorial)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul (mul_le_mul_of_nonneg_left hrd hA)
            (mul_le_mul_of_nonneg_right hr1 hF) (by positivity) (by positivity)
      _ = _ := by ring
  · subst hv0
    have hd0 : d = 0 := by omega
    subst hd0
    simpa using hK

theorem main104 (n ℓ : ℕ) (hℓ : 1 ≤ ℓ) (r : ℕ) (o : ℝ) (v d : ℕ) (hr : 1 ≤ r ∨ v = 0 ∨ ℓ < v)
    (u w : Fock n ℓ) (hu : IsQEC r o u) (hw : IsQEC r o w) (hd : l1dist u w = 2 * d)
    (z : Fin v → Cube n) (hz : Function.Injective z) :
    (d ≤ v → ‖entry (nPprod z) u w‖ ≤
        (v.factorial : ℝ) * (2 * (r : ℝ)) ^ ((v : ℝ) + (d : ℝ) / 2) *
          (ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) / (2 : ℝ) ^ (n * v)) ∧
      (v < d → entry (nPprod z) u w = 0) := by
  obtain ⟨hP, hQ⟩ := normal_order v z hz
  have hRHS : 0 ≤ (v.factorial : ℝ) * (2 * (r : ℝ)) ^ ((v : ℝ) + (d : ℝ) / 2) *
      (ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) / (2 : ℝ) ^ (n * v) := by positivity
  by_cases hlv : ℓ < v
  · have h0 : entry (nPprod z) u w = 0 := by
      unfold entry
      rw [hQ ℓ hlv, Matrix.zero_apply]
    exact ⟨fun _ => by rw [h0, norm_zero]; exact hRHS, fun _ => h0⟩
  · obtain ⟨j, hj⟩ : ∃ j, ℓ = j + v := ⟨ℓ - v, by omega⟩
    have hN : entry (nPprod z) u w = ((annT v z j ℓ)ᴴ * annT v z j ℓ) u w := by
      unfold entry
      rw [hP j ℓ hj]
    let P : (Fin v → Cube n) → (Fin v → Cube n) → ℝ := fun α β =>
      (∏ i, Real.sqrt (occ u (α i) : ℝ)) * (∏ i, Real.sqrt (occ w (β i) : ℝ))
    have hE : ‖entry (nPprod z) u w‖ ≤ ((2 : ℝ) ^ n)⁻¹ ^ v *
        ∑ α : Fin v → Cube n, ∑ β : Fin v → Cube n,
          (if Cond j u w α β then P α β else 0) := by
      rw [hN]
      refine (entry_le v z j ℓ u w).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro α _
      apply Finset.sum_le_sum
      intro β _
      exact pair_le v j ℓ u w α β
    refine ⟨?_, ?_⟩
    · intro hdv
      obtain ⟨S, hS1, hS2⟩ := small_support hu
      have hM : ∀ α β, Cond j u w α β → P α β ≤
          Real.sqrt ((ℓ : ℝ) ^ (2 * v - d) * (r : ℝ) ^ d) := by
        intro α β hc
        have hP0 : 0 ≤ P α β :=
          mul_nonneg (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))
            (Finset.prod_nonneg (fun i _ => Real.sqrt_nonneg _))
        have hsq : P α β ^ 2 =
            (((∏ i, occ u (α i)) * (∏ i, occ w (β i)) : ℕ) : ℝ) := by
          simp only [P]
          rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
          push_cast
          congr 1 <;> apply Finset.prod_congr rfl <;> intro i _ <;>
            rw [Real.sq_sqrt (Nat.cast_nonneg _)]
        have hmag := mag_le (fun i => occ u (α i)) (fun i => occ w (β i)) ℓ r d
          (Finset.univ.filter fun i => ¬ α i = zeroC n)
          (Finset.univ.filter fun i => ¬ β i = zeroC n)
          (fun i => occ_le u _) (fun i => occ_le w _)
          (fun i hi => qec_occ_le hu (Finset.mem_filter.mp hi).2)
          (fun i hi => qec_occ_le hw (Finset.mem_filter.mp hi).2)
          (by have := (l1_le hc).1; omega) hdv
        rw [← Real.sqrt_sq hP0]
        apply Real.sqrt_le_sqrt
        rw [hsq]
        exact_mod_cast hmag
      have hcount := count_le v j ℓ u w S hS2 P _ (Real.sqrt_nonneg _) hM
      have hS' : ((S.card : ℝ) ^ v * v.factorial) ≤ (((r : ℝ) + 1) ^ v * v.factorial) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        exact_mod_cast hS1
      apply final_arith n ℓ r v d hℓ (by omega) hdv
      refine hE.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine hcount.trans ?_
      exact mul_le_mul_of_nonneg_left hS' (Real.sqrt_nonneg _)
    · intro hvd
      have h0 : ∑ α : Fin v → Cube n, ∑ β : Fin v → Cube n,
          (if Cond j u w α β then P α β else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro α _
        apply Finset.sum_eq_zero
        intro β _
        rw [if_neg]
        intro hc
        have := (l1_le hc).2
        omega
      rw [h0, mul_zero] at hE
      exact norm_le_zero_iff.mp hE

end C104

/-- **Claim 10.4** (corrected). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (r : ℕ) (o : ℝ)
    (v d : ℕ) (hr : 1 ≤ r ∨ v = 0 ∨ ℓ < v) (u w : Fock n ℓ) (hu : IsQEC r o u) (hw : IsQEC r o w) (hd : l1dist u w = 2 * d)
    (hℓd : 2 * d ≤ ℓ) (z : Fin v → Cube n) (hz : Function.Injective z) :
    (d ≤ v → ‖entry (nPprod z) u w‖ ≤
        (v.factorial : ℝ) * (2 * (r : ℝ)) ^ ((v : ℝ) + (d : ℝ) / 2) *
          (ℓ : ℝ) ^ ((v : ℝ) - (d : ℝ) / 2) / (2 : ℝ) ^ (n * v)) ∧
      (v < d → entry (nPprod z) u w = 0) :=
  C104.main104 n ℓ hℓ r o v d hr u w hu hw hd z hz
