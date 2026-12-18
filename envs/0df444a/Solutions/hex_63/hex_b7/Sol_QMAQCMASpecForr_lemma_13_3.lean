-- Prove2me | solution 1 for QMAQCMASpecForr.lemma_13_3
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:20:50.303482+00:00
-- url     : https://prove2.me/submissions/538eb228-066f-4b56-b7ad-5898b8bdd4eb

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace L133Proof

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

/-- The single hopping operator without the normalization: `D_y = ∑_x ã†_{x⊕y} ã_x`. -/
noncomputable def D (m : ℕ) (y : Cube n) : Matrix (Fock n m) (Fock n m) ℂ :=
  ∑ x, adagM (k := m - 1) (k' := m) (xorC x y) * aM (k := m - 1) (k' := m) x

/-- `[D_y, ã†_w] = ã†_{w⊕y}`. -/
lemma D_comm_adagM (m : ℕ) (y w : Cube n) :
    D (m + 1) y * adagM (k := m) (k' := m + 1) w =
      adagM (k := m) (k' := m + 1) w * D m y + adagM (k := m) (k' := m + 1) (xorC w y) := by
  unfold D
  rw [Matrix.sum_mul, Matrix.mul_sum]
  have h : ∀ x : Cube n,
      adagM (k := m + 1 - 1) (k' := m + 1) (xorC x y) * aM (k := m + 1 - 1) (k' := m + 1) x *
        adagM (k := m) (k' := m + 1) w =
      adagM (k := m) (k' := m + 1) w *
          (adagM (k := m - 1) (k' := m) (xorC x y) * aM (k := m - 1) (k' := m) x) +
        (if x = w then adagM (k := m) (k' := m + 1) (xorC x y) else 0) := by
    intro x
    show adagM (k := m) (k' := m + 1) (xorC x y) * aM (k := m) (k' := m + 1) x *
        adagM (k := m) (k' := m + 1) w = _
    rw [Matrix.mul_assoc, ccr1, Matrix.mul_add, ← Matrix.mul_assoc, ccr2, Matrix.mul_assoc]
    congr 1
    split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun x _ => h x), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq']
  simp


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

/-- `[D_y, â†_z] = (−1)^{z·y} â†_z`. -/
lemma D_comm_adagP (m : ℕ) (y z : Cube n) :
    D (m + 1) y * adagP (k := m) (k' := m + 1) z =
      adagP (k := m) (k' := m + 1) z * D m y + sgnC z y • adagP (k := m) (k' := m + 1) z := by
  unfold adagP
  rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.smul_mul, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, D_comm_adagM, Matrix.smul_mul, smul_add, Finset.sum_add_distrib,
    smul_add]
  congr 1
  rw [smul_comm]
  congr 1
  have hre : ∑ w : Cube n, sgnC z w • adagM (k := m) (k' := m + 1) (xorC w y) =
      ∑ w : Cube n, sgnC z (xorC w y) • adagM (k := m) (k' := m + 1) w := by
    apply Fintype.sum_bijective _ (xorC_invol y).bijective
    intro w
    show sgnC z w • adagM (k := m) (k' := m + 1) (xorC w y) =
      sgnC z (xorC (xorC w y) y) • adagM (k := m) (k' := m + 1) (xorC w y)
    have hxx : xorC (xorC w y) y = w := xorC_invol y w
    rw [hxx]
  rw [hre, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [sgnC_xor, smul_smul, mul_comm]

lemma adagM_same (k : ℕ) (y : Cube n) : adagM (k := k) (k' := k) y = 0 := by
  ext u v
  rw [adagM_apply, if_neg]
  · rfl
  · intro h
    have h1 : ∑ x, occ u x = ∑ x, (occ v x + (if x = y then 1 else 0)) :=
      Finset.sum_congr rfl (fun x _ => h x)
    rw [sum_ite_eq_add, occ_sum, occ_sum] at h1
    omega

/-- `D_y â†_{s₁} ⋯ â†_{s_m} |vac⟩ = (∑_i (−1)^{s_i·y}) â†_{s₁} ⋯ â†_{s_m} |vac⟩`. -/
lemma D_createPos (m : ℕ) (y : Cube n) (s : Fin m → Cube n) :
    D m y *ᵥ createPos m s = (∑ i, sgnC (s i) y) • createPos m s := by
  induction m with
  | zero =>
    have hD : D 0 y = 0 := by
      unfold D
      apply Finset.sum_eq_zero
      intro x _
      rw [show adagM (k := 0 - 1) (k' := 0) (xorC x y) = 0 from adagM_same 0 _, Matrix.zero_mul]
    rw [hD, Matrix.zero_mulVec]
    simp
  | succ m ih =>
    show D (m + 1) y *ᵥ (adagP (k := m) (k' := m + 1) (s 0) *ᵥ createPos m (fun i => s i.succ)) =
      (∑ i, sgnC (s i) y) • (adagP (k := m) (k' := m + 1) (s 0) *ᵥ
        createPos m (fun i => s i.succ))
    rw [Matrix.mulVec_mulVec, D_comm_adagP, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      ih (fun i => s i.succ), Matrix.mulVec_smul, Matrix.smul_mulVec, ← add_smul,
      Fin.sum_univ_succ]
    congr 1
    exact add_comm _ _


/-- Lemma 11.4: `G̃_y² |tt_S⟩ = γ_y^{(S)} |tt_S⟩`. -/
lemma Gt2_createPos (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (s : Fin ℓ → Cube n) :
    Gt2 (ℓ := ℓ) y *ᵥ createPos ℓ s = (gammaS s y : ℂ) • createPos ℓ s := by
  have hG : Gt (ℓ := ℓ) y = ((Real.sqrt (ℓ : ℝ))⁻¹ : ℂ) • D ℓ y := rfl
  unfold Gt2
  rw [← Matrix.mulVec_mulVec, hG]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, D_createPos, smul_smul]
  congr 1
  unfold gammaS
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hsq : ((Real.sqrt (ℓ : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ℓ : ℝ) : ℝ) : ℂ) = (ℓ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl.le]
    push_cast
    rfl
  have hsC : ((Real.sqrt (ℓ : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hl).ne'
  have hsum : (∑ i, sgnC (s i) y) =
      ((∑ i, (if dotC y (s i) then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    unfold sgnC
    rw [dotC_comm]
    split_ifs <;> push_cast <;> rfl
  rw [hsum]
  push_cast
  have hlC : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [← hsq]
  field_simp

/-- The number operator: `ã†_x ã_x` is diagonal with entries `u_x`. -/
lemma num_entry (m : ℕ) (x : Cube n) (u u' : Fock n m) :
    (adagM (k := m - 1) (k' := m) x * aM (k := m - 1) (k' := m) x) u u' =
      if u = u' then (occ u x : ℂ) else 0 := by
  rw [Matrix.mul_apply]
  simp only [aM_apply, adagM_apply]
  rw [show (∑ v : Fock n (m - 1),
      (if Rel x u v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0)) =
      ∑ v : Fock n (m - 1), (if Rel x u v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) *
        (if Rel x u' v then ((Real.sqrt ((occ v x : ℝ) + 1) : ℝ) : ℂ) else 0) else 0) from
      Finset.sum_congr rfl (fun v _ => by split_ifs <;> simp)]
  rw [sum_rel_right]
  by_cases h1 : 1 ≤ occ u x
  · rw [dif_pos h1]
    have hiff : Rel x u' (subOne u x h1) ↔ u = u' := by
      constructor
      · intro h
        apply fock_ext
        intro z
        have := h z
        rw [occ_subOne] at this
        by_cases hz : z = x
        · subst hz
          simp only [if_true] at this
          omega
        · simp only [if_neg hz] at this
          omega
      · rintro rfl z
        rw [occ_subOne]
        by_cases hz : z = x
        · subst hz
          simp only [if_true]
          omega
        · simp only [if_neg hz]
          omega
    by_cases huu : u = u'
    · rw [if_pos (hiff.mpr huu), if_pos huu, occ_subOne]
      simp only [if_true]
      have e1 : ((occ u x - 1 : ℕ) : ℝ) + 1 = (occ u x : ℝ) := by
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [e1, sqrt_nat_mul_self]
    · rw [if_neg (fun h => huu (hiff.mp h)), if_neg huu, mul_zero]
  · rw [dif_neg h1]
    split_ifs with huu
    · have : occ u x = 0 := by omega
      rw [this]
      simp
    · rfl

/-- `∑_x ã†_x ã_x = m · 𝟙` on the `m`-boson sector. -/
lemma num_total (m : ℕ) :
    ∑ x : Cube n, adagM (k := m - 1) (k' := m) x * aM (k := m - 1) (k' := m) x =
      (m : ℂ) • (1 : Matrix (Fock n m) (Fock n m) ℂ) := by
  ext u u'
  rw [Matrix.sum_apply]
  simp_rw [num_entry]
  rw [Matrix.smul_apply, Matrix.one_apply]
  by_cases huu : u = u'
  · simp only [if_pos huu, smul_eq_mul, mul_one]
    rw [← Nat.cast_sum, occ_sum]
  · simp [huu]



/-! ### Lowering the condensate occupation -/

/-- `M` lowers the occupation of the condensate mode by at most `a`. -/
def LowBy {k k' : ℕ} (M : Matrix (Fock n k') (Fock n k) ℂ) (a : ℕ) : Prop :=
  ∀ u w, M u w ≠ 0 → occ w (zeroC n) ≤ occ u (zeroC n) + a

lemma lowBy_adagM {k k' : ℕ} (y : Cube n) : LowBy (adagM (k := k) (k' := k') y) 0 := by
  intro u w h
  rw [adagM_apply] at h
  split_ifs at h with hr
  · have := hr (zeroC n)
    omega
  · exact absurd rfl h

lemma lowBy_aM {k k' : ℕ} (x : Cube n) : LowBy (aM (k := k) (k' := k') x) 1 := by
  intro t w h
  rw [aM_apply] at h
  split_ifs at h with hr
  · have := hr (zeroC n)
    split_ifs at this <;> omega
  · exact absurd rfl h

lemma lowBy_mul {k₁ k₂ k₃ : ℕ} (A : Matrix (Fock n k₁) (Fock n k₂) ℂ)
    (B : Matrix (Fock n k₂) (Fock n k₃) ℂ) (a b : ℕ) (hA : LowBy A a) (hB : LowBy B b) :
    LowBy (A * B) (a + b) := by
  intro u w h
  rw [Matrix.mul_apply] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hA u t (left_ne_zero_of_mul ht)
  have h2 := hB t w (right_ne_zero_of_mul ht)
  omega

lemma lowBy_sum {k k' : ℕ} {ι : Type} (s : Finset ι) (f : ι → Matrix (Fock n k') (Fock n k) ℂ)
    (a : ℕ) (h : ∀ i ∈ s, LowBy (f i) a) : LowBy (∑ i ∈ s, f i) a := by
  intro u w hne
  rw [Matrix.sum_apply] at hne
  obtain ⟨i, hi, hi'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact h i hi u w hi'

lemma lowBy_smul {k k' : ℕ} (c : ℂ) (M : Matrix (Fock n k') (Fock n k) ℂ) (a : ℕ)
    (h : LowBy M a) : LowBy (c • M) a := by
  intro u w hne
  rw [Matrix.smul_apply, smul_eq_mul] at hne
  exact h u w (right_ne_zero_of_mul hne)

lemma lowBy_mono {k k' : ℕ} (M : Matrix (Fock n k') (Fock n k) ℂ) (a b : ℕ) (hab : a ≤ b)
    (h : LowBy M a) : LowBy M b := by
  intro u w hne
  have := h u w hne
  omega

lemma lowBy_one {k : ℕ} : LowBy (1 : Matrix (Fock n k) (Fock n k) ℂ) 0 := by
  intro u w hne
  rw [Matrix.one_apply] at hne
  split_ifs at hne with h
  · subst h
    omega
  · exact absurd rfl hne

lemma lowBy_Gt (ℓ : ℕ) (y : Cube n) : LowBy (Gt (ℓ := ℓ) y) 1 := by
  unfold Gt
  apply lowBy_smul
  apply lowBy_sum
  intro x _
  have := lowBy_mul _ _ 0 1 (lowBy_adagM (k := ℓ - 1) (k' := ℓ) (xorC x y))
    (lowBy_aM (k := ℓ - 1) (k' := ℓ) x)
  simpa using this

lemma lowBy_Gt2 (ℓ : ℕ) (y : Cube n) : LowBy (Gt2 (ℓ := ℓ) y) 2 := by
  unfold Gt2
  exact lowBy_mul _ _ 1 1 (lowBy_Gt ℓ y) (lowBy_Gt ℓ y)

lemma lowBy_Ht (ℓ : ℕ) (y : Cube n) : LowBy (Ht (ℓ := ℓ) y) 2 := by
  unfold Ht
  apply lowBy_smul
  apply lowBy_sum
  intro x _
  apply lowBy_sum
  intro x' _
  have h1 := lowBy_mul _ _ 0 0 (lowBy_adagM (k := ℓ - 1) (k' := ℓ) (xorC x y))
    (lowBy_adagM (k := ℓ - 2) (k' := ℓ - 1) (xorC x' y))
  have h2 := lowBy_mul _ _ _ 1 h1 (lowBy_aM (k := ℓ - 2) (k' := ℓ - 1) x)
  have h3 := lowBy_mul _ _ _ 1 h2 (lowBy_aM (k := ℓ - 1) (k' := ℓ) x')
  simpa using h3

lemma lowBy_pow {ℓ : ℕ} (M : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) (a : ℕ) (h : LowBy M a) (b : ℕ) :
    LowBy (M ^ b) (a * b) := by
  induction b with
  | zero => simpa using (lowBy_one (n := n) (k := ℓ))
  | succ b ih =>
    rw [pow_succ]
    have := lowBy_mul _ _ _ _ ih h
    rw [show a * (b + 1) = a * b + a by ring]
    exact this

lemma lowBy_list_prod {ℓ : ℕ} (L : List (Matrix (Fock n ℓ) (Fock n ℓ) ℂ)) (a : ℕ)
    (h : ∀ M ∈ L, LowBy M a) : LowBy L.prod (a * L.length) := by
  induction L with
  | nil => simpa using (lowBy_one (n := n) (k := ℓ))
  | cons M L ih =>
    rw [List.prod_cons, List.length_cons]
    have h1 := h M (List.mem_cons_self)
    have h2 := ih (fun M' hM' => h M' (List.mem_cons_of_mem _ hM'))
    have := lowBy_mul _ _ _ _ h1 h2
    rw [show a * (L.length + 1) = a + a * L.length by ring]
    exact this

lemma con_cond_iff {ℓ : ℕ} (x : ℝ) (u : Fock n ℓ) :
    (QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) x) u u = if (ℓ : ℝ) - x ≤ (occ u (zeroC n) : ℝ) then 1 else 0 := by
  unfold QMAQCMASpecForr.Con
  rw [Matrix.diagonal_apply_eq]

/-- An operator lowering the condensate by at most `a` maps `m`-condensates into
`(m + a)`-condensates. -/
lemma con_of_lowBy {ℓ : ℕ} (M : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) (m : ℝ) (a : ℕ) (h : LowBy M a) :
    (1 - QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) (m + a)) * M * QMAQCMASpecForr.Con m = 0 := by
  ext u w
  unfold QMAQCMASpecForr.Con
  rw [Matrix.mul_diagonal, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.diagonal_mul,
    Matrix.zero_apply]
  by_cases hw : (ℓ : ℝ) - m ≤ (occ w (zeroC n) : ℝ)
  · rw [if_pos hw, mul_one]
    by_cases hM : M u w = 0
    · rw [hM]
      simp
    · have := h u w hM
      have hu : (ℓ : ℝ) - (m + a) ≤ (occ u (zeroC n) : ℝ) := by
        have : (occ w (zeroC n) : ℝ) ≤ (occ u (zeroC n) : ℝ) + a := by exact_mod_cast this
        linarith
      rw [if_pos hu, one_mul, sub_self]
  · rw [if_neg hw, mul_zero]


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

lemma sum_adagP_mul_conj {k k' : ℕ} :
    ∑ x : Cube n, adagP (k := k) (k' := k') x * (adagP (k := k) (k' := k') x)ᴴ =
      ∑ y : Cube n, adagM (k := k) (k' := k') y * aM (k := k) (k' := k') y := by
  simp_rw [adagP_conj]
  unfold adagP
  simp_rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Finset.smul_sum]
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hc : ((Real.sqrt (2 ^ n))⁻¹ : ℂ) * ((Real.sqrt (2 ^ n))⁻¹ : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2.le]
    push_cast
    rfl
  rw [hc]
  -- exchange the order of summation
  have hsum : ∑ x : Cube n, ∑ y : Cube n, ∑ y' : Cube n,
      (sgnC x y * sgnC x y') • (adagM (k := k) (k' := k') y * aM (k := k) (k' := k') y') =
      ∑ y : Cube n, ∑ y' : Cube n, (∑ x : Cube n, sgnC x y * sgnC x y') •
        (adagM (k := k) (k' := k') y * aM (k := k) (k' := k') y') := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y' _
    rw [Finset.sum_smul]
  rw [hsum]
  simp_rw [sum_sgnC_mul, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]


lemma vecMulVec_mulVec {α β : Type} [Fintype α] [Fintype β] (A : Matrix β α ℂ) (v : α → ℂ) :
    vecMulVec (A *ᵥ v) (star (A *ᵥ v)) = A * vecMulVec v (star v) * Aᴴ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
    Matrix.conjTranspose_apply, star_sum, star_mul']
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Completeness of the position Fock states: `∑_s |s⟩⟨s| = ℓ! · 𝟙` for the unnormalized
states `â†_{s₁} ⋯ â†_{s_ℓ}|vac⟩`. -/
lemma sum_createPos_outer (ℓ : ℕ) :
    ∑ s : Fin ℓ → Cube n, vecMulVec (createPos ℓ s) (star (createPos ℓ s)) =
      ((ℓ.factorial : ℕ) : ℂ) • (1 : Matrix (Fock n ℓ) (Fock n ℓ) ℂ) := by
  induction ℓ with
  | zero =>
    rw [Fintype.sum_unique]
    ext u w
    have hu : u = w := fock_ext (fun x => by
      have h1 := occ_le u x
      have h2 := occ_le w x
      omega)
    subst hu
    simp [createPos, vac, vecMulVec_apply]
  | succ ℓ ih =>
    have hsplit : ∑ s : Fin (ℓ + 1) → Cube n, vecMulVec (createPos (ℓ + 1) s)
        (star (createPos (ℓ + 1) s)) =
        ∑ x : Cube n, ∑ t : Fin ℓ → Cube n,
          vecMulVec (adagP (k := ℓ) (k' := ℓ + 1) x *ᵥ createPos ℓ t)
            (star (adagP (k := ℓ) (k' := ℓ + 1) x *ᵥ createPos ℓ t)) := by
      rw [← Fintype.sum_prod_type']
      rw [← (Fin.consEquiv (fun _ : Fin (ℓ + 1) => Cube n)).sum_comp]
      apply Finset.sum_congr rfl
      intro p _
      show vecMulVec (adagP (k := ℓ) (k' := ℓ + 1) ((Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) 0) *ᵥ
          createPos ℓ (fun i => (Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) i.succ))
          (star (adagP (k := ℓ) (k' := ℓ + 1) ((Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) 0) *ᵥ
          createPos ℓ (fun i => (Fin.cons p.1 p.2 : Fin (ℓ + 1) → Cube n) i.succ))) = _
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [hsplit]
    simp_rw [vecMulVec_mulVec, ← Matrix.sum_mul, ← Matrix.mul_sum, ih, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one]
    rw [← Finset.smul_sum, sum_adagP_mul_conj]
    have hN := num_total (n := n) (ℓ + 1)
    rw [show (ℓ + 1 - 1) = ℓ from rfl] at hN
    rw [hN, smul_smul]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    ring

lemma vecMulVec_smul_smul {α : Type} (a b : ℂ) (v w : α → ℂ) :
    vecMulVec (a • v) (b • w) = (a * b) • vecMulVec v w := by
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

/-- `∑_S |tt_S⟩⟨tt_S| = 𝟙`. -/
lemma diagPos_one (ℓ : ℕ) :
    diagPos (n := n) (ℓ := ℓ) (fun _ => (1 : ℂ)) = 1 := by
  unfold diagPos ttVec
  have hterm : ∀ s : Fin ℓ → Cube n, ((msumWeight s : ℂ) * 1) •
      vecMulVec (((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)))⁻¹ : ℂ) • createPos ℓ s)
        (star (((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)))⁻¹ : ℂ) • createPos ℓ s)) =
      (((ℓ.factorial : ℕ) : ℂ)⁻¹) • vecMulVec (createPos ℓ s) (star (createPos ℓ s)) := by
    intro s
    have hP : 0 < ∏ x, ((cnt s x).factorial : ℝ) :=
      Finset.prod_pos (fun x _ => by exact_mod_cast Nat.factorial_pos _)
    have hsq := Real.mul_self_sqrt hP.le
    have hspos : 0 < Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) := Real.sqrt_pos.mpr hP
    rw [star_smul, vecMulVec_smul_smul, smul_smul]
    · congr 1
      unfold msumWeight
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]
      have hF : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos _
      have hsC : ((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast hspos.ne'
      have hFC : ((ℓ.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
      have hPC : ((∏ x, ((cnt s x).factorial : ℝ) : ℝ) : ℂ) =
          ((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) : ℝ) : ℂ) *
            ((Real.sqrt (∏ x, ((cnt s x).factorial : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, hsq]
      push_cast at hPC ⊢
      rw [hPC]
      field_simp
  rw [Finset.sum_congr rfl (fun s _ => hterm s), ← Finset.smul_sum, sum_createPos_outer, smul_smul]
  have hF : (0 : ℝ) < ℓ.factorial := by exact_mod_cast Nat.factorial_pos _
  have hFC : ((ℓ.factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hF.ne'
  rw [inv_mul_cancel₀ hFC, one_smul]


lemma mul_vecMulVec' {α β : Type} [Fintype α] (M : Matrix β α ℂ) (v w : α → ℂ) :
    M * vecMulVec v w = vecMulVec (M *ᵥ v) w := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma diag_eigen (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (s : Fin ℓ → Cube n) :
    Gt2 (ℓ := ℓ) y * vecMulVec (ttVec s) (star (ttVec s)) =
      (gammaS s y : ℂ) • vecMulVec (ttVec s) (star (ttVec s)) := by
  rw [mul_vecMulVec']
  have h : Gt2 (ℓ := ℓ) y *ᵥ ttVec s = (gammaS s y : ℂ) • ttVec s := by
    unfold ttVec
    rw [Matrix.mulVec_smul, Gt2_createPos ℓ hℓ y s, smul_comm]
  rw [h]
  ext i j
  simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

lemma diagPos_mul_gamma (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (f : (Fin ℓ → Cube n) → ℂ) :
    diagPos (fun s => (gammaS s y : ℂ) * f s) = Gt2 (ℓ := ℓ) y * diagPos f := by
  unfold diagPos
  rw [Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_smul, diag_eigen ℓ hℓ y s, smul_smul]
  congr 1
  ring

lemma diagPos_pow_gamma (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (y : Cube n) (f : (Fin ℓ → Cube n) → ℂ) (b : ℕ) :
    diagPos (fun s => (gammaS s y : ℂ) ^ b * f s) = Gt2 (ℓ := ℓ) y ^ b * diagPos f := by
  induction b with
  | zero => simp
  | succ b ih =>
    have : (fun s => (gammaS s y : ℂ) ^ (b + 1) * f s) =
        (fun s => (gammaS s y : ℂ) * ((gammaS s y : ℂ) ^ b * f s)) := by
      funext s
      ring
    rw [this, diagPos_mul_gamma ℓ hℓ y, ih, pow_succ', Matrix.mul_assoc]

lemma diagPos_sum (ℓ : ℕ) {ι : Type} (S : Finset ι) (c : ι → ℂ) (g : ι → (Fin ℓ → Cube n) → ℂ) :
    diagPos (fun s => ∑ i ∈ S, c i * g i s) = ∑ i ∈ S, c i • diagPos (g i) := by
  unfold diagPos
  simp_rw [Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro s _
  congr 1
  ring

/-- The monomial case of the second part of Fact 11.5. -/
lemma monomial_case (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (r : ℕ) (v : Cube n →₀ ℕ) :
    ∀ D : ℕ, (v.sum fun _ e => e) ≤ D →
      (1 - QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) ((r : ℝ) + 2 * D)) *
        diagPos (fun s => (((∏ y, (gammaS s y) ^ (v y) : ℝ)) : ℂ)) *
          QMAQCMASpecForr.Con (r : ℝ) = 0 := by
  induction v using Finsupp.induction with
  | zero =>
    intro D _
    have h1 : (fun s : Fin ℓ → Cube n => (((∏ y, (gammaS s y) ^ ((0 : Cube n →₀ ℕ) y) : ℝ)) : ℂ)) =
        fun _ => (1 : ℂ) := by
      funext s
      simp
    rw [h1, diagPos_one]
    have := con_of_lowBy (n := n) (ℓ := ℓ) 1 (r : ℝ) (2 * D)
      (lowBy_mono _ 0 _ (Nat.zero_le _) lowBy_one)
    push_cast at this
    exact this
  | single_add a b f ha hb ih =>
    intro D hD
    have hdeg : ((Finsupp.single a b + f).sum fun _ e => e) = b + (f.sum fun _ e => e) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [hdeg] at hD
    have hfun : (fun s : Fin ℓ → Cube n =>
        (((∏ y, (gammaS s y) ^ ((Finsupp.single a b + f) y) : ℝ)) : ℂ)) =
        fun s => (gammaS s a : ℂ) ^ b * (((∏ y, (gammaS s y) ^ (f y) : ℝ)) : ℂ) := by
      funext s
      simp only [Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
      rw [Finset.prod_eq_single a]
      · simp
      · intro y _ hy
        rw [Finsupp.single_apply, if_neg (Ne.symm hy), pow_zero]
      · intro h
        exact absurd (Finset.mem_univ a) h
    rw [hfun, diagPos_pow_gamma ℓ hℓ a]
    set D' := D - b with hD'
    have hIH := ih D' (by omega)
    set X := diagPos (n := n) (ℓ := ℓ) (fun s => (((∏ y, (gammaS s y) ^ (f y) : ℝ)) : ℂ)) with hX
    have hXc : X * QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) (r : ℝ) =
        QMAQCMASpecForr.Con ((r : ℝ) + 2 * D') * X * QMAQCMASpecForr.Con (r : ℝ) := by
      have := hIH
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at this
      exact this
    have hlow := con_of_lowBy (n := n) (ℓ := ℓ) (Gt2 (ℓ := ℓ) a ^ b) ((r : ℝ) + 2 * D') (2 * b)
      (lowBy_pow _ 2 (lowBy_Gt2 ℓ a) b)
    have hcast : (r : ℝ) + 2 * D' + ((2 * b : ℕ) : ℝ) = (r : ℝ) + 2 * D := by
      rw [hD']
      push_cast [Nat.cast_sub (show b ≤ D by omega)]
      ring
    rw [hcast] at hlow
    calc (1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * (Gt2 (ℓ := ℓ) a ^ b * X) *
          QMAQCMASpecForr.Con (r : ℝ)
        = (1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * Gt2 (ℓ := ℓ) a ^ b *
            (X * QMAQCMASpecForr.Con (r : ℝ)) := by simp only [Matrix.mul_assoc]
      _ = (1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * Gt2 (ℓ := ℓ) a ^ b *
            (QMAQCMASpecForr.Con ((r : ℝ) + 2 * D') * X * QMAQCMASpecForr.Con (r : ℝ)) := by
          rw [← hXc]
      _ = ((1 - QMAQCMASpecForr.Con ((r : ℝ) + 2 * D)) * Gt2 (ℓ := ℓ) a ^ b *
            QMAQCMASpecForr.Con ((r : ℝ) + 2 * D')) * (X * QMAQCMASpecForr.Con (r : ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hlow, Matrix.zero_mul]


lemma xorC_xorC (x y : Cube n) : xorC (xorC x y) y = x := by
  funext i
  simp [xorC]

/-- `G̃_y² = H̃_y + 𝟙` on `ℓ ≥ 1` bosons. -/
lemma Gt2_eq (ℓ' : ℕ) (y : Cube n) :
    Gt2 (ℓ := ℓ' + 1) y = Ht (ℓ := ℓ' + 1) y + 1 := by
  have hAA : ∀ x x' : Cube n,
      adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * aM (k := ℓ') (k' := ℓ' + 1) x *
        (adagM (k := ℓ') (k' := ℓ' + 1) (xorC x' y) * aM (k := ℓ') (k' := ℓ' + 1) x') =
      adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * adagM (k := ℓ' - 1) (k' := ℓ') (xorC x' y) *
        aM (k := ℓ' - 1) (k' := ℓ') x * aM (k := ℓ') (k' := ℓ' + 1) x' +
      (if x = xorC x' y then
        adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * aM (k := ℓ') (k' := ℓ' + 1) x' else 0) := by
    intro x x'
    rw [show adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * aM (k := ℓ') (k' := ℓ' + 1) x *
        (adagM (k := ℓ') (k' := ℓ' + 1) (xorC x' y) * aM (k := ℓ') (k' := ℓ' + 1) x') =
        adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) *
          (aM (k := ℓ') (k' := ℓ' + 1) x * adagM (k := ℓ') (k' := ℓ' + 1) (xorC x' y)) *
            aM (k := ℓ') (k' := ℓ' + 1) x' by simp only [Matrix.mul_assoc]]
    rw [ccr1, Matrix.mul_add, Matrix.add_mul]
    split_ifs with hx
    · simp only [Matrix.mul_one, Matrix.mul_assoc]
    · simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, Matrix.mul_assoc]
  have h2 : ∀ x' : Cube n, (∑ x : Cube n, if x = xorC x' y then
      adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * aM (k := ℓ') (k' := ℓ' + 1) x' else 0) =
      adagM (k := ℓ') (k' := ℓ' + 1) x' * aM (k := ℓ') (k' := ℓ' + 1) x' := by
    intro x'
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true, xorC_xorC]
  have hsum : ∑ x : Cube n, ∑ x' : Cube n,
      adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * aM (k := ℓ') (k' := ℓ' + 1) x *
        (adagM (k := ℓ') (k' := ℓ' + 1) (xorC x' y) * aM (k := ℓ') (k' := ℓ' + 1) x') =
      (∑ x : Cube n, ∑ x' : Cube n,
        adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * adagM (k := ℓ' - 1) (k' := ℓ') (xorC x' y) *
          aM (k := ℓ' - 1) (k' := ℓ') x * aM (k := ℓ') (k' := ℓ' + 1) x') +
      ((ℓ' + 1 : ℕ) : ℂ) • (1 : Matrix (Fock n (ℓ' + 1)) (Fock n (ℓ' + 1)) ℂ) := by
    simp_rw [hAA, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    simp_rw [h2]
    exact num_total (ℓ' + 1)
  have hG : Gt (ℓ := ℓ' + 1) y = ((Real.sqrt ((ℓ' + 1 : ℕ) : ℝ))⁻¹ : ℂ) •
      ∑ x : Cube n, adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * aM (k := ℓ') (k' := ℓ' + 1) x :=
    rfl
  have hH : Ht (ℓ := ℓ' + 1) y = (((ℓ' + 1 : ℕ) : ℂ)⁻¹) •
      ∑ x : Cube n, ∑ x' : Cube n,
        adagM (k := ℓ') (k' := ℓ' + 1) (xorC x y) * adagM (k := ℓ' - 1) (k' := ℓ') (xorC x' y) *
          aM (k := ℓ' - 1) (k' := ℓ') x * aM (k := ℓ') (k' := ℓ' + 1) x' := rfl
  unfold Gt2
  rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul]
  simp_rw [Matrix.mul_sum]
  rw [hsum, hH, smul_add, smul_smul]
  have hl : (0 : ℝ) < ((ℓ' + 1 : ℕ) : ℝ) := by positivity
  have hcc : ((Real.sqrt ((ℓ' + 1 : ℕ) : ℝ))⁻¹ : ℂ) * ((Real.sqrt ((ℓ' + 1 : ℕ) : ℝ))⁻¹ : ℂ) =
      (((ℓ' + 1 : ℕ) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hl.le]
    push_cast
    rfl
  rw [hcc]
  have hlC : (((ℓ' + 1 : ℕ) : ℂ)) ≠ 0 := by exact_mod_cast hl.ne'
  rw [inv_mul_cancel₀ hlC, one_smul]



/-! ### Vector estimates -/

/-- `u − e_z` as an element of the sector `m` (for `u` in sector `m + 1`). -/
abbrev subOne' {m : ℕ} (u : Fock n (m + 1)) (z : Cube n) (h : 1 ≤ occ u z) : Fock n m :=
  subOne u z h

/-- Summation over a hop `u = t + e_z`. -/
lemma sum_hop {m : ℕ} (z : Cube n) (F : Fock n m → Fock n (m + 1) → ℝ) :
    ∑ u : Fock n (m + 1), (if h : 1 ≤ occ u z then F (subOne u z h) u else 0) =
      ∑ t : Fock n m, F t (addOne t z) := by
  have h1 : ∀ t : Fock n m, F t (addOne t z) =
      ∑ u : Fock n (m + 1), (if Rel z u t then F t u else 0) := by
    intro t
    rw [Finset.sum_eq_single (addOne t z)]
    · rw [if_pos ((rel_iff_addOne z _ t).mpr rfl)]
    · intro u _ hu
      rw [if_neg]
      intro hr
      exact hu ((rel_iff_addOne z u t).mp hr)
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h2 : ∀ u : Fock n (m + 1), (if h : 1 ≤ occ u z then F (subOne u z h) u else 0) =
      ∑ t : Fock n m, (if Rel z u t then F t u else 0) := by
    intro u
    split_ifs with h
    · rw [Finset.sum_eq_single (subOne' u z h)]
      · rw [if_pos ((rel_iff_subOne z u _).mpr ⟨h, rfl⟩)]
      · intro t _ ht
        rw [if_neg]
        intro hr
        obtain ⟨_, rfl⟩ := (rel_iff_subOne z u t).mp hr
        exact ht rfl
      · intro hh
        exact absurd (Finset.mem_univ _) hh
    · symm
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg]
      intro hr
      obtain ⟨h', _⟩ := (rel_iff_subOne z u t).mp hr
      exact h h'
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma aM_mulVec {m : ℕ} (x : Cube n) (φ : Fock n (m + 1) → ℂ) (t : Fock n m) :
    (aM (k := m) (k' := m + 1) x *ᵥ φ) t =
      ((Real.sqrt ((occ t x : ℝ) + 1) : ℝ) : ℂ) * φ (addOne t x) := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [aM_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (addOne t x)]
  · rw [if_pos ((rel_iff_addOne x _ t).mpr rfl)]
  · intro u _ hu
    rw [if_neg]
    intro hr
    exact hu ((rel_iff_addOne x u t).mp hr)
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma adagM_mulVec {m : ℕ} (z : Cube n) (ψ : Fock n m → ℂ) (u : Fock n (m + 1)) :
    (adagM (k := m) (k' := m + 1) z *ᵥ ψ) u =
      if h : 1 ≤ occ u z then ((Real.sqrt (occ u z : ℝ) : ℝ) : ℂ) * ψ (subOne u z h) else 0 := by
  rw [Matrix.mulVec, dotProduct]
  simp_rw [adagM_apply, ite_mul, zero_mul]
  split_ifs with h
  · rw [Finset.sum_eq_single (subOne' u z h)]
    · rw [if_pos ((rel_iff_subOne z u _).mpr ⟨h, rfl⟩)]
      congr 3
      rw [occ_subOne]
      simp only [if_true]
      push_cast [Nat.cast_sub h]
      ring
    · intro t _ ht
      rw [if_neg]
      intro hr
      obtain ⟨_, rfl⟩ := (rel_iff_subOne z u t).mp hr
      exact ht rfl
    · intro hh
      exact absurd (Finset.mem_univ _) hh
  · apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    intro hr
    obtain ⟨h', _⟩ := (rel_iff_subOne z u t).mp hr
    exact h h'


/-- `∑_t G(t + e_x) ≤ ∑_w G(w)` for `G ≥ 0`. -/
lemma sum_addOne_le {m : ℕ} (x : Cube n) (G : Fock n (m + 1) → ℝ) (hG : ∀ w, 0 ≤ G w) :
    ∑ t : Fock n m, G (addOne t x) ≤ ∑ w, G w := by
  rw [← sum_hop x (fun _ w => G w)]
  apply Finset.sum_le_sum
  intro w _
  split_ifs
  · exact le_rfl
  · exact hG w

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

/-- The Euclidean norm on functions. -/
noncomputable def enorm2 {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

lemma enorm2_sq {ι : Type} [Fintype ι] (v : ι → ℂ) : enorm2 v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  unfold enorm2
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _))]

lemma enorm2_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ enorm2 v := norm_nonneg _

lemma enorm2_add_le {ι : Type} [Fintype ι] (v w : ι → ℂ) :
    enorm2 (v + w) ≤ enorm2 v + enorm2 w := by
  unfold enorm2
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma enorm2_smul {ι : Type} [Fintype ι] (c : ℂ) (v : ι → ℂ) :
    enorm2 (c • v) = ‖c‖ * enorm2 v := by
  unfold enorm2
  rw [WithLp.toLp_smul, norm_smul]

lemma enorm2_le_of_sq {ι κ : Type} [Fintype ι] [Fintype κ] (v : ι → ℂ) (w : κ → ℂ) (C : ℝ)
    (hC : 0 ≤ C) (h : ∑ i, ‖v i‖ ^ 2 ≤ C ^ 2 * ∑ i, ‖w i‖ ^ 2) : enorm2 v ≤ C * enorm2 w := by
  rw [← enorm2_sq, ← enorm2_sq] at h
  have h2 : enorm2 v ^ 2 ≤ (C * enorm2 w) ^ 2 := by rw [mul_pow]; exact h
  exact (pow_le_pow_iff_left₀ (enorm2_nonneg v) (by have := enorm2_nonneg w; positivity)
    (by norm_num : (2 : ℕ) ≠ 0)).mp h2


/-- Moving one boson from mode `x` to mode `z`. -/
noncomputable def hop (m : ℕ) (x z : Cube n) : Matrix (Fock n (m + 1)) (Fock n (m + 1)) ℂ :=
  adagM (k := m) (k' := m + 1) z * aM (k := m) (k' := m + 1) x

lemma hop_mulVec (m : ℕ) (x z : Cube n) (φ : Fock n (m + 1) → ℂ) (u : Fock n (m + 1)) :
    (hop m x z *ᵥ φ) u =
      if h : 1 ≤ occ u z then ((Real.sqrt (occ u z : ℝ) : ℝ) : ℂ) *
        (((Real.sqrt ((occ (subOne' u z h) x : ℝ) + 1) : ℝ) : ℂ) * φ (addOne (subOne' u z h) x))
      else 0 := by
  rw [hop, ← Matrix.mulVec_mulVec, adagM_mulVec]
  split_ifs with h
  · rw [aM_mulVec]
  · rfl

lemma Gt_mulVec (m : ℕ) (y : Cube n) (φ : Fock n (m + 1) → ℂ) :
    Gt (ℓ := m + 1) y *ᵥ φ =
      ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℂ) • ∑ x, hop m x (xorC x y) *ᵥ φ := by
  unfold Gt
  rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
  rfl

/-- The modes other than `0` and `y`. -/
def P (y x : Cube n) : Prop := x ≠ zeroC n ∧ x ≠ y

lemma xorC_eq_self_iff (x y : Cube n) : xorC x y = y ↔ x = zeroC n := by
  constructor
  · intro h
    funext i
    have := congrFun h i
    simp only [xorC, zeroC] at this ⊢
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro rfl
    funext i
    simp [xorC, zeroC]

lemma P_xorC (y x : Cube n) : P y (xorC x y) ↔ P y x := by
  unfold P
  rw [Ne, xorC_eq_zero_iff, Ne, xorC_eq_self_iff]
  tauto

/-- Number of bosons outside the modes `0` and `y`. -/
noncomputable def NS {k : ℕ} (y : Cube n) (w : Fock n k) : ℕ :=
  ∑ x, if P y x then occ w x else 0

lemma NS_addOne {k : ℕ} (y : Cube n) (t : Fock n k) (z : Cube n) :
    NS y (addOne t z) = NS y t + (if P y z then 1 else 0) := by
  unfold NS
  simp_rw [occ_addOne]
  have hsplit : ∀ x : Cube n, (if P y x then occ t x + (if x = z then 1 else 0) else 0) =
      (if P y x then occ t x else 0) + (if P y x then (if x = z then 1 else 0) else 0) := by
    intro x
    split_ifs <;> omega
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single z]
  · simp
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma NS_subOne {m : ℕ} (y : Cube n) (w : Fock n (m + 1)) (x : Cube n) (h : 1 ≤ occ w x) :
    NS y (subOne' w x h) + (if P y x then 1 else 0) = NS y w := by
  have h1 := NS_addOne y (subOne' w x h) x
  have h2 : addOne (subOne' w x h) x = w := by
    apply fock_ext
    intro z
    rw [occ_addOne]
    show occ w z - (if z = x then 1 else 0) + (if z = x then 1 else 0) = occ w z
    split_ifs with hz
    · subst hz
      omega
    · omega
  rw [h2] at h1
  omega

lemma sum_P_occ_xor {k : ℕ} (y : Cube n) (u : Fock n k) :
    ∑ x, (if P y x then (occ u (xorC x y) : ℝ) else 0) = (NS y u : ℝ) := by
  unfold NS
  push_cast
  rw [← Equiv.sum_comp (xorC_invol y).toPerm]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Function.Involutive.coe_toPerm, P_xorC, xorC_xorC]


lemma occ_subOne'_self {m : ℕ} (u : Fock n (m + 1)) (z : Cube n) (h : 1 ≤ occ u z) :
    (occ (subOne' u z h) z : ℝ) + 1 = occ u z := by
  have : occ (subOne' u z h) z = occ u z - 1 := by
    show occ u z - (if z = z then 1 else 0) = occ u z - 1
    simp
  rw [this]
  push_cast [Nat.cast_sub h]
  ring

lemma occ_subOne'_ne {m : ℕ} (u : Fock n (m + 1)) (z x : Cube n) (h : 1 ≤ occ u z) (hx : x ≠ z) :
    occ (subOne' u z h) x = occ u x := by
  show occ u x - (if x = z then 1 else 0) = occ u x
  simp [hx]

/-- The pointwise Cauchy–Schwarz step for the off-condensate hopping. -/
lemma est1_pt (m : ℕ) (y : Cube n) (φ : Fock n (m + 1) → ℂ) (u : Fock n (m + 1)) :
    ‖∑ x, (if P y x then (hop m x (xorC x y) *ᵥ φ) u else 0)‖ ^ 2 ≤
      (NS y u : ℝ) * ∑ x, (if P y x then
        (if h : 1 ≤ occ u (xorC x y) then
          ((occ (subOne' u (xorC x y) h) x : ℝ) + 1) * ‖φ (addOne (subOne' u (xorC x y) h) x)‖ ^ 2
        else 0) else 0) := by
  set b : Cube n → ℝ := fun x => if h : 1 ≤ occ u (xorC x y) then
      Real.sqrt ((occ (subOne' u (xorC x y) h) x : ℝ) + 1) *
        ‖φ (addOne (subOne' u (xorC x y) h) x)‖ else 0 with hb
  have hnorm : ∀ x, ‖(hop m x (xorC x y) *ᵥ φ) u‖ = Real.sqrt (occ u (xorC x y) : ℝ) * b x := by
    intro x
    rw [hop_mulVec]
    simp only [hb]
    split_ifs with h
    · rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    · simp
  have h1 : ‖∑ x, (if P y x then (hop m x (xorC x y) *ᵥ φ) u else 0)‖ ≤
      ∑ x, (if P y x then Real.sqrt (occ u (xorC x y) : ℝ) else 0) * (if P y x then b x else 0) := by
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum ?_)
    intro x _
    split_ifs
    · rw [hnorm]
    · simp
  have hb0 : ∀ x, 0 ≤ b x := by
    intro x
    simp only [hb]
    split_ifs
    · positivity
    · exact le_rfl
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun x => if P y x then Real.sqrt (occ u (xorC x y) : ℝ) else 0) (fun x => if P y x then b x else 0)
  have h3 : ∑ x, (if P y x then Real.sqrt (occ u (xorC x y) : ℝ) else 0) ^ 2 = (NS y u : ℝ) := by
    rw [← sum_P_occ_xor]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs
    · rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    · simp
  have h4 : ∑ x, (if P y x then b x else 0) ^ 2 = ∑ x, (if P y x then
        (if h : 1 ≤ occ u (xorC x y) then
          ((occ (subOne' u (xorC x y) h) x : ℝ) + 1) * ‖φ (addOne (subOne' u (xorC x y) h) x)‖ ^ 2
        else 0) else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    simp only [hb]
    split_ifs
    · rw [mul_pow, Real.sq_sqrt (by positivity)]
    · simp
    · simp
  have hsum0 : 0 ≤ ∑ x, (if P y x then Real.sqrt (occ u (xorC x y) : ℝ) else 0) *
      (if P y x then b x else 0) := by
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact mul_nonneg (Real.sqrt_nonneg _) (hb0 x)
    · simp
  calc ‖∑ x, (if P y x then (hop m x (xorC x y) *ᵥ φ) u else 0)‖ ^ 2
      ≤ (∑ x, (if P y x then Real.sqrt (occ u (xorC x y) : ℝ) else 0) *
          (if P y x then b x else 0)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = _ := by rw [h3, h4]


lemma est1_x (m : ℕ) (y : Cube n) (φ : Fock n (m + 1) → ℂ) (x : Cube n) (hx : P y x) :
    ∑ u : Fock n (m + 1), (NS y u : ℝ) *
        (if h : 1 ≤ occ u (xorC x y) then
          ((occ (subOne' u (xorC x y) h) x : ℝ) + 1) * ‖φ (addOne (subOne' u (xorC x y) h) x)‖ ^ 2
        else 0) =
      ∑ w : Fock n (m + 1), (NS y w : ℝ) * (occ w x : ℝ) * ‖φ w‖ ^ 2 := by
  have hz : P y (xorC x y) := (P_xorC y x).mpr hx
  have e1 : ∀ u : Fock n (m + 1), (NS y u : ℝ) *
      (if h : 1 ≤ occ u (xorC x y) then
        ((occ (subOne' u (xorC x y) h) x : ℝ) + 1) * ‖φ (addOne (subOne' u (xorC x y) h) x)‖ ^ 2
      else 0) =
      (if h : 1 ≤ occ u (xorC x y) then
        (fun (t : Fock n m) (u : Fock n (m + 1)) =>
          (NS y u : ℝ) * (((occ t x : ℝ) + 1) * ‖φ (addOne t x)‖ ^ 2)) (subOne' u (xorC x y) h) u
      else 0) := by
    intro u
    split_ifs <;> simp
  simp_rw [e1]
  rw [sum_hop (xorC x y) (fun (t : Fock n m) (u : Fock n (m + 1)) =>
    (NS y u : ℝ) * (((occ t x : ℝ) + 1) * ‖φ (addOne t x)‖ ^ 2))]
  simp only [NS_addOne, if_pos hz]
  have e2 : ∀ t : Fock n m, ((NS y t + 1 : ℕ) : ℝ) * (((occ t x : ℝ) + 1) * ‖φ (addOne t x)‖ ^ 2) =
      (fun (t : Fock n m) (w : Fock n (m + 1)) =>
        ((NS y t : ℝ) + 1) * ((occ t x : ℝ) + 1) * ‖φ w‖ ^ 2) t (addOne t x) := by
    intro t
    push_cast
    ring
  simp_rw [e2]
  rw [← sum_hop x (fun (t : Fock n m) (w : Fock n (m + 1)) =>
    ((NS y t : ℝ) + 1) * ((occ t x : ℝ) + 1) * ‖φ w‖ ^ 2)]
  apply Finset.sum_congr rfl
  intro w _
  split_ifs with h
  · have h1 := NS_subOne y w x h
    rw [if_pos hx] at h1
    have h1' : (NS y (subOne' w x h) : ℝ) + 1 = NS y w := by exact_mod_cast h1
    show ((NS y (subOne' w x h) : ℝ) + 1) * ((occ (subOne' w x h) x : ℝ) + 1) * ‖φ w‖ ^ 2 = _
    rw [h1', occ_subOne'_self]
  · have : occ w x = 0 := by omega
    simp [this]

lemma est1 (m : ℕ) (y : Cube n) (φ : Fock n (m + 1) → ℂ) :
    ∑ u, ‖∑ x, (if P y x then (hop m x (xorC x y) *ᵥ φ) u else 0)‖ ^ 2 ≤
      ∑ w : Fock n (m + 1), (NS y w : ℝ) ^ 2 * ‖φ w‖ ^ 2 := by
  refine le_trans (Finset.sum_le_sum (fun u _ => est1_pt m y φ u)) ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have e : ∀ x : Cube n, ∑ u : Fock n (m + 1), (NS y u : ℝ) * (if P y x then
        (if h : 1 ≤ occ u (xorC x y) then
          ((occ (subOne' u (xorC x y) h) x : ℝ) + 1) * ‖φ (addOne (subOne' u (xorC x y) h) x)‖ ^ 2
        else 0) else 0) =
      ∑ w : Fock n (m + 1), (if P y x then (NS y w : ℝ) * (occ w x : ℝ) * ‖φ w‖ ^ 2 else 0) := by
    intro x
    by_cases hx : P y x
    · simp only [if_pos hx]
      exact est1_x m y φ x hx
    · simp [hx]
  simp_rw [e]
  rw [Finset.sum_comm]
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro w _
  have : ∑ x, (if P y x then (NS y w : ℝ) * (occ w x : ℝ) * ‖φ w‖ ^ 2 else 0) =
      (NS y w : ℝ) * ‖φ w‖ ^ 2 * ∑ x, (if P y x then (occ w x : ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs <;> ring
  rw [this]
  have hNS : ∑ x, (if P y x then (occ w x : ℝ) else 0) = (NS y w : ℝ) := by
    unfold NS
    push_cast
    rfl
  rw [hNS]
  ring


lemma amgm2 (X Y s : ℝ) (hs : 0 < s) : 2 * (X * Y) ≤ s * X ^ 2 + Y ^ 2 / s := by
  have h : 0 ≤ (s * X - Y) ^ 2 / s := by positivity
  have e : (s * X - Y) ^ 2 / s = s * X ^ 2 - 2 * (X * Y) + Y ^ 2 / s := by
    field_simp
    ring
  linarith

/-- The pointwise estimate for the two-mode (condensate) hopping. -/
lemma est2_pt (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (φ : Fock n (m + 1) → ℂ) (s : ℝ) (hs : 0 < s)
    (u : Fock n (m + 1)) :
    ‖(hop m (zeroC n) y *ᵥ φ) u + (hop m y (zeroC n) *ᵥ φ) u‖ ^ 2 ≤
      (if h : 1 ≤ occ u y then
        ((occ u y : ℝ) * ((occ (subOne' u y h) (zeroC n) : ℝ) + 1) +
          s * ((occ (subOne' u y h) (zeroC n) : ℝ) * ((occ (subOne' u y h) (zeroC n) : ℝ) + 1))) *
          ‖φ (addOne (subOne' u y h) (zeroC n))‖ ^ 2 else 0) +
      (if h : 1 ≤ occ u (zeroC n) then
        ((occ u (zeroC n) : ℝ) * ((occ (subOne' u (zeroC n) h) y : ℝ) + 1) +
          ((occ (subOne' u (zeroC n) h) y : ℝ) * ((occ (subOne' u (zeroC n) h) y : ℝ) + 1)) / s) *
          ‖φ (addOne (subOne' u (zeroC n) h) y)‖ ^ 2 else 0) := by
  have hy' : zeroC n ≠ y := fun h => hy h.symm
  set A := (hop m (zeroC n) y *ᵥ φ) u with hA
  set B := (hop m y (zeroC n) *ᵥ φ) u with hB
  have hsq : ‖A + B‖ ^ 2 ≤ ‖A‖ ^ 2 + ‖B‖ ^ 2 + 2 * (‖A‖ * ‖B‖) := by
    have := norm_add_le A B
    nlinarith [norm_nonneg (A + B), norm_nonneg A, norm_nonneg B]
  refine le_trans hsq ?_
  rw [hA, hB, hop_mulVec, hop_mulVec]
  by_cases h1 : 1 ≤ occ u y
  · by_cases h2 : 1 ≤ occ u (zeroC n)
    · rw [dif_pos h1, dif_pos h2, dif_pos h1, dif_pos h2]
      have e1 : occ (subOne' u y h1) (zeroC n) = occ u (zeroC n) := occ_subOne'_ne u y _ h1 hy'
      have e2 : occ (subOne' u (zeroC n) h2) y = occ u y := occ_subOne'_ne u _ y h2 hy
      rw [e1, e2]
      set a : ℝ := (occ u (zeroC n) : ℝ) with ha
      set c : ℝ := (occ u y : ℝ) with hc
      set p : ℝ := ‖φ (addOne (subOne' u y h1) (zeroC n))‖ with hp
      set q : ℝ := ‖φ (addOne (subOne' u (zeroC n) h2) y)‖ with hq
      have ha0 : 0 ≤ a := Nat.cast_nonneg _
      have hc0 : 0 ≤ c := Nat.cast_nonneg _
      have hnA : ‖((Real.sqrt c : ℝ) : ℂ) * (((Real.sqrt (a + 1) : ℝ) : ℂ) *
          φ (addOne (subOne' u y h1) (zeroC n)))‖ = Real.sqrt c * Real.sqrt (a + 1) * p := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      have hnB : ‖((Real.sqrt a : ℝ) : ℂ) * (((Real.sqrt (c + 1) : ℝ) : ℂ) *
          φ (addOne (subOne' u (zeroC n) h2) y))‖ = Real.sqrt a * Real.sqrt (c + 1) * q := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      rw [hnA, hnB]
      have sA : (Real.sqrt c * Real.sqrt (a + 1) * p) ^ 2 = c * (a + 1) * p ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt (by linarith)]
      have sB : (Real.sqrt a * Real.sqrt (c + 1) * q) ^ 2 = a * (c + 1) * q ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt ha0, Real.sq_sqrt (by linarith)]
      have hX : (Real.sqrt c * Real.sqrt (a + 1) * p) * (Real.sqrt a * Real.sqrt (c + 1) * q) =
          (Real.sqrt (a * (a + 1)) * p) * (Real.sqrt (c * (c + 1)) * q) := by
        rw [Real.sqrt_mul ha0, Real.sqrt_mul hc0]
        ring
      have hm := amgm2 (Real.sqrt (a * (a + 1)) * p) (Real.sqrt (c * (c + 1)) * q) s hs
      have s1 : (Real.sqrt (a * (a + 1)) * p) ^ 2 = a * (a + 1) * p ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      have s2 : (Real.sqrt (c * (c + 1)) * q) ^ 2 = c * (c + 1) * q ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [sA, sB, hX]
      rw [s1, s2] at hm
      have e3 : (c * (a + 1) + s * (a * (a + 1))) * p ^ 2 + (a * (c + 1) + c * (c + 1) / s) * q ^ 2 =
          c * (a + 1) * p ^ 2 + a * (c + 1) * q ^ 2 + (s * (a * (a + 1) * p ^ 2) +
            c * (c + 1) * q ^ 2 / s) := by
        field_simp
        ring
      rw [e3]
      linarith
    · rw [dif_pos h1, dif_neg h2, dif_pos h1, dif_neg h2]
      simp only [norm_zero, mul_zero, add_zero]
      have hn : ‖((Real.sqrt (occ u y : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt ((occ (subOne' u y h1) (zeroC n) : ℝ) + 1) : ℝ) : ℂ) *
            φ (addOne (subOne' u y h1) (zeroC n)))‖ ^ 2 =
          (occ u y : ℝ) * ((occ (subOne' u y h1) (zeroC n) : ℝ) + 1) *
            ‖φ (addOne (subOne' u y h1) (zeroC n))‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
        ring
      rw [hn]
      have : 0 ≤ s * ((occ (subOne' u y h1) (zeroC n) : ℝ) *
          ((occ (subOne' u y h1) (zeroC n) : ℝ) + 1)) * ‖φ (addOne (subOne' u y h1) (zeroC n))‖ ^ 2 := by
        positivity
      nlinarith
  · by_cases h2 : 1 ≤ occ u (zeroC n)
    · rw [dif_neg h1, dif_pos h2, dif_neg h1, dif_pos h2]
      simp only [norm_zero, zero_mul, mul_zero, zero_add, add_zero]
      have hn : ‖((Real.sqrt (occ u (zeroC n) : ℝ) : ℝ) : ℂ) *
          (((Real.sqrt ((occ (subOne' u (zeroC n) h2) y : ℝ) + 1) : ℝ) : ℂ) *
            φ (addOne (subOne' u (zeroC n) h2) y))‖ ^ 2 =
          (occ u (zeroC n) : ℝ) * ((occ (subOne' u (zeroC n) h2) y : ℝ) + 1) *
            ‖φ (addOne (subOne' u (zeroC n) h2) y)‖ ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (by positivity)]
        ring
      rw [hn]
      have : 0 ≤ ((occ (subOne' u (zeroC n) h2) y : ℝ) *
          ((occ (subOne' u (zeroC n) h2) y : ℝ) + 1)) / s * ‖φ (addOne (subOne' u (zeroC n) h2) y)‖ ^ 2 := by
        positivity
      nlinarith
    · rw [dif_neg h1, dif_neg h2, dif_neg h1, dif_neg h2]
      simp


set_option maxHeartbeats 1000000 in
lemma est2 (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (r : ℕ) (φ : Fock n (m + 1) → ℂ)
    (hφ : ∀ w, φ w ≠ 0 → m + 1 ≤ occ w (zeroC n) + r) :
    ∑ u, ‖(hop m (zeroC n) y *ᵥ φ) u + (hop m y (zeroC n) *ᵥ φ) u‖ ^ 2 ≤
      (4 * r + 2) * (m + 1) * ∑ w, ‖φ w‖ ^ 2 := by
  have hy' : zeroC n ≠ y := fun h => hy h.symm
  set s : ℝ := ((r : ℝ) + 1) / ((m : ℝ) + 1) with hs
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hs0 : 0 < s := by positivity
  refine le_trans (Finset.sum_le_sum (fun u _ => est2_pt m y hy φ s hs0 u)) ?_
  rw [Finset.sum_add_distrib]
  -- first sum
  have E1 := sum_hop y (fun (t : Fock n m) (u : Fock n (m + 1)) =>
    ((occ u y : ℝ) * ((occ t (zeroC n) : ℝ) + 1) +
      s * ((occ t (zeroC n) : ℝ) * ((occ t (zeroC n) : ℝ) + 1))) * ‖φ (addOne t (zeroC n))‖ ^ 2)
  have E2 := sum_hop (zeroC n) (fun (t : Fock n m) (u : Fock n (m + 1)) =>
    ((occ u (zeroC n) : ℝ) * ((occ t y : ℝ) + 1) +
      ((occ t y : ℝ) * ((occ t y : ℝ) + 1)) / s) * ‖φ (addOne t y)‖ ^ 2)
  rw [E1, E2]
  have B1 : ∀ t : Fock n m, ((occ (addOne t y) y : ℝ) * ((occ t (zeroC n) : ℝ) + 1) +
      s * ((occ t (zeroC n) : ℝ) * ((occ t (zeroC n) : ℝ) + 1))) * ‖φ (addOne t (zeroC n))‖ ^ 2 ≤
      (2 * (r + 1) * (m + 1)) * ‖φ (addOne t (zeroC n))‖ ^ 2 := by
    intro t
    by_cases h0 : φ (addOne t (zeroC n)) = 0
    · simp [h0]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hsup := hφ _ h0
      rw [occ_addOne, if_pos rfl] at hsup
      have hsum := occ_add_le t hy'
      have e : occ (addOne t y) y = occ t y + 1 := by rw [occ_addOne, if_pos rfl]
      rw [e]
      have h1 : (occ t y : ℝ) ≤ r := by exact_mod_cast (by omega : occ t y ≤ r)
      have h2 : (occ t (zeroC n) : ℝ) ≤ m := by exact_mod_cast (by omega : occ t (zeroC n) ≤ m)
      have h3 : s * (occ t (zeroC n) : ℝ) ≤ r + 1 := by
        rw [hs, div_mul_eq_mul_div, div_le_iff₀ hm1]
        have h7 : ((r : ℝ) + 1) * (occ t (zeroC n) : ℝ) ≤ ((r : ℝ) + 1) * m :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        have h8 : ((r : ℝ) + 1) * (m : ℝ) ≤ ((r : ℝ) + 1) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      have h4 : (0 : ℝ) ≤ (occ t (zeroC n) : ℝ) := Nat.cast_nonneg _
      push_cast
      have : ((occ t y : ℝ) + 1) * ((occ t (zeroC n) : ℝ) + 1) +
          s * ((occ t (zeroC n) : ℝ) * ((occ t (zeroC n) : ℝ) + 1)) =
          ((occ t (zeroC n) : ℝ) + 1) * ((occ t y : ℝ) + 1 + s * (occ t (zeroC n) : ℝ)) := by ring
      rw [this]
      have h5 : ((occ t (zeroC n) : ℝ) + 1) ≤ (m : ℝ) + 1 := by linarith
      have h6 : ((occ t y : ℝ) + 1 + s * (occ t (zeroC n) : ℝ)) ≤ 2 * ((r : ℝ) + 1) := by linarith
      calc ((occ t (zeroC n) : ℝ) + 1) * ((occ t y : ℝ) + 1 + s * (occ t (zeroC n) : ℝ))
          ≤ ((m : ℝ) + 1) * (2 * ((r : ℝ) + 1)) :=
            mul_le_mul h5 h6 (by positivity) (by positivity)
        _ = 2 * ((r : ℝ) + 1) * ((m : ℝ) + 1) := by ring
  have B2 : ∀ t : Fock n m, ((occ (addOne t (zeroC n)) (zeroC n) : ℝ) * ((occ t y : ℝ) + 1) +
      ((occ t y : ℝ) * ((occ t y : ℝ) + 1)) / s) * ‖φ (addOne t y)‖ ^ 2 ≤
      (2 * r * (m + 1)) * ‖φ (addOne t y)‖ ^ 2 := by
    intro t
    by_cases h0 : φ (addOne t y) = 0
    · simp [h0]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hsup := hφ _ h0
      rw [occ_addOne, if_neg hy'] at hsup
      have hsum := occ_add_le t hy'
      have e : occ (addOne t (zeroC n)) (zeroC n) = occ t (zeroC n) + 1 := by
        rw [occ_addOne, if_pos rfl]
      rw [e]
      have h1 : (occ t y : ℝ) + 1 ≤ r := by exact_mod_cast (by omega : occ t y + 1 ≤ r)
      have h2 : (occ t (zeroC n) : ℝ) ≤ m := by exact_mod_cast (by omega : occ t (zeroC n) ≤ m)
      have h3 : (occ t y : ℝ) / s ≤ (m : ℝ) + 1 := by
        rw [hs, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
        have h7 : (occ t y : ℝ) ≤ (r : ℝ) + 1 := by linarith
        have h8 : (occ t y : ℝ) * ((m : ℝ) + 1) ≤ ((r : ℝ) + 1) * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right h7 hm1.le
        linarith
      have h4 : (0 : ℝ) ≤ (occ t y : ℝ) := Nat.cast_nonneg _
      push_cast
      have : ((occ t (zeroC n) : ℝ) + 1) * ((occ t y : ℝ) + 1) +
          (occ t y : ℝ) * ((occ t y : ℝ) + 1) / s =
          ((occ t y : ℝ) + 1) * ((occ t (zeroC n) : ℝ) + 1 + (occ t y : ℝ) / s) := by ring
      rw [this]
      have h6 : ((occ t (zeroC n) : ℝ) + 1 + (occ t y : ℝ) / s) ≤ 2 * ((m : ℝ) + 1) := by linarith
      calc ((occ t y : ℝ) + 1) * ((occ t (zeroC n) : ℝ) + 1 + (occ t y : ℝ) / s)
          ≤ (r : ℝ) * (2 * ((m : ℝ) + 1)) :=
            mul_le_mul h1 h6 (by positivity) (by positivity)
        _ = 2 * (r : ℝ) * ((m : ℝ) + 1) := by ring
  have S1 := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => B1 t)
  have S2 := Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => B2 t)
  rw [← Finset.mul_sum] at S1 S2
  have T1 := sum_addOne_le (m := m) (zeroC n) (fun w => ‖φ w‖ ^ 2) (fun w => sq_nonneg _)
  have T2 := sum_addOne_le (m := m) y (fun w => ‖φ w‖ ^ 2) (fun w => sq_nonneg _)
  have c1 : (0 : ℝ) ≤ 2 * (r + 1) * (m + 1) := by positivity
  have c2 : (0 : ℝ) ≤ 2 * r * (m + 1) := by positivity
  have h1 := mul_le_mul_of_nonneg_left T1 c1
  have h2 := mul_le_mul_of_nonneg_left T2 c2
  have e : (4 * (r : ℝ) + 2) * ((m : ℝ) + 1) * ∑ w, ‖φ w‖ ^ 2 =
      2 * ((r : ℝ) + 1) * ((m : ℝ) + 1) * ∑ w, ‖φ w‖ ^ 2 +
        2 * (r : ℝ) * ((m : ℝ) + 1) * ∑ w, ‖φ w‖ ^ 2 := by ring
  rw [e]
  exact add_le_add (le_trans S1 h1) (le_trans S2 h2)


lemma NS_add_le {k : ℕ} (y : Cube n) (hy : y ≠ zeroC n) (w : Fock n k) :
    NS y w + occ w (zeroC n) + occ w y = k := by
  have hy' : zeroC n ≠ y := fun h => hy h.symm
  have h := occ_sum w
  have hsplit : ∀ x : Cube n, occ w x = (if P y x then occ w x else 0) +
      (if x = zeroC n then occ w x else 0) + (if x = y then occ w x else 0) := by
    intro x
    unfold P
    by_cases h0 : x = zeroC n
    · subst h0
      simp [hy']
    · by_cases h1 : x = y
      · subst h1
        simp [h0]
      · simp [h0, h1]
  have e : ∑ x, occ w x = NS y w + occ w (zeroC n) + occ w y := by
    rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp [NS]
  omega

lemma con_mulVec_apply {m : ℕ} (r : ℕ) (v : Fock n (m + 1) → ℂ) (w : Fock n (m + 1)) :
    (QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (r : ℝ) *ᵥ v) w =
      (if ((m + 1 : ℕ) : ℝ) - r ≤ (occ w (zeroC n) : ℝ) then 1 else 0) * v w := by
  unfold QMAQCMASpecForr.Con
  rw [Matrix.mulVec_diagonal]

open scoped Matrix.Norms.L2Operator in
/-- Part (108a). -/
theorem part_a (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (r : ℕ) :
    ‖Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ)‖ ≤ Real.sqrt r + Real.sqrt (2 + 4 * r) := by
  have hy' : zeroC n ≠ y := fun h => hy h.symm
  set B := Real.sqrt r + Real.sqrt (2 + 4 * r) with hB
  have hB0 : 0 ≤ B := by positivity
  apply opNorm_le_of_vec _ B hB0
  intro v
  set φ := QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (r : ℝ) *ᵥ v with hφdef
  have hφ : ∀ w, φ w ≠ 0 → m + 1 ≤ occ w (zeroC n) + r := by
    intro w hw
    rw [hφdef, con_mulVec_apply] at hw
    split_ifs at hw with hc
    · have : ((m + 1 : ℕ) : ℝ) ≤ (occ w (zeroC n) : ℝ) + r := by linarith
      exact_mod_cast this
    · simp at hw
  have hφv : enorm2 φ ≤ enorm2 v := by
    have := enorm2_le_of_sq φ v 1 zero_le_one (by
      rw [one_pow, one_mul]
      apply Finset.sum_le_sum
      intro w _
      rw [hφdef, con_mulVec_apply]
      split_ifs <;> simp)
    linarith
  rw [← Matrix.mulVec_mulVec, ← hφdef, Gt_mulVec]
  -- decompose the sum over `x`
  set M0 : Fock n (m + 1) → ℂ := fun u => (hop m (zeroC n) y *ᵥ φ) u + (hop m y (zeroC n) *ᵥ φ) u
    with hM0
  set Mp : Fock n (m + 1) → ℂ :=
    fun u => ∑ x, (if P y x then (hop m x (xorC x y) *ᵥ φ) u else 0) with hMp
  have hdec : (∑ x, hop m x (xorC x y) *ᵥ φ) = M0 + Mp := by
    funext u
    rw [Finset.sum_apply, Pi.add_apply, hM0, hMp]
    simp only
    have hsplit : ∀ x : Cube n, (hop m x (xorC x y) *ᵥ φ) u =
        (if x = zeroC n then (hop m (zeroC n) y *ᵥ φ) u else 0) +
        (if x = y then (hop m y (zeroC n) *ᵥ φ) u else 0) +
        (if P y x then (hop m x (xorC x y) *ᵥ φ) u else 0) := by
      intro x
      unfold P
      by_cases h0 : x = zeroC n
      · subst h0
        have : xorC (zeroC n) y = y := by funext i; simp [xorC, zeroC]
        simp [hy', this]
      · by_cases h1 : x = y
        · subst h1
          have : xorC x x = zeroC n := (xorC_eq_zero_iff x x).mpr rfl
          simp [h0, this]
        · simp [h0, h1]
    rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp
  rw [hdec]
  have hM0b : enorm2 M0 ≤ Real.sqrt ((4 * r + 2) * (m + 1)) * enorm2 φ := by
    apply enorm2_le_of_sq _ _ _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    exact est2 m y hy r φ hφ
  have hMpb : enorm2 Mp ≤ Real.sqrt (r * (m + 1)) * enorm2 φ := by
    apply enorm2_le_of_sq _ _ _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by positivity)]
    refine le_trans (est1 m y φ) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    by_cases h0 : φ w = 0
    · simp [h0]
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hsup := hφ w h0
      have hsum := NS_add_le y hy w
      have h1 : (NS y w : ℝ) ≤ r := by exact_mod_cast (by omega : NS y w ≤ r)
      have h2 : (NS y w : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (by omega : NS y w ≤ m + 1)
      have h3 : (0 : ℝ) ≤ (NS y w : ℝ) := Nat.cast_nonneg _
      calc (NS y w : ℝ) ^ 2 = (NS y w : ℝ) * (NS y w : ℝ) := by ring
        _ ≤ (r : ℝ) * ((m : ℝ) + 1) := mul_le_mul h1 h2 h3 (Nat.cast_nonneg _)
  have hc : ‖((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℂ)‖ = (Real.sqrt ((m : ℝ) + 1))⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    push_cast
    rfl
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hsq : 0 < Real.sqrt ((m : ℝ) + 1) := Real.sqrt_pos.mpr hm1
  have hmain : enorm2 (((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℂ) • (M0 + Mp)) ≤ B * enorm2 v := by
    rw [enorm2_smul, hc]
    have h1 := enorm2_add_le M0 Mp
    have hφ0 := enorm2_nonneg φ
    have e1 : Real.sqrt ((4 * r + 2) * (m + 1)) = Real.sqrt (2 + 4 * r) * Real.sqrt ((m : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      ring
    have e2 : Real.sqrt (r * (m + 1)) = Real.sqrt r * Real.sqrt ((m : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
    calc (Real.sqrt ((m : ℝ) + 1))⁻¹ * enorm2 (M0 + Mp)
        ≤ (Real.sqrt ((m : ℝ) + 1))⁻¹ * (Real.sqrt ((4 * r + 2) * (m + 1)) * enorm2 φ +
            Real.sqrt (r * (m + 1)) * enorm2 φ) := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hsq.le)
          linarith
      _ = B * enorm2 φ := by
          rw [e1, e2, hB]
          field_simp
          ring
      _ ≤ B * enorm2 v := mul_le_mul_of_nonneg_left hφv hB0
  have := pow_le_pow_left₀ (enorm2_nonneg _) hmain 2
  rw [enorm2_sq, mul_pow, enorm2_sq] at this
  exact this


open scoped Matrix.Norms.L2Operator in
lemma norm_con_le {ℓ : ℕ} (x : ℝ) : ‖QMAQCMASpecForr.Con (n := n) (ℓ := ℓ) x‖ ≤ 1 := by
  unfold QMAQCMASpecForr.Con
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro u
  split_ifs <;> simp

lemma scalar_b (r : ℝ) (hr : 0 ≤ r) :
    (Real.sqrt (r + 1) + Real.sqrt (2 + 4 * (r + 1))) * (Real.sqrt r + Real.sqrt (2 + 4 * r)) + 1 ≤
      9 * r + 9 := by
  have e1 : Real.sqrt (r + 1) * Real.sqrt r ≤ r + 1 / 2 := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have e2 : Real.sqrt (r + 1) * Real.sqrt (2 + 4 * r) ≤ 2 * r + 3 / 2 := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have e3 : Real.sqrt (2 + 4 * (r + 1)) * Real.sqrt r ≤ 2 * r + 3 / 2 := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  have e4 : Real.sqrt (2 + 4 * (r + 1)) * Real.sqrt (2 + 4 * r) ≤ 4 * r + 4 := by
    rw [← Real.sqrt_mul (by linarith), Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
open scoped Matrix.Norms.L2Operator in
/-- Part (108b). -/
theorem part_b (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (r : ℕ) :
    ‖Ht (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ)‖ ≤ 9 * r + 9 := by
  have hH : Ht (ℓ := m + 1) y = Gt (ℓ := m + 1) y * Gt (ℓ := m + 1) y - 1 := by
    have := Gt2_eq m y
    unfold Gt2 at this
    rw [this]
    abel
  have hcon : Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ) =
      QMAQCMASpecForr.Con ((r : ℝ) + 1) * Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ) := by
    have h := con_of_lowBy (n := n) (ℓ := m + 1) (Gt (ℓ := m + 1) y) (r : ℝ) 1 (lowBy_Gt (m + 1) y)
    push_cast at h
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h
    exact h
  have hdec : Ht (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ) =
      (Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con ((r : ℝ) + 1)) *
        (Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ)) - QMAQCMASpecForr.Con (r : ℝ) := by
    have hprod : Gt (ℓ := m + 1) y * Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ) =
        (Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con ((r : ℝ) + 1)) *
          (Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ)) := by
      rw [Matrix.mul_assoc (Gt (ℓ := m + 1) y) (QMAQCMASpecForr.Con ((r : ℝ) + 1)),
        ← Matrix.mul_assoc (QMAQCMASpecForr.Con ((r : ℝ) + 1)) (Gt (ℓ := m + 1) y), ← hcon,
        Matrix.mul_assoc]
    rw [hH, Matrix.sub_mul, Matrix.one_mul, hprod]
  rw [hdec]
  have ha := part_a m y hy r
  have ha1 := part_a m y hy (r + 1)
  have hcast : (((r + 1 : ℕ) : ℝ)) = (r : ℝ) + 1 := by push_cast; ring
  rw [hcast] at ha1
  have hc := norm_con_le (n := n) (ℓ := m + 1) (r : ℝ)
  have hs := scalar_b (r : ℝ) (Nat.cast_nonneg r)
  set X := Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con ((r : ℝ) + 1) with hX
  set Y := Gt (ℓ := m + 1) y * QMAQCMASpecForr.Con (r : ℝ) with hY
  set Z := QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (r : ℝ) with hZ
  have h1 : ‖X * Y - Z‖ ≤ ‖X * Y‖ + ‖Z‖ := norm_sub_le _ _
  have h2 : ‖X * Y‖ ≤ ‖X‖ * ‖Y‖ := Matrix.l2_opNorm_mul X Y
  have h3 : ‖X‖ * ‖Y‖ ≤ (Real.sqrt ((r : ℝ) + 1) + Real.sqrt (2 + 4 * ((r : ℝ) + 1))) *
      (Real.sqrt r + Real.sqrt (2 + 4 * r)) := mul_le_mul ha1 ha (norm_nonneg _) (by positivity)
  linarith



/-! ### Parities of occupations -/

/-- The set of odd non-condensate modes. -/
def oddSet {k : ℕ} (u : Fock n k) : Finset (Cube n) :=
  Finset.univ.filter fun q => q ≠ zeroC n ∧ Odd (occ u q)

lemma numOdd_eq_card {k : ℕ} (u : Fock n k) : numOdd u = (oddSet u).card := rfl

/-- `M` changes the odd set by the symmetric difference with `S`. -/
def SD {k : ℕ} (M : Matrix (Fock n k) (Fock n k) ℂ) (S : Finset (Cube n)) : Prop :=
  ∀ u w, M u w ≠ 0 → oddSet u = symmDiff (oddSet w) S

def hopSet (x z : Cube n) : Finset (Cube n) := ({x, z} : Finset (Cube n)).filter (· ≠ zeroC n)

lemma mem_oddSet_iff {k : ℕ} (u : Fock n k) (q : Cube n) :
    q ∈ oddSet u ↔ q ≠ zeroC n ∧ Odd (occ u q) := by
  simp [oddSet]

lemma mem_hopSet_iff (x z q : Cube n) : q ∈ hopSet x z ↔ (q = x ∨ q = z) ∧ q ≠ zeroC n := by
  simp [hopSet]

lemma hop_SD (m : ℕ) (x z : Cube n) (hxz : x ≠ z) : SD (hop m x z) (hopSet x z) := by
  intro u w h
  unfold hop at h
  rw [Matrix.mul_apply] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul ht
  have h2 := right_ne_zero_of_mul ht
  rw [adagM_apply] at h1
  rw [aM_apply] at h2
  have r1 : Rel z u t := by
    by_contra hc
    rw [if_neg hc] at h1
    exact h1 rfl
  have r2 : Rel x w t := by
    by_contra hc
    rw [if_neg hc] at h2
    exact h2 rfl
  ext q
  have hu := r1 q
  have hw := r2 q
  rw [Finset.mem_symmDiff, mem_oddSet_iff, mem_oddSet_iff, mem_hopSet_iff]
  by_cases hqz : q = z
  · have hqx : q ≠ x := fun h => hxz (h.symm.trans hqz)
    rw [if_pos hqz] at hu
    rw [if_neg hqx] at hw
    rw [hu, hw, add_zero, Nat.odd_add_one]
    have hor : q = x ∨ q = z := Or.inr hqz
    by_cases hq0 : q = zeroC n <;> by_cases ho : Odd (occ t q) <;> simp [hq0, ho, hor]
  · rw [if_neg hqz] at hu
    by_cases hqx : q = x
    · rw [if_pos hqx] at hw
      rw [hu, hw, add_zero, Nat.odd_add_one]
      have hor : q = x ∨ q = z := Or.inl hqx
      by_cases hq0 : q = zeroC n <;> by_cases ho : Odd (occ t q) <;> simp [hq0, ho, hor]
    · rw [if_neg hqx] at hw
      rw [hu, hw]
      have hor : ¬(q = x ∨ q = z) := by tauto
      simp only [hor, false_and, not_false_eq_true, and_true, and_false, or_false]

lemma SD_mul {k : ℕ} (A B : Matrix (Fock n k) (Fock n k) ℂ) (S T : Finset (Cube n))
    (hA : SD A S) (hB : SD B T) : SD (A * B) (symmDiff T S) := by
  intro u w h
  rw [Matrix.mul_apply] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [hA u t (left_ne_zero_of_mul ht), hB t w (right_ne_zero_of_mul ht), symmDiff_assoc]

lemma SD_add {k : ℕ} (A B : Matrix (Fock n k) (Fock n k) ℂ) (S : Finset (Cube n))
    (hA : SD A S) (hB : SD B S) : SD (A + B) S := by
  intro u w h
  rw [Matrix.add_apply] at h
  by_cases ha : A u w = 0
  · rw [ha, zero_add] at h
    exact hB u w h
  · exact hA u w ha

lemma card_symmDiff_add {α : Type} [DecidableEq α] (A S : Finset α) :
    (symmDiff A S).card + 2 * (A ∩ S).card = A.card + S.card := by
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  have h1 := Finset.card_sdiff_add_card_inter A S
  have h2 := Finset.card_sdiff_add_card_inter S A
  rw [Finset.inter_comm] at h2
  omega


/-- The condensate-pair hopping `ã†_y ã_0 + ã†_0 ã_y`. -/
noncomputable def D0 (m : ℕ) (y : Cube n) : Matrix (Fock n (m + 1)) (Fock n (m + 1)) ℂ :=
  hop m (zeroC n) y + hop m y (zeroC n)

/-- The off-condensate hopping. -/
noncomputable def Dp (m : ℕ) (y : Cube n) : Matrix (Fock n (m + 1)) (Fock n (m + 1)) ℂ :=
  ∑ x, if P y x then hop m x (xorC x y) else 0

lemma D_split (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) :
    ∑ x, hop m x (xorC x y) = D0 m y + Dp m y := by
  have hy' : zeroC n ≠ y := fun h => hy h.symm
  have hsplit : ∀ x : Cube n, hop m x (xorC x y) =
      (if x = zeroC n then hop m (zeroC n) y else 0) +
      (if x = y then hop m y (zeroC n) else 0) +
      (if P y x then hop m x (xorC x y) else 0) := by
    intro x
    unfold P
    by_cases h0 : x = zeroC n
    · subst h0
      have : xorC (zeroC n) y = y := by funext i; simp [xorC, zeroC]
      simp [hy', this]
    · by_cases h1 : x = y
      · subst h1
        have : xorC x x = zeroC n := (xorC_eq_zero_iff x x).mpr rfl
        simp [h0, this]
      · simp [h0, h1]
  rw [Finset.sum_congr rfl (fun x _ => hsplit x), Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [D0, Dp]

lemma hopSet_zero_y (y : Cube n) (hy : y ≠ zeroC n) : hopSet (zeroC n) y = {y} := by
  ext q
  rw [mem_hopSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h, h0⟩
    · exact absurd h h0
    · exact h
  · intro h
    subst h
    exact ⟨Or.inr rfl, hy⟩

lemma hopSet_y_zero (y : Cube n) (hy : y ≠ zeroC n) : hopSet y (zeroC n) = {y} := by
  ext q
  rw [mem_hopSet_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨h | h, h0⟩
    · exact h
    · exact absurd h h0
  · intro h
    subst h
    exact ⟨Or.inl rfl, hy⟩

lemma SD_D0 (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) : SD (D0 m y) {y} := by
  unfold D0
  apply SD_add
  · rw [← hopSet_zero_y y hy]
    exact hop_SD m _ _ (fun h => hy h.symm)
  · rw [← hopSet_y_zero y hy]
    exact hop_SD m _ _ hy

lemma hopSet_P (y x : Cube n) (hx : P y x) : hopSet x (xorC x y) = {x, xorC x y} := by
  ext q
  rw [mem_hopSet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    refine ⟨h, ?_⟩
    rcases h with h | h
    · rw [h]; exact hx.1
    · rw [h]
      intro hc
      exact hx.2 ((xorC_eq_zero_iff x y).mp hc)

lemma card_odd_S (y x : Cube n) (hy : y ≠ zeroC n) (hx : P y x) :
    (symmDiff ({x, xorC x y} : Finset (Cube n)) {y}).card = 3 := by
  have hxy : x ≠ xorC x y := by
    intro h
    apply hy
    funext i
    have hi := congrFun h i
    clear h
    simp only [xorC, zeroC] at hi ⊢
    revert hi
    generalize x i = a
    generalize y i = b
    cases a <;> cases b <;> decide
  have hy1 : y ≠ x := fun h => hx.2 h.symm
  have hy2 : y ≠ xorC x y := by
    intro h
    exact hx.1 ((xorC_eq_self_iff x y).mp h.symm)
  have hcard2 : ({x, xorC x y} : Finset (Cube n)).card = 2 := Finset.card_pair hxy
  have hinter : ({x, xorC x y} : Finset (Cube n)) ∩ {y} = ∅ := by
    ext q
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
      iff_false, not_and]
    rintro (h | h) hq
    · exact hy1 (hq.symm.trans h)
    · exact hy2 (hq.symm.trans h)
  have := card_symmDiff_add ({x, xorC x y} : Finset (Cube n)) {y}
  rw [hinter, hcard2, Finset.card_singleton, Finset.card_empty] at this
  omega

lemma numOdd_ne_of_SD_odd {k : ℕ} (M : Matrix (Fock n k) (Fock n k) ℂ) (S : Finset (Cube n))
    (hS : S.card % 2 = 1) (hM : SD M S) (u w : Fock n k) (h : M u w ≠ 0) :
    numOdd u ≠ numOdd w := by
  rw [numOdd_eq_card, numOdd_eq_card, hM u w h]
  have := card_symmDiff_add (oddSet w) S
  omega

lemma numOdd_eq_of_SD_empty {k : ℕ} (M : Matrix (Fock n k) (Fock n k) ℂ)
    (hM : SD M ∅) (u w : Fock n k) (h : M u w ≠ 0) : numOdd u = numOdd w := by
  rw [numOdd_eq_card, numOdd_eq_card, hM u w h]
  congr 1
  exact symmDiff_bot (oddSet w)


lemma D0D0_numOdd (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (u w : Fock n (m + 1))
    (h : (D0 m y * D0 m y) u w ≠ 0) : numOdd u = numOdd w := by
  have hSD := SD_mul _ _ _ _ (SD_D0 m y hy) (SD_D0 m y hy)
  rw [symmDiff_self] at hSD
  exact numOdd_eq_of_SD_empty _ hSD u w h

lemma mixed_numOdd (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (u w : Fock n (m + 1))
    (h : (D0 m y * Dp m y + Dp m y * D0 m y) u w ≠ 0) : numOdd u ≠ numOdd w := by
  rw [Matrix.add_apply] at h
  have hP : ∀ x, P y x → SD (hop m x (xorC x y)) {x, xorC x y} := by
    intro x hx
    rw [← hopSet_P y x hx]
    apply hop_SD
    intro hc
    have : xorC x y = x := hc.symm
    apply hy
    funext i
    have hi := congrFun this i
    clear this hc
    simp only [xorC, zeroC] at hi ⊢
    revert hi
    generalize x i = a
    generalize y i = b
    cases a <;> cases b <;> decide
  by_cases h1 : (D0 m y * Dp m y) u w = 0
  · rw [h1, zero_add] at h
    unfold Dp at h
    rw [Matrix.sum_mul, Matrix.sum_apply] at h
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    by_cases hPx : P y x
    · rw [if_pos hPx] at hx
      have hSD := SD_mul _ _ _ _ (hP x hPx) (SD_D0 m y hy)
      apply numOdd_ne_of_SD_odd _ _ _ hSD u w hx
      rw [symmDiff_comm, card_odd_S y x hy hPx]
    · rw [if_neg hPx, Matrix.zero_mul, Matrix.zero_apply] at hx
      exact absurd rfl hx
  · unfold Dp at h1
    rw [Matrix.mul_sum, Matrix.sum_apply] at h1
    obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    by_cases hPx : P y x
    · rw [if_pos hPx] at hx
      have hSD := SD_mul _ _ _ _ (SD_D0 m y hy) (hP x hPx)
      apply numOdd_ne_of_SD_odd _ _ _ hSD u w hx
      rw [card_odd_S y x hy hPx]
    · rw [if_neg hPx, Matrix.mul_zero, Matrix.zero_apply] at hx
      exact absurd rfl hx

lemma numOdd_le_noncond {k : ℕ} (w : Fock n k) : numOdd w + occ w (zeroC n) ≤ k := by
  rw [numOdd_eq_card]
  have h1 : (oddSet w).card ≤ ∑ q ∈ oddSet w, occ w q := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro q hq
    rw [mem_oddSet_iff] at hq
    obtain ⟨k', hk⟩ := hq.2
    omega
  have h2 : ∑ q ∈ oddSet w, occ w q + occ w (zeroC n) ≤ ∑ q, occ w q := by
    have hdisj : zeroC n ∉ oddSet w := by
      rw [mem_oddSet_iff]
      tauto
    rw [add_comm, ← Finset.sum_insert hdisj]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h3 := occ_sum w
  omega


lemma one_sub_QEeq {k : ℕ} (o : ℕ) :
    (1 : Matrix (Fock n k) (Fock n k) ℂ) - QEeq o =
      Matrix.diagonal fun u => if numOdd u = o then 0 else 1 := by
  unfold QEeq
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
  congr 1
  funext u
  split_ifs <;> simp

lemma QECeq_diag {k : ℕ} (R : ℝ) (o : ℕ) :
    QECeq (n := n) (ℓ := k) R o = Matrix.diagonal fun w =>
      (if (k : ℝ) - R ≤ (occ w (zeroC n) : ℝ) then 1 else 0) * (if numOdd w = o then 1 else 0) := by
  unfold QECeq QMAQCMASpecForr.Con QEeq
  rw [Matrix.diagonal_mul_diagonal]

lemma K_D0D0 (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (R : ℝ) (o : ℕ) :
    (1 - QEeq o) * (D0 m y * D0 m y) * QECeq R o = 0 := by
  rw [one_sub_QEeq, QECeq_diag]
  ext u w
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.zero_apply]
  by_cases hM : (D0 m y * D0 m y) u w = 0
  · rw [hM]; ring
  · have := D0D0_numOdd m y hy u w hM
    by_cases hw : numOdd w = o
    · rw [if_pos (this.trans hw)]; ring
    · rw [if_neg hw]; ring

lemma K_Y (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (R : ℝ) (o : ℕ) :
    (1 - QEeq o) * (D0 m y * Dp m y + Dp m y * D0 m y) * QECeq R o =
      (D0 m y * Dp m y + Dp m y * D0 m y) * QECeq R o := by
  rw [one_sub_QEeq, QECeq_diag]
  ext u w
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hM : (D0 m y * Dp m y + Dp m y * D0 m y) u w = 0
  · rw [hM]; ring
  · have := mixed_numOdd m y hy u w hM
    by_cases hw : numOdd w = o
    · rw [if_neg (fun h => this (h.trans hw.symm))]; ring
    · rw [if_neg hw]; ring

lemma sum_QECeq (m : ℕ) (R : ℕ) :
    ∑ o ∈ Finset.range (R + 1), QECeq (n := n) (ℓ := m + 1) (R : ℝ) o =
      QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ) := by
  simp_rw [QECeq_diag]
  unfold QMAQCMASpecForr.Con
  ext u w
  rw [Matrix.sum_apply]
  simp only [Matrix.diagonal_apply]
  by_cases huw : u = w
  · subst huw
    simp only [if_true]
    rw [← Finset.mul_sum]
    by_cases hc : ((m + 1 : ℕ) : ℝ) - R ≤ (occ u (zeroC n) : ℝ)
    · rw [if_pos hc, one_mul]
      have hle := numOdd_le_noncond u
      have hcN : m + 1 ≤ occ u (zeroC n) + R := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (occ u (zeroC n) : ℝ) + R := by linarith
        exact_mod_cast this
      rw [Finset.sum_ite_eq]
      rw [if_pos (Finset.mem_range.mpr (by omega))]
    · rw [if_neg hc, zero_mul]
  · simp [huw]


/-- The projector onto states with at most `R` bosons outside the modes `0, y`. -/
noncomputable def PiNS (m : ℕ) (y : Cube n) (R : ℕ) : Matrix (Fock n (m + 1)) (Fock n (m + 1)) ℂ :=
  Matrix.diagonal fun u => if NS y u ≤ R then 1 else 0

lemma Dp_mulVec (m : ℕ) (y : Cube n) (φ : Fock n (m + 1) → ℂ) (u : Fock n (m + 1)) :
    (Dp m y *ᵥ φ) u = ∑ x, (if P y x then (hop m x (xorC x y) *ᵥ φ) u else 0) := by
  unfold Dp
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · rfl
  · simp

open scoped Matrix.Norms.L2Operator in
lemma norm_Dp_Pi (m : ℕ) (y : Cube n) (R : ℕ) : ‖Dp m y * PiNS m y R‖ ≤ R := by
  apply opNorm_le_of_vec _ (R : ℝ) (Nat.cast_nonneg R)
  intro v
  rw [← Matrix.mulVec_mulVec]
  set φ := PiNS m y R *ᵥ v with hφ
  have hφw : ∀ w, φ w = (if NS y w ≤ R then 1 else 0) * v w := by
    intro w
    rw [hφ, PiNS, Matrix.mulVec_diagonal]
  simp_rw [Dp_mulVec]
  refine le_trans (est1 m y φ) ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [hφw]
  by_cases hw : NS y w ≤ R
  · rw [if_pos hw, one_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have : (NS y w : ℝ) ≤ R := by exact_mod_cast hw
    have h0 : (0 : ℝ) ≤ NS y w := Nat.cast_nonneg _
    nlinarith
  · rw [if_neg hw, zero_mul, norm_zero]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    positivity

lemma Con_eq_Pi_Con (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (R : ℕ) :
    QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ) =
      PiNS m y R * QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ) := by
  unfold PiNS QMAQCMASpecForr.Con
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext w
  by_cases hc : ((m + 1 : ℕ) : ℝ) - R ≤ (occ w (zeroC n) : ℝ)
  · rw [if_pos hc]
    have hN := NS_add_le y hy w
    have hcN : m + 1 ≤ occ w (zeroC n) + R := by
      have : ((m + 1 : ℕ) : ℝ) ≤ (occ w (zeroC n) : ℝ) + R := by linarith
      exact_mod_cast this
    rw [if_pos (by omega)]
    ring
  · rw [if_neg hc]
    ring

/-- Entries of a hop determine the intermediate state. -/
lemma hop_ne_zero {m : ℕ} (x z : Cube n) (u w : Fock n (m + 1)) (h : hop m x z u w ≠ 0) :
    ∃ t : Fock n m, Rel z u t ∧ Rel x w t := by
  unfold hop at h
  rw [Matrix.mul_apply] at h
  obtain ⟨t, _, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul ht
  have h2 := right_ne_zero_of_mul ht
  rw [adagM_apply] at h1
  rw [aM_apply] at h2
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    rw [if_neg hc] at h1
    exact h1 rfl
  · by_contra hc
    rw [if_neg hc] at h2
    exact h2 rfl

lemma Dp_occ0 (m : ℕ) (y : Cube n) (u w : Fock n (m + 1)) (h : Dp m y u w ≠ 0) :
    occ u (zeroC n) = occ w (zeroC n) := by
  unfold Dp at h
  rw [Matrix.sum_apply] at h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hPx : P y x
  · rw [if_pos hPx] at hx
    obtain ⟨t, r1, r2⟩ := hop_ne_zero x (xorC x y) u w hx
    have h1 := r1 (zeroC n)
    have h2 := r2 (zeroC n)
    have hz : zeroC n ≠ xorC x y := by
      intro hc
      exact hPx.2 ((xorC_eq_zero_iff x y).mp hc.symm)
    have hx0 : zeroC n ≠ x := fun hc => hPx.1 hc.symm
    rw [if_neg hz] at h1
    rw [if_neg hx0] at h2
    omega
  · rw [if_neg hPx, Matrix.zero_apply] at hx
    exact absurd rfl hx

lemma Dp_Con (m : ℕ) (y : Cube n) (R : ℕ) :
    Dp m y * QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ) =
      QMAQCMASpecForr.Con (R : ℝ) * Dp m y * QMAQCMASpecForr.Con (R : ℝ) := by
  unfold QMAQCMASpecForr.Con
  ext u w
  rw [Matrix.mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hM : Dp m y u w = 0
  · rw [hM]; ring
  · rw [Dp_occ0 m y u w hM]
    split_ifs <;> ring

lemma D0_NS (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (u w : Fock n (m + 1)) (h : D0 m y u w ≠ 0) :
    NS y u = NS y w := by
  unfold D0 at h
  rw [Matrix.add_apply] at h
  have key : ∀ x z : Cube n, (x = zeroC n ∨ x = y) → (z = zeroC n ∨ z = y) →
      hop m x z u w ≠ 0 → NS y u = NS y w := by
    intro x z hx hz hh
    obtain ⟨t, r1, r2⟩ := hop_ne_zero x z u w hh
    unfold NS
    apply Finset.sum_congr rfl
    intro q _
    by_cases hq : P y q
    · rw [if_pos hq, if_pos hq]
      have h1 := r1 q
      have h2 := r2 q
      have hqz : q ≠ z := by
        rcases hz with hz | hz
        · rw [hz]; exact hq.1
        · rw [hz]; exact hq.2
      have hqx : q ≠ x := by
        rcases hx with hx | hx
        · rw [hx]; exact hq.1
        · rw [hx]; exact hq.2
      rw [if_neg hqz] at h1
      rw [if_neg hqx] at h2
      omega
    · rw [if_neg hq, if_neg hq]
  by_cases h1 : hop m (zeroC n) y u w = 0
  · rw [h1, zero_add] at h
    exact key y (zeroC n) (Or.inr rfl) (Or.inl rfl) h
  · exact key (zeroC n) y (Or.inl rfl) (Or.inr rfl) h1

lemma D0_Con (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (R : ℕ) :
    D0 m y * QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ) =
      PiNS m y R * D0 m y * QMAQCMASpecForr.Con (R : ℝ) := by
  ext u w
  rw [PiNS, Matrix.mul_assoc, Matrix.diagonal_mul]
  unfold QMAQCMASpecForr.Con
  rw [Matrix.mul_diagonal]
  by_cases hM : D0 m y u w = 0
  · rw [hM]; ring
  · by_cases hc : ((m + 1 : ℕ) : ℝ) - R ≤ (occ w (zeroC n) : ℝ)
    · rw [if_pos hc, D0_NS m y hy u w hM]
      have hN := NS_add_le y hy w
      have hcN : m + 1 ≤ occ w (zeroC n) + R := by
        have : ((m + 1 : ℕ) : ℝ) ≤ (occ w (zeroC n) : ℝ) + R := by linarith
        exact_mod_cast this
      rw [if_pos (by omega)]
      ring
    · rw [if_neg hc]
      ring

open scoped Matrix.Norms.L2Operator in
lemma norm_D0_Con (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) (R : ℕ) :
    ‖D0 m y * QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ)‖ ≤
      Real.sqrt ((4 * R + 2) * (m + 1)) := by
  apply opNorm_le_of_vec _ _ (Real.sqrt_nonneg _)
  intro v
  rw [Real.sq_sqrt (by positivity), ← Matrix.mulVec_mulVec]
  set φ := QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ) *ᵥ v with hφdef
  have hφ : ∀ w, φ w ≠ 0 → m + 1 ≤ occ w (zeroC n) + R := by
    intro w hw
    rw [hφdef, con_mulVec_apply] at hw
    split_ifs at hw with hc
    · have : ((m + 1 : ℕ) : ℝ) ≤ (occ w (zeroC n) : ℝ) + R := by linarith
      exact_mod_cast this
    · simp at hw
  have hφv : ∑ w, ‖φ w‖ ^ 2 ≤ ∑ w, ‖v w‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro w _
    rw [hφdef, con_mulVec_apply]
    split_ifs <;> simp
  have e : ∀ u, (D0 m y *ᵥ φ) u = (hop m (zeroC n) y *ᵥ φ) u + (hop m y (zeroC n) *ᵥ φ) u := by
    intro u
    unfold D0
    rw [Matrix.add_mulVec, Pi.add_apply]
  simp_rw [e]
  refine le_trans (est2 m y hy R φ hφ) ?_
  exact mul_le_mul_of_nonneg_left hφv (by positivity)


open scoped Matrix.Norms.L2Operator in
lemma norm_diag01 {k : ℕ} (p : Fock n k → Prop) [DecidablePred p] :
    ‖(Matrix.diagonal fun u => if p u then (1 : ℂ) else 0)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro u
  split_ifs <;> simp

open scoped Matrix.Norms.L2Operator in
lemma norm_diag10 {k : ℕ} (p : Fock n k → Prop) [DecidablePred p] :
    ‖(Matrix.diagonal fun u => if p u then (0 : ℂ) else 1)‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro u
  split_ifs <;> simp

lemma one_sub_QEeq_mul_QECeq {k : ℕ} (R : ℝ) (o : ℕ) :
    ((1 : Matrix (Fock n k) (Fock n k) ℂ) - QEeq o) * QECeq R o = 0 := by
  rw [one_sub_QEeq, QECeq_diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext u
  split_ifs <;> simp

lemma Ht_eq (m : ℕ) (y : Cube n) (hy : y ≠ zeroC n) :
    Ht (ℓ := m + 1) y = (((m + 1 : ℕ) : ℂ))⁻¹ • ((D0 m y + Dp m y) * (D0 m y + Dp m y)) - 1 := by
  have h := Gt2_eq m y
  have hG : Gt (ℓ := m + 1) y = ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℂ) • (D0 m y + Dp m y) := by
    rw [← D_split m y hy]
    rfl
  unfold Gt2 at h
  rw [hG, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  have hc : ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℂ) * ((Real.sqrt ((m + 1 : ℕ) : ℝ))⁻¹ : ℂ) =
      (((m + 1 : ℕ) : ℂ))⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl
  rw [hc] at h
  rw [h]
  abel


lemma final_arith (R : ℕ) (hR : R ≠ 1) (L : ℝ) (hL : 1 ≤ L) :
    (1 / L) * (2 * R * Real.sqrt ((4 * R + 2) * L) + (R + 1) * R ^ 2) ≤ (R : ℝ) ^ 5 / Real.sqrt L := by
  have hL0 : 0 < L := by linarith
  have hs1 : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL
  have hs0 : 0 < Real.sqrt L := by linarith
  have hLs : L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL0.le).symm
  rcases Nat.eq_zero_or_pos R with h0 | hpos
  · subst h0
    simp
  · have h2 : (2 : ℝ) ≤ R := by
      have : 2 ≤ R := by omega
      exact_mod_cast this
    have hsq : Real.sqrt ((4 * R + 2) * L) ≤ 2 * R * Real.sqrt L := by
      rw [Real.sqrt_mul (by positivity)]
      apply mul_le_mul_of_nonneg_right _ hs0.le
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    set s := Real.sqrt L with hs
    have hR0 : (0 : ℝ) ≤ R := by linarith
    have key : 2 * R * Real.sqrt ((4 * R + 2) * L) + (R + 1) * R ^ 2 ≤ (4 * R ^ 2 + 3 / 2 * R ^ 3) * s := by
      have h1 : 2 * (R : ℝ) * Real.sqrt ((4 * R + 2) * L) ≤ 4 * R ^ 2 * s := by
        calc 2 * (R : ℝ) * Real.sqrt ((4 * R + 2) * L) ≤ 2 * R * (2 * R * s) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * R ^ 2 * s := by ring
      have h2' : ((R : ℝ) + 1) * R ^ 2 ≤ 3 / 2 * R ^ 3 * s := by
        have : ((R : ℝ) + 1) * R ^ 2 ≤ 3 / 2 * R ^ 3 := by nlinarith
        have : 3 / 2 * (R : ℝ) ^ 3 ≤ 3 / 2 * R ^ 3 * s := by
          have : (0 : ℝ) ≤ 3 / 2 * R ^ 3 := by positivity
          nlinarith
        linarith
      nlinarith
    have hpoly : 4 * (R : ℝ) ^ 2 + 3 / 2 * R ^ 3 ≤ R ^ 5 := by
      have e : (R : ℝ) ^ 5 - (4 * R ^ 2 + 3 / 2 * R ^ 3) = R ^ 2 * (R ^ 3 - 3 / 2 * R - 4) := by ring
      have hsq2 : (R : ℝ) ^ 2 ≥ 4 := by nlinarith
      have hcube : (R : ℝ) ^ 3 ≥ 4 * R := by
        have : (R : ℝ) ^ 3 = R * R ^ 2 := by ring
        rw [this]
        nlinarith
      have hpos3 : (R : ℝ) ^ 3 - 3 / 2 * R - 4 ≥ 0 := by linarith
      have := mul_nonneg (sq_nonneg (R : ℝ)) hpos3
      linarith
    calc 1 / L * (2 * R * Real.sqrt ((4 * R + 2) * L) + (R + 1) * R ^ 2)
        ≤ 1 / L * ((4 * R ^ 2 + 3 / 2 * R ^ 3) * s) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = (4 * R ^ 2 + 3 / 2 * R ^ 3) / s := by
          rw [hLs]
          field_simp
      _ ≤ (R : ℝ) ^ 5 / s := div_le_div_of_nonneg_right hpoly hs0.le

open scoped Matrix.Norms.L2Operator in
theorem main (m R : ℕ) (hR : R ≠ 1) (y : Cube n) (hy : y ≠ zeroC n) :
    ‖∑ o ∈ Finset.range (R + 1),
        (1 - QEeq (n := n) (ℓ := m + 1) o) * Ht (ℓ := m + 1) y * QECeq (R : ℝ) o‖ ≤
      (R : ℝ) ^ 5 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by
  set Y := D0 m y * Dp m y + Dp m y * D0 m y with hY
  set c : ℂ := (((m + 1 : ℕ) : ℂ))⁻¹ with hc
  have hexp : (D0 m y + Dp m y) * (D0 m y + Dp m y) =
      D0 m y * D0 m y + Y + Dp m y * Dp m y := by
    rw [hY, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    abel
  have hterm : ∀ o : ℕ, (1 - QEeq (n := n) (ℓ := m + 1) o) * Ht (ℓ := m + 1) y * QECeq (R : ℝ) o =
      c • (Y * QECeq (R : ℝ) o + (1 - QEeq o) * (Dp m y * Dp m y) * QECeq (R : ℝ) o) := by
    intro o
    rw [Ht_eq m y hy, hexp, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      one_sub_QEeq_mul_QECeq, sub_zero, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, K_D0D0 m y hy, zero_add,
      K_Y m y hy]
  rw [Finset.sum_congr rfl (fun o _ => hterm o), ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Matrix.mul_sum, sum_QECeq]
  rw [norm_smul]
  have hcn : ‖c‖ = 1 / ((m : ℝ) + 1) := by
    rw [hc, norm_inv]
    push_cast
    rw [show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  rw [hcn]
  -- bounds
  set C := QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ) with hC
  have hCn : ‖C‖ ≤ 1 := by
    rw [hC]
    unfold QMAQCMASpecForr.Con
    exact norm_diag01 _
  have hDpC : ‖Dp m y * C‖ ≤ R := by
    rw [hC, Con_eq_Pi_Con m y hy R, ← Matrix.mul_assoc]
    calc ‖Dp m y * PiNS m y R * QMAQCMASpecForr.Con (R : ℝ)‖
        ≤ ‖Dp m y * PiNS m y R‖ * ‖QMAQCMASpecForr.Con (n := n) (ℓ := m + 1) (R : ℝ)‖ :=
          Matrix.l2_opNorm_mul _ _
      _ ≤ R * 1 := mul_le_mul (norm_Dp_Pi m y R) hCn (norm_nonneg _) (Nat.cast_nonneg _)
      _ = R := mul_one _
  have hD0C := norm_D0_Con m y hy R
  rw [← hC] at hD0C
  set S := Real.sqrt ((4 * R + 2) * (m + 1)) with hS
  have hA : ‖Y * C‖ ≤ 2 * R * S := by
    have h1 := Dp_Con m y R
    rw [← hC] at h1
    have h2 := D0_Con m y hy R
    rw [← hC] at h2
    have e1 : D0 m y * Dp m y * C = (D0 m y * C) * (Dp m y * C) := by
      calc D0 m y * Dp m y * C = D0 m y * (Dp m y * C) := Matrix.mul_assoc _ _ _
        _ = D0 m y * (C * Dp m y * C) := by rw [h1]
        _ = (D0 m y * C) * (Dp m y * C) := by simp only [Matrix.mul_assoc]
    have e2 : Dp m y * D0 m y * C = (Dp m y * PiNS m y R) * (D0 m y * C) := by
      calc Dp m y * D0 m y * C = Dp m y * (D0 m y * C) := Matrix.mul_assoc _ _ _
        _ = Dp m y * (PiNS m y R * D0 m y * C) := by rw [h2]
        _ = (Dp m y * PiNS m y R) * (D0 m y * C) := by simp only [Matrix.mul_assoc]
    rw [hY, Matrix.add_mul, e1, e2]
    have b1 : ‖(D0 m y * C) * (Dp m y * C)‖ ≤ S * R :=
      le_trans (Matrix.l2_opNorm_mul _ _) (mul_le_mul hD0C hDpC (norm_nonneg _) (Real.sqrt_nonneg _))
    have b2 : ‖(Dp m y * PiNS m y R) * (D0 m y * C)‖ ≤ R * S :=
      le_trans (Matrix.l2_opNorm_mul _ _)
        (mul_le_mul (norm_Dp_Pi m y R) hD0C (norm_nonneg _) (Nat.cast_nonneg _))
    calc ‖(D0 m y * C) * (Dp m y * C) + (Dp m y * PiNS m y R) * (D0 m y * C)‖
        ≤ ‖(D0 m y * C) * (Dp m y * C)‖ + ‖(Dp m y * PiNS m y R) * (D0 m y * C)‖ := norm_add_le _ _
      _ ≤ S * R + R * S := add_le_add b1 b2
      _ = 2 * R * S := by ring
  have hDpDp : ‖Dp m y * Dp m y * C‖ ≤ (R : ℝ) ^ 2 := by
    have h1 := Dp_Con m y R
    rw [← hC] at h1
    have e : Dp m y * Dp m y * C = (Dp m y * C) * (Dp m y * C) := by
      calc Dp m y * Dp m y * C = Dp m y * (Dp m y * C) := Matrix.mul_assoc _ _ _
        _ = Dp m y * (C * Dp m y * C) := by rw [h1]
        _ = (Dp m y * C) * (Dp m y * C) := by simp only [Matrix.mul_assoc]
    rw [e]
    calc ‖(Dp m y * C) * (Dp m y * C)‖ ≤ ‖Dp m y * C‖ * ‖Dp m y * C‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ R * R := mul_le_mul hDpC hDpC (norm_nonneg _) (Nat.cast_nonneg _)
      _ = (R : ℝ) ^ 2 := by ring
  have hB : ‖∑ o ∈ Finset.range (R + 1), (1 - QEeq (n := n) (ℓ := m + 1) o) * (Dp m y * Dp m y) *
      QECeq (R : ℝ) o‖ ≤ (R + 1) * (R : ℝ) ^ 2 := by
    refine le_trans (norm_sum_le _ _) ?_
    have hb : ∀ o ∈ Finset.range (R + 1), ‖(1 - QEeq (n := n) (ℓ := m + 1) o) * (Dp m y * Dp m y) *
        QECeq (R : ℝ) o‖ ≤ (R : ℝ) ^ 2 := by
      intro o _
      have e : (1 - QEeq (n := n) (ℓ := m + 1) o) * (Dp m y * Dp m y) * QECeq (R : ℝ) o =
          (1 - QEeq (n := n) (ℓ := m + 1) o) * (Dp m y * Dp m y * C) * QEeq o := by
        unfold QECeq
        rw [hC]
        simp only [Matrix.mul_assoc]
      rw [e]
      have n1 : ‖(1 : Matrix (Fock n (m + 1)) (Fock n (m + 1)) ℂ) - QEeq o‖ ≤ 1 := by
        rw [one_sub_QEeq]
        exact norm_diag10 _
      have n2 : ‖QEeq (n := n) (ℓ := m + 1) o‖ ≤ 1 := by
        unfold QEeq
        exact norm_diag01 _
      calc ‖(1 - QEeq (n := n) (ℓ := m + 1) o) * (Dp m y * Dp m y * C) * QEeq o‖
          ≤ ‖(1 - QEeq (n := n) (ℓ := m + 1) o) * (Dp m y * Dp m y * C)‖ * ‖QEeq (n := n) (ℓ := m + 1) o‖ :=
            Matrix.l2_opNorm_mul _ _
        _ ≤ (‖(1 : Matrix (Fock n (m + 1)) (Fock n (m + 1)) ℂ) - QEeq o‖ * ‖Dp m y * Dp m y * C‖) * 1 :=
            mul_le_mul (Matrix.l2_opNorm_mul _ _) n2 (norm_nonneg _) (by positivity)
        _ ≤ (1 * (R : ℝ) ^ 2) * 1 := by
            apply mul_le_mul_of_nonneg_right _ zero_le_one
            exact mul_le_mul n1 hDpDp (norm_nonneg _) zero_le_one
        _ = (R : ℝ) ^ 2 := by ring
    refine le_trans (Finset.sum_le_sum hb) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring_nf
    exact le_rfl
  have hfin := final_arith R hR ((m : ℝ) + 1) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith)
  have hcast : (((m + 1 : ℕ) : ℝ)) = (m : ℝ) + 1 := by push_cast; ring
  rw [hcast]
  calc 1 / ((m : ℝ) + 1) * ‖Y * C + ∑ o ∈ Finset.range (R + 1),
        (1 - QEeq (n := n) (ℓ := m + 1) o) * (Dp m y * Dp m y) * QECeq (R : ℝ) o‖
      ≤ 1 / ((m : ℝ) + 1) * (2 * R * S + (R + 1) * (R : ℝ) ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact le_trans (norm_add_le _ _) (add_le_add hA hB)
    _ ≤ (R : ℝ) ^ 5 / Real.sqrt ((m : ℝ) + 1) := hfin

end L133Proof

open L133Proof

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 13.3 (corrected: `R ≠ 1`)** (arXiv:2511.09551v2, p. 74). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (R : ℕ) (hR : R ≠ 1) (hRℓ : R ≤ ℓ)
    (y : Cube n) (hy : y ≠ zeroC n) :
    opNorm (∑ o ∈ Finset.range (R + 1),
        (1 - QEeq (ℓ := ℓ) o) * Ht y * QECeq (R : ℝ) o) ≤ (R : ℝ) ^ 5 / Real.sqrt ℓ := by
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  exact main m R hR y hy
