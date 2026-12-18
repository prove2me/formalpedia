-- Prove2me | solution 1 for QMAQCMASpecForr.corollary_13_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:32:29.098634+00:00
-- url     : https://prove2.me/submissions/8b036b15-d60d-4e4c-8403-38a182b72bc6

import Mathlib
import Definitions.hex_7a.hex_18.Def_QMAQCMASpecForr_Section13
import Theorems.hex_63.hex_b7.Thm_QMAQCMASpecForr_lemma_13_3

set_option autoImplicit false
set_option linter.unusedSectionVars false

open QMAQCMASpecForr
open scoped BigOperators ComplexOrder
open Matrix Classical

namespace Cor134Proof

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

end Cor134Proof

open Cor134Proof

/-- **Corollary 13.4** (arXiv:2511.09551v2, p. 76). -/
theorem solution (n ℓ : ℕ) (hn : 1 ≤ n) (hℓ : 1 ≤ ℓ) (R : ℕ) (hR : R ≠ 1)
    (hRℓ : R ≤ ℓ) (y : Cube n) (hy : y ≠ zeroC n) :
    opNorm (∑ o ∈ Finset.range (R + 1),
        (1 - QEeq (ℓ := ℓ) o) * Gt2 y * QECeq (R : ℝ) o) ≤ (R : ℝ) ^ 5 / Real.sqrt ℓ := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
  have hzero : ∀ o : ℕ, (1 - QEeq (ℓ := ℓ' + 1) (n := n) o) * QECeq (R : ℝ) o = 0 := by
    intro o
    unfold QECeq QMAQCMASpecForr.Con QEeq
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub, Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_zero]
    congr 1
    funext u
    split_ifs <;> simp_all
  have h : ∑ o ∈ Finset.range (R + 1),
      (1 - QEeq (ℓ := ℓ' + 1) (n := n) o) * Gt2 y * QECeq (R : ℝ) o =
      ∑ o ∈ Finset.range (R + 1),
        (1 - QEeq (ℓ := ℓ' + 1) (n := n) o) * Ht y * QECeq (R : ℝ) o := by
    apply Finset.sum_congr rfl
    intro o _
    rw [Gt2_eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hzero, add_zero]
  rw [h]
  exact lemma_13_3 n (ℓ' + 1) hn hℓ R hR hRℓ y hy
