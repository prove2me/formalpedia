-- Prove2me | solution 1 for GeneralQPA.lemma_S4_24
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:35:03.631604+00:00
-- url     : https://prove2.me/submissions/c46e2ba9-30f1-47f1-b20f-1d238424a4ca

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

open GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

namespace P2M_b5939e33

lemma sqrt_cmp {a b : ℝ} (h : a < b ∨ (a = b ∧ a = 0)) :
    Real.sqrt a ≤ Real.sqrt b ∧ (Real.sqrt a < Real.sqrt b ∨ (Real.sqrt a = 0 ∧ Real.sqrt b = 0)) := by
  rcases h with h | ⟨h1, h2⟩
  · refine ⟨Real.sqrt_le_sqrt h.le, ?_⟩
    by_cases ha : 0 ≤ a
    · left; exact Real.sqrt_lt_sqrt ha h
    · push Not at ha
      have h0 : Real.sqrt a = 0 := Real.sqrt_eq_zero'.mpr ha.le
      rcases (Real.sqrt_nonneg b).lt_or_eq with hb | hb
      · left; rw [h0]; exact hb
      · right; exact ⟨h0, hb.symm⟩
  · subst h1
    subst h2
    simp

lemma core {n : ℕ} (x x' y ε : Fin n → ℝ) (k s t : Fin n) (hst : s ≠ t)
    (hεsq : ∀ j, ε j * ε j = 1) (hεk : ε k = 1) (hεx : ∀ j, 0 ≤ ε j * x j)
    (hεy : ∀ j, j ≠ k → 0 < ε j * y j) (hx's : x' s = x s + 1) (hx't : x' t = x t - 1)
    (hx'o : ∀ j, j ≠ s → j ≠ t → x' j = x j) (c : ℝ) :
    ∃ Z : ℝ, 0 ≤ Z ∧
      c * (∏ j, x j) / (∏ j ∈ univ.erase k, y j) = c * x s * x t * (ε s * ε t * Z) ∧
      c * (∏ j, x' j) / (∏ j ∈ univ.erase k, y j) =
        c * (x s + 1) * (x t - 1) * (ε s * ε t * Z) := by
  have htmem : t ∈ univ.erase s := mem_erase.mpr ⟨fun h => hst h.symm, mem_univ t⟩
  have hpx : ∏ j, x j = x s * (x t * ∏ j ∈ (univ.erase s).erase t, x j) := by
    rw [mul_prod_erase _ _ htmem, mul_prod_erase _ _ (mem_univ s)]
  have hpx' : ∏ j, x' j = x' s * (x' t * ∏ j ∈ (univ.erase s).erase t, x' j) := by
    rw [mul_prod_erase _ _ htmem, mul_prod_erase _ _ (mem_univ s)]
  have hTeq : ∏ j ∈ (univ.erase s).erase t, x' j = ∏ j ∈ (univ.erase s).erase t, x j := by
    apply prod_congr rfl
    intro j hj
    rw [mem_erase, mem_erase] at hj
    exact hx'o j hj.2.1 hj.1
  have hX0 : 0 ≤ ∏ j ∈ (univ.erase s).erase t, (ε j * x j) := prod_nonneg (fun j _ => hεx j)
  have hY0 : 0 < ∏ j ∈ univ.erase k, (ε j * y j) :=
    prod_pos (fun j hj => hεy j (ne_of_mem_erase hj))
  have hMX : ∏ j ∈ (univ.erase s).erase t, x j =
      (∏ j ∈ (univ.erase s).erase t, ε j) * ∏ j ∈ (univ.erase s).erase t, (ε j * x j) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [← mul_assoc, hεsq, one_mul]
  have hDY : ∏ j ∈ univ.erase k, y j =
      (∏ j ∈ univ.erase k, ε j) * ∏ j ∈ univ.erase k, (ε j * y j) := by
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro j _
    rw [← mul_assoc, hεsq, one_mul]
  have hPe1 : ∏ j, ε j = ε s * (ε t * ∏ j ∈ (univ.erase s).erase t, ε j) := by
    rw [mul_prod_erase _ _ htmem, mul_prod_erase _ _ (mem_univ s)]
  have hPe2 : ∏ j ∈ univ.erase k, ε j = ∏ j, ε j := by
    rw [← mul_prod_erase _ _ (mem_univ k), hεk, one_mul]
  set M := ∏ j ∈ (univ.erase s).erase t, x j with hM
  set D := ∏ j ∈ univ.erase k, y j with hD
  have hsign : 0 ≤ ε s * ε t * M * D := by
    rw [hMX, hDY, hPe2]
    have : ε s * ε t * ((∏ j ∈ (univ.erase s).erase t, ε j) *
        ∏ j ∈ (univ.erase s).erase t, (ε j * x j)) * ((∏ j, ε j) * ∏ j ∈ univ.erase k, (ε j * y j)) =
        (∏ j, ε j) * (∏ j, ε j) *
          ((∏ j ∈ (univ.erase s).erase t, (ε j * x j)) * ∏ j ∈ univ.erase k, (ε j * y j)) := by
      rw [hPe1]; ring
    rw [this]
    exact mul_nonneg (mul_self_nonneg _) (mul_nonneg hX0 hY0.le)
  have hZ0 : 0 ≤ ε s * ε t * (M / D) := by
    rw [← mul_div_assoc]
    rcases mul_nonneg_iff.mp hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact div_nonneg h1 h2
    · exact div_nonneg_of_nonpos h1 h2
  have hsq : ε s * ε t * (ε s * ε t * (M / D)) = M / D := by
    have h1 := hεsq s
    have h2 := hεsq t
    calc ε s * ε t * (ε s * ε t * (M / D)) = (ε s * ε s) * (ε t * ε t) * (M / D) := by ring
      _ = M / D := by rw [h1, h2]; ring
  refine ⟨ε s * ε t * (M / D), hZ0, ?_, ?_⟩
  · rw [hpx, hsq]
    ring
  · rw [hpx', hTeq, hx's, hx't, hsq]
    ring

lemma cmp_pos {R R' c e xs xt Z : ℝ} (hc : 0 < c) (hZ : 0 ≤ Z)
    (hR : R = c * xs * xt * (e * Z)) (hR' : R' = c * (xs + 1) * (xt - 1) * (e * Z))
    (he : 0 < e * (xt - xs - 1)) : R < R' ∨ (R = R' ∧ R = 0) := by
  rcases hZ.lt_or_eq with hZ | hZ
  · left
    have h1 : R' - R = c * Z * (e * (xt - xs - 1)) := by rw [hR, hR']; ring
    have h2 : 0 < c * Z * (e * (xt - xs - 1)) := mul_pos (mul_pos hc hZ) he
    linarith
  · right
    subst hZ
    constructor
    · rw [hR, hR']; ring
    · rw [hR]; ring

lemma cmp_neg {R R' c e xs xt Z : ℝ} (hc : 0 < c) (hZ : 0 ≤ Z)
    (hR : R = c * xs * xt * (e * Z)) (hR' : R' = c * (xs + 1) * (xt - 1) * (e * Z))
    (he : e * (xt - xs - 1) < 0) : R' < R ∨ (R' = R ∧ R' = 0) := by
  rcases hZ.lt_or_eq with hZ | hZ
  · left
    have h1 : R' - R = c * Z * (e * (xt - xs - 1)) := by rw [hR, hR']; ring
    have h2 : c * Z * (e * (xt - xs - 1)) < 0 := mul_neg_of_pos_of_neg (mul_pos hc hZ) he
    linarith
  · right
    subst hZ
    constructor
    · rw [hR, hR']; ring
    · rw [hR']; ring

end P2M_b5939e33

open P2M_b5939e33 in
theorem solution {d : ℕ} (ς lam : YD d) (hς : IsYD ς) (m : ℕ) (hm : 1 ≤ m)
    (hlam : IsValidEnv ς lam m) (k s t : Fin d) (hst : s ≠ t)
    (hs : ∀ h : s.val + 1 < d, ς (nextRow s h) < lam s) (ht : lam t < ς t) :
    let F := fSymbol ς lam m k
    let F' := fSymbol ς (lam - unitVec s + unitVec t) m k
    ((k ≤ s ∧ t < k) ∨ (k ≤ s ∧ s < t) ∨ (s < t ∧ t < k) ∨ (s < k ∧ k ≤ t) ∨
        (s < k ∧ t < s) ∨ (t < s ∧ k ≤ t)) ∧
    ((k ≤ s ∧ t < k) ∨ (k ≤ s ∧ s < t) ∨ (s < t ∧ t < k) →
        F ≤ F' ∧ (F < F' ∨ (F = 0 ∧ F' = 0))) ∧
    ((s < k ∧ k ≤ t) ∨ (s < k ∧ t < s) ∨ (t < s ∧ k ≤ t) →
        F' ≤ F ∧ (F' < F ∨ (F = 0 ∧ F' = 0))) := by
  intro F F'
  have hstv : s.val ≠ t.val := fun h => hst (Fin.ext h)
  have hcases : ((k ≤ s ∧ t < k) ∨ (k ≤ s ∧ s < t) ∨ (s < t ∧ t < k) ∨ (s < k ∧ k ≤ t) ∨
      (s < k ∧ t < s) ∨ (t < s ∧ k ≤ t)) := by
    simp only [Fin.lt_def, Fin.le_def]
    omega
  have hlam1 := hlam.1
  have hlam2 := hlam.2.1
  let x : Fin d → ℝ := fun j => ((ς k - lam j + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ)
  let x' : Fin d → ℝ := fun j =>
    ((ς k - (lam - unitVec s + unitVec t) j + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ)
  let y : Fin d → ℝ := fun j => ((ς k - ς j + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ)
  let ε : Fin d → ℝ := fun j => if j < k then -1 else 1
  have hεsq : ∀ j, ε j * ε j = 1 := by
    intro j; simp only [ε]; split_ifs <;> norm_num
  have hεk : ε k = 1 := by simp [ε]
  have hxneg : ∀ j, j < k → x j < 0 := by
    intro j hj
    have hjk : j.val < k.val := hj
    have hj1 : j.val + 1 < d := by have := k.isLt; omega
    have h1 := hlam2 j hj1
    have h2 : ς k ≤ ς (nextRow j hj1) := hς (by
      show (⟨j.val + 1, hj1⟩ : Fin d) ≤ k
      rw [Fin.le_iff_val_le_val]; simp only; omega)
    have h3 : (j.val : ℤ) < (k.val : ℤ) := by exact_mod_cast hjk
    have : ς k - lam j + ((j : ℤ) - (k : ℤ)) < 0 := by omega
    show ((ς k - lam j + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) < 0
    exact_mod_cast this
  have hxnn : ∀ j, k ≤ j → 0 ≤ x j := by
    intro j hj
    have hjk : k.val ≤ j.val := hj
    have h1 := hlam1 j
    have h2 : ς j ≤ ς k := hς hj
    have h3 : (k.val : ℤ) ≤ (j.val : ℤ) := by exact_mod_cast hjk
    have : 0 ≤ ς k - lam j + ((j : ℤ) - (k : ℤ)) := by omega
    show (0 : ℝ) ≤ ((ς k - lam j + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ)
    exact_mod_cast this
  have hyneg : ∀ j, j < k → y j < 0 := by
    intro j hj
    have hjk : j.val < k.val := hj
    have h2 : ς k ≤ ς j := hς hj.le
    have h3 : (j.val : ℤ) < (k.val : ℤ) := by exact_mod_cast hjk
    have : ς k - ς j + ((j : ℤ) - (k : ℤ)) < 0 := by omega
    show ((ς k - ς j + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ) < 0
    exact_mod_cast this
  have hypos : ∀ j, k < j → 0 < y j := by
    intro j hj
    have hjk : k.val < j.val := hj
    have h2 : ς j ≤ ς k := hς hj.le
    have h3 : (k.val : ℤ) < (j.val : ℤ) := by exact_mod_cast hjk
    have : 0 < ς k - ς j + ((j : ℤ) - (k : ℤ)) := by omega
    show (0 : ℝ) < ((ς k - ς j + ((j : ℤ) - (k : ℤ)) : ℤ) : ℝ)
    exact_mod_cast this
  have hεx : ∀ j, 0 ≤ ε j * x j := by
    intro j
    by_cases hj : j < k
    · have : ε j = -1 := by simp [ε, hj]
      rw [this]; linarith [hxneg j hj]
    · have : ε j = 1 := by simp [ε, hj]
      rw [this]; linarith [hxnn j (not_lt.mp hj)]
  have hεy : ∀ j, j ≠ k → 0 < ε j * y j := by
    intro j hjk
    by_cases hj : j < k
    · have : ε j = -1 := by simp [ε, hj]
      rw [this]; linarith [hyneg j hj]
    · have : ε j = 1 := by simp [ε, hj]
      have hkj : k < j := lt_of_le_of_ne (not_lt.mp hj) (Ne.symm hjk)
      rw [this]; linarith [hypos j hkj]
  have hx's : x' s = x s + 1 := by
    simp only [x', x, Pi.add_apply, Pi.sub_apply, unitVec, if_neg hst]
    push_cast; ring
  have hx't : x' t = x t - 1 := by
    simp only [x', x, Pi.add_apply, Pi.sub_apply, unitVec, if_neg (Ne.symm hst)]
    push_cast; ring
  have hx'o : ∀ j, j ≠ s → j ≠ t → x' j = x j := by
    intro j hjs hjt
    simp only [x', x, Pi.add_apply, Pi.sub_apply, unitVec, if_neg hjs, if_neg hjt]
    push_cast; ring
  obtain ⟨Z, hZ0, hReq, hR'eq⟩ :=
    core x x' y ε k s t hst hεsq hεk hεx hεy hx's hx't hx'o (1 / (m : ℝ))
  have hR : fSymbolSqFormula ς lam m k = 1 / (m : ℝ) * x s * x t * (ε s * ε t * Z) := hReq
  have hR' : fSymbolSqFormula ς (lam - unitVec s + unitVec t) m k =
      1 / (m : ℝ) * (x s + 1) * (x t - 1) * (ε s * ε t * Z) := hR'eq
  have hc : (0 : ℝ) < 1 / (m : ℝ) := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  -- comparisons of x s and x t
  have hdiff1 : s < t → 0 < x t - x s - 1 := by
    intro hlt
    have hltv : s.val < t.val := hlt
    have hs1 : s.val + 1 < d := by have := t.isLt; omega
    have h1 := hs hs1
    have h2 : ς t ≤ ς (nextRow s hs1) := hς (by
      show (⟨s.val + 1, hs1⟩ : Fin d) ≤ t
      rw [Fin.le_iff_val_le_val]; simp only; omega)
    have h3 : (s.val : ℤ) < (t.val : ℤ) := by exact_mod_cast hltv
    have : 0 < (ς k - lam t + ((t : ℤ) - (k : ℤ))) - (ς k - lam s + ((s : ℤ) - (k : ℤ))) - 1 := by
      omega
    show (0 : ℝ) < ((ς k - lam t + ((t : ℤ) - (k : ℤ)) : ℤ) : ℝ) -
      ((ς k - lam s + ((s : ℤ) - (k : ℤ)) : ℤ) : ℝ) - 1
    exact_mod_cast this
  have hdiff2 : t < s → x t - x s - 1 < 0 := by
    intro hlt
    have hltv : t.val < s.val := hlt
    have ht1 : t.val + 1 < d := by have := s.isLt; omega
    have h1 := hlam2 t ht1
    have h2 : ς s ≤ ς (nextRow t ht1) := hς (by
      show (⟨t.val + 1, ht1⟩ : Fin d) ≤ s
      rw [Fin.le_iff_val_le_val]; simp only; omega)
    have h4 := hlam1 s
    have h3 : (t.val : ℤ) < (s.val : ℤ) := by exact_mod_cast hltv
    have : (ς k - lam t + ((t : ℤ) - (k : ℤ))) - (ς k - lam s + ((s : ℤ) - (k : ℤ))) - 1 < 0 := by
      omega
    show ((ς k - lam t + ((t : ℤ) - (k : ℤ)) : ℤ) : ℝ) -
      ((ς k - lam s + ((s : ℤ) - (k : ℤ)) : ℤ) : ℝ) - 1 < 0
    exact_mod_cast this
  have hεlt : ∀ j, j < k → ε j = -1 := by intro j hj; simp [ε, hj]
  have hεge : ∀ j, k ≤ j → ε j = 1 := by intro j hj; simp [ε, not_lt.mpr hj]
  refine ⟨hcases, ?_, ?_⟩
  · intro h
    have he : 0 < ε s * ε t * (x t - x s - 1) := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hεge s h1, hεlt t h2]
        have := hdiff2 (lt_of_lt_of_le h2 h1); linarith
      · rw [hεge s h1, hεge t (le_of_lt (lt_of_le_of_lt h1 h2))]
        have := hdiff1 h2; linarith
      · rw [hεlt s (lt_trans h1 h2), hεlt t h2]
        have := hdiff1 h1; linarith
    have hcmp := cmp_pos hc hZ0 hR hR' he
    show fSymbol ς lam m k ≤ fSymbol ς (lam - unitVec s + unitVec t) m k ∧
      (fSymbol ς lam m k < fSymbol ς (lam - unitVec s + unitVec t) m k ∨
        (fSymbol ς lam m k = 0 ∧ fSymbol ς (lam - unitVec s + unitVec t) m k = 0))
    unfold fSymbol
    split_ifs with hrem
    · exact sqrt_cmp hcmp
    · simp
  · intro h
    have he : ε s * ε t * (x t - x s - 1) < 0 := by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hεlt s h1, hεge t h2]
        have := hdiff1 (lt_of_lt_of_le h1 h2); linarith
      · rw [hεlt s h1, hεlt t (lt_trans h2 h1)]
        have := hdiff2 h2; linarith
      · rw [hεge s (le_of_lt (lt_of_le_of_lt h2 h1)), hεge t h2]
        have := hdiff2 h1; linarith
    have hcmp := cmp_neg hc hZ0 hR hR' he
    show fSymbol ς (lam - unitVec s + unitVec t) m k ≤ fSymbol ς lam m k ∧
      (fSymbol ς (lam - unitVec s + unitVec t) m k < fSymbol ς lam m k ∨
        (fSymbol ς lam m k = 0 ∧ fSymbol ς (lam - unitVec s + unitVec t) m k = 0))
    unfold fSymbol
    split_ifs with hrem
    · obtain ⟨h1, h2⟩ := sqrt_cmp hcmp
      exact ⟨h1, h2.imp id (fun h => ⟨h.2, h.1⟩)⟩
    · simp

