-- Prove2me | solution 1 for BasketMVMNL.M_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T23:36:14.602397+00:00
-- url     : https://prove2.me/submissions/4df7fbfc-d505-4f63-93f1-af1bab5b74dd

import Mathlib
import Definitions.hex_70.hex_e1.Def_BasketMVMNL_Model
import Definitions.hex_18.hex_1c.Def_BasketMVMNL_Rounding

open BasketMVMNL

lemma mexp_le_aux (e g : ℝ) (he : 0 < e) (hg : 1 ≤ g) :
    (mexp e g : ℝ) ≤ 1 + Real.log g / Real.log (1 + e) := by
  have hl : 0 < Real.log (1 + e) := Real.log_pos (by linarith)
  set x := Real.log g / Real.log (1 + e) with hx
  have hx0 : 0 ≤ x := div_nonneg (Real.log_nonneg hg) hl.le
  set n := max 1 ⌈x⌉₊ with hn
  have hgn : g ≤ (1 + e) ^ n := by
    have hgpos : 0 < g := by linarith
    have hpow : 0 < (1 + e) ^ n := pow_pos (by linarith) n
    rw [← Real.log_le_log_iff hgpos hpow, Real.log_pow]
    have h1 : x ≤ (n : ℝ) := by
      calc x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
        _ ≤ (n : ℝ) := by exact_mod_cast le_max_right _ _
    have : Real.log g = x * Real.log (1 + e) := by
      rw [hx]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right h1 hl.le
  have hex : ∃ m : ℕ, 1 ≤ m ∧ g ≤ (1 + e) ^ m := ⟨n, le_max_left _ _, hgn⟩
  have hle : mexp e g ≤ n := by
    classical
    unfold mexp
    rw [dif_pos hex]
    exact Nat.find_min' hex ⟨le_max_left _ _, hgn⟩
  have hnle : (n : ℝ) ≤ 1 + x := by
    rcases le_total 1 ⌈x⌉₊ with h | h
    · rw [hn, max_eq_right h]
      have := Nat.ceil_lt_add_one hx0
      linarith
    · rw [hn, max_eq_left h]; push_cast; linarith
  calc (mexp e g : ℝ) ≤ n := by exact_mod_cast hle
    _ ≤ 1 + x := hnle

theorem solution {J I : ℕ} (P : Instance J I) (hP : P.Standing) (hψ : NoInteraction P)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    (Mcap (ε / (2 * (J : ℝ))) P : ℝ) ≤ 1 + 4 * (J : ℝ) * Real.log (β P) / ε := by
  have hJ : (1 : ℝ) ≤ J := by exact_mod_cast hP.one_le_J
  have hne : (Finset.univ : Finset (Fin J)).Nonempty :=
    ⟨⟨0, hP.one_le_J⟩, Finset.mem_univ _⟩
  set e := ε / (2 * (J : ℝ)) with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]; linarith
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ hne
    (fun j => mexp e (1 + ∑ i, P.v j i))
  have hM : Mcap e P = mexp e (1 + ∑ i, P.v j i) := hj
  set g := 1 + ∑ i, P.v j i with hgdef
  have hg1 : 1 ≤ g := by
    have : 0 ≤ ∑ i, P.v j i := Finset.sum_nonneg fun i _ => (hP.v_pos j i).le
    linarith
  have hgβ : g ≤ β P := by
    unfold β; rw [dif_pos hne]
    exact Finset.le_sup' (fun j => 1 + ∑ i, P.v j i) (Finset.mem_univ j)
  have hlogg : Real.log g ≤ Real.log (β P) := Real.log_le_log (by linarith) hgβ
  have hlg0 : 0 ≤ Real.log g := Real.log_nonneg hg1
  have hl : e / 2 ≤ Real.log (1 + e) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + e by linarith)
    have : e / 2 ≤ 1 - (1 + e)⁻¹ := by
      rw [show 1 - (1 + e)⁻¹ = e / (1 + e) by field_simp; ring]
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
    linarith
  have hlpos : 0 < e / 2 := by positivity
  rw [hM]
  calc (mexp e g : ℝ) ≤ 1 + Real.log g / Real.log (1 + e) := mexp_le_aux e g he0 hg1
    _ ≤ 1 + Real.log (β P) / (e / 2) := by
        gcongr
        exact le_trans hlg0 hlogg
    _ = 1 + 4 * (J : ℝ) * Real.log (β P) / ε := by
        rw [he]; field_simp; ring
