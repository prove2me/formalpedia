-- Prove2me | solution 1 for DetPermanentApprox.Alg.algOut_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:54:13.800459+00:00
-- url     : https://prove2.me/submissions/e85944a1-e7fc-414e-b656-d5562f787c8f

import Mathlib
import Definitions.hex_3a.hex_1f.Def_DetPermanentApprox_Alg_Main
import Theorems.hex_55.hex_40.Thm_DetPermanentApprox_Alg_phaseA_correct
import Theorems.hex_33.hex_68.Thm_DetPermanentApprox_Alg_optimize_correct

namespace DetPermanentApprox.Alg.TOP

open DetPermanentApprox.Main

theorem sOf_spec {ε : ℝ} (hε : 0 < ε) :
    2 ≤ sOf ε ∧ (1 : ℝ) / 2 ^ sOf ε ≤ ε / 4 ∧ (sOf ε = 2 ∨ ε / 4 < (1 : ℝ) / 2 ^ (sOf ε - 1)) := by
  classical
  unfold sOf
  rw [dif_pos hε]
  generalize_proofs hex
  have hs := Nat.find_spec hex
  refine ⟨hs.1, hs.2, ?_⟩
  by_cases h2 : Nat.find hex = 2
  · exact Or.inl h2
  · right
    have hlt : Nat.find hex - 1 < Nat.find hex := by have := hs.1; omega
    have hn := Nat.find_min hex hlt
    simp only [not_and, not_le] at hn
    exact hn (by have := hs.1; omega)

/-- `2^s < 8/ε` for `s = sOf ε`, `0 < ε ≤ 1`. -/
theorem two_pow_sOf_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : (2 : ℝ) ^ sOf ε < 8 / ε := by
  obtain ⟨h2, -, h3⟩ := sOf_spec hε
  rcases h3 with h | h
  · rw [h, lt_div_iff₀ hε]; nlinarith
  · have hs : sOf ε = (sOf ε - 1) + 1 := by omega
    rw [hs, pow_succ]
    have hp : (0 : ℝ) < 2 ^ (sOf ε - 1) := by positivity
    rw [lt_div_iff₀ hp] at h
    rw [lt_div_iff₀ hε]; nlinarith

/-- The final accuracy chain. -/
theorem accuracy_chain {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {s n : ℕ} (hs : (1 : ℝ) / 2 ^ s ≤ ε / 4)
    (hn : 2 ≤ n) :
    (1 + (eta s : ℝ)) * (1 + (1 : ℝ) / 2 ^ s) * Real.exp ((alpha s : ℝ) * n) ≤ (1 + ε) ^ n := by
  set a : ℝ := 1 / 2 ^ s with ha
  have ha0 : 0 ≤ a := by positivity
  have heta : (eta s : ℝ) = a / 16 := by simp [eta, alpha, ha]
  have halpha : (alpha s : ℝ) = a := by simp [alpha, ha]
  rw [heta, halpha]
  have h1 : 1 + a / 16 ≤ Real.exp (a / 16) := by have := Real.add_one_le_exp (a / 16); linarith
  have h2 : 1 + a ≤ Real.exp a := by have := Real.add_one_le_exp a; linarith
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  calc (1 + a / 16) * (1 + a) * Real.exp (a * n)
      ≤ Real.exp (a / 16) * Real.exp a * Real.exp (a * n) := by gcongr
    _ = Real.exp (a / 16 + a + a * n) := by rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (n * (ε / 2)) := by
        apply Real.exp_le_exp.mpr
        nlinarith
    _ = Real.exp (ε / 2) ^ n := by rw [← Real.exp_nat_mul]
    _ ≤ (1 + ε) ^ n := by
        gcongr
        rw [← Real.exp_log (by linarith : (0 : ℝ) < 1 + ε)]
        apply Real.exp_le_exp.mpr
        have h := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + ε)
        have h' : ε / 2 ≤ 1 - (1 + ε)⁻¹ := by
          rw [show 1 - (1 + ε)⁻¹ = ε / (1 + ε) by field_simp; ring]
          rw [div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
        linarith

/-- `s + 1 ≤ 6 log(2/ε)` for `s = sOf ε`. -/
theorem sOf_succ_le_log {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (sOf ε : ℝ) + 1 ≤ 6 * Real.log (2 / ε) := by
  have h8 := two_pow_sOf_lt hε hε1
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  -- s log 2 < log (8/ε) = 2 log 2 + log(2/ε)
  have hlog : (sOf ε : ℝ) * Real.log 2 < 2 * Real.log 2 + Real.log (2 / ε) := by
    have : Real.log ((2 : ℝ) ^ sOf ε) < Real.log (8 / ε) :=
      Real.log_lt_log (by positivity) h8
    rw [Real.log_pow] at this
    have e : Real.log (8 / ε) = 2 * Real.log 2 + Real.log (2 / ε) := by
      rw [show (8 : ℝ) / ε = 2 ^ 2 * (2 / ε) by ring, Real.log_mul (by norm_num) (by positivity),
        Real.log_pow]; push_cast; ring
    linarith
  have hle : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hs0 : (0 : ℝ) ≤ sOf ε := by positivity
  nlinarith

/-- `4^s (s+1)^3 ≤ 13824 ε⁻² log(2/ε)³` for `s = sOf ε`. -/
theorem four_pow_sOf_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (4 : ℝ) ^ sOf ε * ((sOf ε : ℝ) + 1) ^ 3 ≤ 13824 * (ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3) := by
  have h8 := two_pow_sOf_lt hε hε1
  have h4 : (4 : ℝ) ^ sOf ε ≤ 64 * ε⁻¹ ^ 2 := by
    have : (4 : ℝ) ^ sOf ε = (2 ^ sOf ε) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    have h0 : (0 : ℝ) ≤ 2 ^ sOf ε := by positivity
    calc ((2 : ℝ) ^ sOf ε) ^ 2 ≤ (8 / ε) ^ 2 := by gcongr
      _ = 64 * ε⁻¹ ^ 2 := by field_simp; norm_num
  have hs := sOf_succ_le_log hε hε1
  have hs0 : (0 : ℝ) ≤ (sOf ε : ℝ) + 1 := by positivity
  have h3 : ((sOf ε : ℝ) + 1) ^ 3 ≤ (6 * Real.log (2 / ε)) ^ 3 := by gcongr
  calc (4 : ℝ) ^ sOf ε * ((sOf ε : ℝ) + 1) ^ 3 ≤ (64 * ε⁻¹ ^ 2) * (6 * Real.log (2 / ε)) ^ 3 := by
        gcongr
    _ = 13824 * (ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3) := by ring

/-- `ε⁻² log(2/ε)³ ≥ 1/4` for `0 < ε ≤ 1`. -/
theorem quarter_le_exponent {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    1 / 4 ≤ ε⁻¹ ^ 2 * Real.log (2 / ε) ^ 3 := by
  have hl2 := Real.log_two_gt_d9
  have hle : Real.log 2 ≤ Real.log (2 / ε) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hε]; linarith)
  have hi : 1 ≤ ε⁻¹ := by rw [le_inv_comm₀ (by norm_num) hε]; simpa using hε1
  have h1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := one_le_pow₀ hi
  have h2 : (0.69 : ℝ) ^ 3 ≤ Real.log (2 / ε) ^ 3 := by gcongr; linarith
  nlinarith

end DetPermanentApprox.Alg.TOP

namespace DetPermanentApprox.Alg.TOP

open DetPermanentApprox.Main
open scoped BigOperators

/-- Accuracy of the full algorithm (mathematical level). -/
theorem algOut_correct_aux {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    A.permanent ≤ algOut (sOf ε) A ∧ algOut (sOf ε) A ≤ (1 + ε) ^ n * A.permanent := by
  obtain ⟨hs2, hsε, -⟩ := sOf_spec hε
  set s := sOf ε
  unfold algOut
  by_cases h0 : n = 0
  · subst h0
    simp [Matrix.permanent]
  rw [if_neg h0]
  by_cases h1 : n = 1
  · subst h1
    rw [dif_pos rfl]
    simp [Matrix.permanent]
    have := hA 0 0
    nlinarith
  rw [dif_neg h1]
  have hn : 2 ≤ n := by omega
  obtain ⟨hnone, hsome⟩ := DetPermanentApprox.Alg.phaseA_correct A hA s
  rcases hsc : scaling A with _ | ⟨X, Y⟩
  · have := hnone hsc
    simp [this]
  · obtain ⟨hX, hY, hperB, hRD, -, hBC, hCB⟩ := hsome X Y hsc
    simp only
    set C := roundUp (scaleMatrix A X Y) (precision n s)
    obtain ⟨hlo, hhi⟩ := optimize_correct hn C (precision n s) s hs2 hRD
    set S : ℝ := (∏ i, X i) * ∏ j, Y j
    have hS : 0 < S := by
      have := Finset.prod_pos fun i (_ : i ∈ Finset.univ) => hX i
      have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hY j
      positivity
    have hperA : 0 ≤ A.permanent := by
      unfold Matrix.permanent
      exact Finset.sum_nonneg fun σ _ => Finset.prod_nonneg fun i _ => hA _ _
    have hchain := accuracy_chain hε hε1 hsε hn
    have hα : (alpha s : ℝ) = 1 / 2 ^ s := by simp [alpha]
    constructor
    · rw [le_div_iff₀ hS]
      calc A.permanent * S = (scaleMatrix A X Y).permanent := by rw [hperB]; ring
        _ ≤ (realMatrix C).permanent := hBC
        _ ≤ _ := hlo
    · rw [div_le_iff₀ hS]
      have hE : 0 ≤ (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) := by
        have : (0 : ℝ) ≤ eta s := by simp [eta, alpha]; positivity
        positivity
      calc (optValue C (precision n s) s : ℝ)
          ≤ (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) * (realMatrix C).permanent := hhi
        _ ≤ (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) *
              ((1 + (alpha s : ℝ)) * (scaleMatrix A X Y).permanent) := by gcongr
        _ = ((1 + (eta s : ℝ)) * (1 + 1 / 2 ^ s) * Real.exp ((alpha s : ℝ) * n)) *
              (A.permanent * S) := by rw [hperB, hα]; ring
        _ ≤ (1 + ε) ^ n * (A.permanent * S) := by gcongr
        _ = (1 + ε) ^ n * A.permanent * S := by ring

end DetPermanentApprox.Alg.TOP

open DetPermanentApprox.Main DetPermanentApprox.Alg in
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ∀ i j, 0 ≤ A i j) :
    A.permanent ≤ algOut (sOf ε) A ∧ algOut (sOf ε) A ≤ (1 + ε) ^ n * A.permanent :=
  DetPermanentApprox.Alg.TOP.algOut_correct_aux hε hε1 A hA
