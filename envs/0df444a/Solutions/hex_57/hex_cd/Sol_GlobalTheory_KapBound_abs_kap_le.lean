-- Prove2me | solution 1 for GlobalTheory.KapBound.abs_kap_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:38:07.267156+00:00
-- url     : https://prove2.me/submissions/897fd98b-c966-4d71-8c17-8af6a57a57cb

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchurStatement
import Definitions.hex_a5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariantStatement
import Definitions.hex_d8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBoundStatement
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBoundStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBoundStatement
import Definitions.hex_23.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBound
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_KapBound_iterate_pderiv_mul
import Theorems.hex_94.hex_e4.Thm_GlobalTheory_KapBound_eval_iterate_of_shift
import Theorems.hex_01.hex_4b.Thm_GlobalTheory_T_hook_quotient_coefficient_bound
import Theorems.hex_b8.hex_67.Thm_GlobalTheory_T_hook_translation_invariant
import Theorems.hex_7e.hex_6f.Thm_GlobalTheory_T_iterated_derivative_homogeneous_bound
import Theorems.hex_a4.hex_e8.Thm_GlobalTheory_T_kappa_formula_hook_schur
import Theorems.hex_28.hex_67.Thm_GlobalTheory_T_vandermonde_derivative_ratio_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.KapBound
namespace GlobalTheory.KapBound
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (N : ℕ) (u : ι → Fin N → ℝ) (Q : ι → ℕ → MvPolynomial (ι × Fin N) ℝ) (g U : ℝ) (τ τ' : ι) (i : Fin N) (k : ℕ), 0 < g → (∀ τ a b, a ≠ b → u τ a ≠ u τ b) → IsDecomp u Q → 2 ≤ k → k ≤ N → (∀ a b, u τ a - u τ b ≤ U) → (∀ a, a ≠ i → g ≤ |u τ' i - u τ' a|) → |kap u k (X (τ', i) ^ (k - 1)) (Q τ k)| ≤ 2 ^ (k - 1) / (k.factorial : ℝ) * U * ((N : ℝ) * (1 + U / g)) ^ (k - 1) := by
  intro ι _ _ N u Q g U τ τ' i k hg hreg hQ hk hkN hU hsep
  have hU0 : 0 ≤ U := by simpa using hU i i
  obtain ⟨rr, hhom, hR, hmass⟩ := GlobalTheory.T.hook_quotient_coefficient_bound N k (by omega) hkN
  obtain ⟨hsR, hsE⟩ := GlobalTheory.T.hook_translation_invariant N k (u τ i) hk hkN
  set m : ℝ := 2 ^ (k - 1) / (k.factorial : ℝ) with hm
  have hm0 : 0 ≤ m := by positivity
  set w : Fin N → ℝ := fun j => u τ j - u τ i with hw
  have hwU : ∀ a, |w a| ≤ U := fun a => abs_sub_le_iff.mpr ⟨hU a i, hU i a⟩
  have hder : ∀ n, n ≤ k → |eval w ((pderiv i)^[n] rr)| ≤ m * (k : ℝ) ^ n * U ^ (k - n) := by
    intro n hn
    refine (GlobalTheory.T.iterated_derivative_homogeneous_bound N k n rr i U w hhom hn hU0 hwU).trans ?_
    gcongr
  have hE0 : eval (u τ) (detE (rho N)) = eval w (detE (rho N)) :=
    eval_iterate_of_shift i (u τ i) 0 (u τ) _ hsE
  have hRn : ∀ n, eval (u τ) ((pderiv i)^[n] (hookR N k)) = eval w ((pderiv i)^[n] (hookR N k)) :=
    fun n => eval_iterate_of_shift i (u τ i) n (u τ) _ hsR
  have hkN' : (k : ℝ) ≤ N := by exact_mod_cast hkN
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  rw [GlobalTheory.T.kappa_formula_hook_schur ι N u Q hreg hQ τ τ' i (l + 1) (by omega) hkN]
  simp only [Nat.add_sub_cancel] at *
  split_ifs with h
  · subst h
    have hs : ∀ n, |eval w ((pderiv i)^[n] (detE (rho N))) / eval w (detE (rho N))| ≤
        ((N : ℝ) / g) ^ n := by
      intro n
      refine GlobalTheory.T.vandermonde_derivative_ratio_bound N n w i g hg ?_ ?_
      · intro a b hab h
        exact hreg τ' a b hab (by simpa [hw] using h)
      · intro a ha
        have : w i - w a = u τ' i - u τ' a := by simp only [hw]; ring
        rw [this]; exact hsep a ha
    rw [abs_neg, hE0, hRn, hR, iterate_pderiv_mul, map_sum, Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e : (N : ℝ) * (1 + U / g) = N + U * (N / g) := by ring
    rw [e, Commute.add_pow' (Commute.all _ _), Finset.mul_sum]
    refine Finset.sum_le_sum fun ij hij => ?_
    have hl := mem_antidiagonal.mp hij
    have h1 := hder ij.1 (by omega)
    have h2 := hs ij.2
    have e2 : l + 1 - ij.1 = ij.2 + 1 := by omega
    rw [e2] at h1
    rw [map_mul, map_mul, map_natCast, mul_div_assoc, mul_div_assoc, abs_mul, abs_mul, Nat.abs_cast,
      nsmul_eq_mul]
    calc _ ≤ (l.choose ij.1 : ℝ) * ((m * (N : ℝ) ^ ij.1 * U ^ (ij.2 + 1)) * ((N : ℝ) / g) ^ ij.2) := by
          gcongr
          refine h1.trans ?_
          gcongr
      _ = _ := by ring
  · have h1 := hder 0 (by omega)
    have h2 := GlobalTheory.T.vandermonde_derivative_ratio_bound N l (u τ') i g hg (hreg τ') hsep
    have h3 : |eval (u τ) (hookR N (l + 1)) / eval (u τ) (detE (rho N))| ≤ m * U ^ (l + 1) := by
      have h4 := hRn 0
      simp only [Function.iterate_zero, id, pow_zero, mul_one, Nat.sub_zero] at h4 h1
      rw [h4, hE0, hR, map_mul, mul_div_assoc, abs_mul]
      have h5 : |eval w (detE (rho N)) / eval w (detE (rho N))| ≤ 1 := by
        rw [abs_div]; exact div_self_le_one _
      calc _ ≤ (m * U ^ (l + 1)) * 1 := by gcongr
        _ = _ := mul_one _
    rw [abs_neg, abs_mul]
    calc _ ≤ (m * U ^ (l + 1)) * ((N : ℝ) / g) ^ l := by gcongr
      _ = m * U * ((N : ℝ) * (U / g)) ^ l := by ring
      _ ≤ _ := by
        gcongr
        linarith
end GlobalTheory.KapBound
