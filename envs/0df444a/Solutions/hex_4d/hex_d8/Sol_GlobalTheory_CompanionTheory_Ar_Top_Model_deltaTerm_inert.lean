-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.deltaTerm_inert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:56:35.187056+00:00
-- url     : https://prove2.me/submissions/e1600ca6-8e45-40b4-b66b-bf439a7051a4

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Theorems.hex_ae.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_degFl_C_mul
import Theorems.hex_cd.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_pkLow_zero
import Theorems.hex_f8.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_pLie_inr_zero
import Theorems.hex_8d.hex_5a.Thm_Formalism_DegreeFormula_PPowSum_degFl_C_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.Model
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Top.Model
theorem _root_.solution {j p : ℕ} (hj : j ≤ N) (hp : 2 ≤ p) (τ : Ψ) (fr : ℕ → Ψ) (Q : RP Ψ N) :
    deltaTerm j p τ (fun n => if Even n then Sum.inr (fr n) else Sum.inl (fr n)) 1 Q =
      Real.log p * (((N : ℝ) - 2 * j) * p / ((p : ℝ) ^ 2 - 1)) * degFl Q := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set r : ℝ := (p : ℝ)⁻¹ with hr
  have h0 : (0 : ℝ) ≤ r := by positivity
  have h1 : r < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have h2 : r ^ 2 < 1 := by nlinarith
  have hg := hasSum_geometric_of_lt_one (sq_nonneg r) h2
  have hs : HasSum (fun n : ℕ => ((p : ℝ) ^ 1)⁻¹ ^ (n + 1) *
      degFl ((pLie j (1 - 1) (if Even n then Sum.inr (fr n) else Sum.inl (fr n)) : RP Ψ N) * Q))
      ((1 - r ^ 2)⁻¹ * (r * (((N : ℝ) - j) * degFl Q)) + (1 - r ^ 2)⁻¹ * (r ^ 2 * (j * degFl Q))) := by
    apply HasSum.even_add_odd
    · refine Eq.mp (congrArg (fun F => HasSum F _) (funext fun k => Eq.symm ?_)) (hg.mul_right (r * (((N : ℝ) - j) * degFl Q)))
      beta_reduce
      rw [if_pos (even_two_mul k), Nat.sub_self, pLie_inr_zero hj, degFl_C_mul, pow_one, ← hr]
      ring
    · refine Eq.mp (congrArg (fun F => HasSum F _) (funext fun k => Eq.symm ?_)) (hg.mul_right (r ^ 2 * (j * degFl Q)))
      beta_reduce
      rw [if_neg (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k)), Nat.sub_self]
      simp only [pLie]
      rw [pkLow_zero hj, degFl_C_mul, pow_one, ← hr]
      ring
  unfold deltaTerm
  rw [hs.tsum_eq, Nat.sub_self, pkLow_zero hj, degFl_C_mul]
  have a1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have a2 : (p : ℝ) ≠ 0 := by linarith
  have a3 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have : 1 - r ^ 2 = ((p : ℝ) ^ 2 - 1) / p ^ 2 := by rw [hr]; field_simp
  rw [this, hr]; field_simp; ring
end GlobalTheory.CompanionTheory.Ar.Top.Model
