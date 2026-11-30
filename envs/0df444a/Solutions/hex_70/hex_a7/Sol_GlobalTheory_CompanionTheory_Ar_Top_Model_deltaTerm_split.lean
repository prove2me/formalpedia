-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.Model.deltaTerm_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:57:19.313731+00:00
-- url     : https://prove2.me/submissions/15b41f05-e465-4777-b4b9-2bb1590f5391

import Mathlib
import Definitions.hex_52.hex_7f.Def_Formalism_DegreeFormula_FlagDegFormula
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_3c.hex_a3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_CompactGapsGE
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Theorems.hex_ae.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_degFl_C_mul
import Theorems.hex_cd.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_Top_Model_pkLow_zero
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
    deltaTerm j p τ (fun n => Sum.inl (fr n)) 1 Q = 0 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := by positivity
  have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  simp only [deltaTerm, pLie, Nat.sub_self, pkLow_zero hj, degFl_C_mul, pow_one, pow_succ, pow_zero, one_mul]
  rw [tsum_mul_right, tsum_mul_right, tsum_geometric_of_lt_one h0 h1]
  have : (p : ℝ) - 1 ≠ 0 := by linarith
  have : (p : ℝ) ≠ 0 := by linarith
  have : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / p := by field_simp
  rw [this]; field_simp; ring
end GlobalTheory.CompanionTheory.Ar.Top.Model
