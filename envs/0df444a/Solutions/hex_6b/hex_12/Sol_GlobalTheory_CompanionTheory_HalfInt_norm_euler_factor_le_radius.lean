-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfInt.norm_euler_factor_le_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:53.340194+00:00
-- url     : https://prove2.me/submissions/e5afc3d1-0483-4a04-b431-203c7bdcbf62

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_d3.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharpolyFactorCoeffZeroValuationEqProd
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_CompanionTheory_HalfInt_norm_X_le
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open scoped NumberTheorySymbols
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfInt
variable {M : ℕ}
namespace GlobalTheory.CompanionTheory.HalfInt
theorem _root_.solution (c : DirichletCharacter ℂ M) {p : ℕ} (hp : 3 ≤ p) {s : ℂ} (hs : s ∈ HP (1 / 4)) :
    ‖c (p : ZMod M) * (p : ℂ) ^ (-s)‖ ≤ r0 := by
  refine (norm_X_le c (by omega) s).trans ?_
  have hs' : (1 / 4 : ℝ) < s.re := hs
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (by omega : 1 ≤ p)
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp
  calc (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(1 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ ≤ r0 := Real.rpow_le_rpow_of_nonpos (by norm_num) hp3 (by norm_num)
end GlobalTheory.CompanionTheory.HalfInt
