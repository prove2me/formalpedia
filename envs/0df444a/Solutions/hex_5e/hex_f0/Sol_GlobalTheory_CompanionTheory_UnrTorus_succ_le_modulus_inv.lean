-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnrTorus.succ_le_modulus_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:04.416229+00:00
-- url     : https://prove2.me/submissions/4bccbb53-cfac-42df-afe5-5605c234b20f

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_ee.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdelicNormVecMulLeMul
import Definitions.hex_47.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FactorizationPureIntegrand
import Definitions.hex_fa.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWhittakerBoundHypothesis
import Definitions.hex_eb.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerContinuity
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_c1.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalBoundNumberField
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsStdInvAndTrivialAndNontrivial
import Definitions.hex_b5.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedWhittakerDiagonalBound
import Theorems.hex_c2.hex_c6.Thm_GlobalTheory_CompanionTheory_UnrTorus_modulus_eq_zpow
import Theorems.hex_95.hex_79.Thm_GroundTheory_LocalField_one_lt_residueCard


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Global.AdicLiesOver
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnrTorus
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.UnrTorus
theorem _root_.solution {x : F} (hx : x ≠ 0) {n : ℕ} (hn : ord x = n) :
    (n : ℝ) + 1 ≤ (modulus x : ℝ)⁻¹ := by
  have hq : (2 : ℝ) ≤ (residueCard F : ℝ) := by
    exact_mod_cast (one_lt_residueCard (K := F))
  rw [modulus_eq_zpow hx, hn, zpow_neg, inv_inv, zpow_natCast]
  calc (n : ℝ) + 1 ≤ 2 ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
    _ ≤ (residueCard F : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hq n
end GlobalTheory.CompanionTheory.UnrTorus
