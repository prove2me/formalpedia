-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnrTorus.mem_integers_iff_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:31:20.545534+00:00
-- url     : https://prove2.me/submissions/c90529ad-44d1-496e-b9ef-302475c1e0e0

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
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_47.hex_df.Thm_GroundTheory_LocalField_coe_valBall_zero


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
theorem _root_.solution {x : F} (hx : x ≠ 0) : x ∈ 𝒪[F] ↔ 0 ≤ ord x := by
  have hset : ({x : F | x ∈ 𝒪[F]} : Set F) = (valBall F 0 : Set F) := by
    rw [coe_valBall_zero]; rfl
  have h0 := mem_valBall_iff_le_ord (K := F) (n := 0) hx
  rw [← h0]
  exact Set.ext_iff.1 hset x
end GlobalTheory.CompanionTheory.UnrTorus
