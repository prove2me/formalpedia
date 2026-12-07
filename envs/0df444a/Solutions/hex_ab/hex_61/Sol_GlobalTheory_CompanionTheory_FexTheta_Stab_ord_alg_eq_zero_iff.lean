-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.Stab.ord_alg_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:13.784018+00:00
-- url     : https://prove2.me/submissions/69ec3292-beb7-4458-b04a-82bdaddef270

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_3c.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuation
import Theorems.hex_dc.hex_7d.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_ord_eq_zero_iff
import Theorems.hex_0c.hex_8f.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_alg_ne_zero
import Theorems.hex_a2.hex_1f.Thm_GlobalTheory_CompanionTheory_GamEquiv_ord_eq_zero_iff
import Theorems.hex_3b.hex_24.Thm_GlobalTheory_CompanionTheory_IntCoord_val_alg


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
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FexTheta GlobalTheory.CompanionTheory.FexTheta.Stab
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.FexTheta.Stab
theorem _root_.solution (w : PlK K) (κ : Kˣ) :
    ord (algebraMap K (Kv K w) (κ : K)) = 0 ↔ w.valuation K (κ : K) = 1 := by
  rw [ord_eq_zero_iff w (alg_ne_zero w κ), GlobalTheory.CompanionTheory.IntCoord.val_alg]
end GlobalTheory.CompanionTheory.FexTheta.Stab
