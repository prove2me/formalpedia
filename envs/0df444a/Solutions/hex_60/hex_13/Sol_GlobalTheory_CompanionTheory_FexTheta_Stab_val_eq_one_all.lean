-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FexTheta.Stab.val_eq_one_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:41:52.186785+00:00
-- url     : https://prove2.me/submissions/780e6539-2717-4ce2-83d2-2e76c4bf27c8

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_70.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedThetaValueIndicator
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_3c.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteNormOneUnitsTrivialValuation
import Theorems.hex_fc.hex_75.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_val_eq_one
import Theorems.hex_1c.hex_ca.Thm_GlobalTheory_CompanionTheory_FexTheta_Stab_support_finite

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
variable {c : HeckeCharacter K} {v : Pl}
namespace GlobalTheory.CompanionTheory.FexTheta.Stab
theorem _root_.solution (h2 : Module.finrank ℚ K = 2) (M : ∀ v : Pl, LM c v) (hok : ∀ v, (M v).ok) (κ : Kˣ)
    (hN : Algebra.norm ℚ (κ : K) = 1) (h0 : vK M κ = 0) (w : PlK K) : w.valuation K (κ : K) = 1 := by
  let v : Pl := ⟨w.asIdeal.under (𝓞 ℚ), inferInstance, Ideal.under_ne_bot _ w.ne_bot⟩
  have hw : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  refine val_eq_one h2 (M v) (hok v) κ hN ?_ w hw
  have h := DFunLike.congr_fun h0 v
  rw [vK, dif_pos (support_finite h2 M hok κ)] at h
  exact h
end GlobalTheory.CompanionTheory.FexTheta.Stab
