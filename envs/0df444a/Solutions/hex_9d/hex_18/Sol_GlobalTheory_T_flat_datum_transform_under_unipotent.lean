-- Prove2me | solution 1 for GlobalTheory.T.flat_datum_transform_under_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T19:35:37.728479+00:00
-- url     : https://prove2.me/submissions/427b2103-7ff0-465f-9847-ef2cf2eeab54

import Mathlib
import Definitions.hex_d8.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumTransformUnderUnipotent
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_c3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionPreservesFlatForm
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
import Definitions.hex_fc.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcCompHolomorphic
import Definitions.hex_db.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteQuotientOfIsLatLe
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_cc.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDatumTransformUnderUnipotentStatement
import Theorems.hex_85.hex_12.Thm_GlobalTheory_SympDatum_datum_actU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g) (M : Submodule ℤ (Fl g)), IsLat M → latAct M γ ≤ stdLat g → ∀ (j : Fl g → Pt (symMat g) g → ℂ) (m : Pt (symMat g) g → ℝ), IsDatum (siegel g) tauU (stdLat g) j m → ChernIsFlat (siegel g) tauU m → IsDatum (siegel g) tauU M (fun l P => j (l ᵥ* (γ⁻¹).mat) (actU γ P)) (fun P => m (actU γ P)) ∧ ChernIsFlat (siegel g) tauU (fun P => m (actU γ P)) := by
  first | exact @GlobalTheory.SympDatum.datum_actU | exact GlobalTheory.SympDatum.datum_actU | (intros; apply GlobalTheory.SympDatum.datum_actU <;> assumption)
end _root_.GlobalTheory.T
