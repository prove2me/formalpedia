-- Prove2me | solution 1 for GlobalTheory.UnivTorsion.isDatum_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:34:51.748044+00:00
-- url     : https://prove2.me/submissions/d41cbcf8-90e8-48d9-9db9-5998e8202b3b

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_17.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlat
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
import Definitions.hex_3c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidity
import Definitions.hex_b6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlat
import Definitions.hex_ca.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalTorsionHermitianFunction
import Theorems.hex_a3.hex_ab.Thm_GlobalTheory_UnivTorsion_isLat_stdLat
import Theorems.hex_cb.hex_e6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SiegelReframe_theta_factor
import Theorems.hex_e1.hex_cd.Thm_GlobalTheory_SiegelOpen_isPeriodMap_tauU_and_simplyConnected
import Theorems.hex_b1.hex_b7.Thm_GlobalTheory_ThetaMet_isMetric_chernIsFlat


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
open GlobalTheory.TorsionForm (IsDatum IsTorsionForm Ext)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (riem transl translPullFactor IsFactor thetaExp IsLat IsPeriodMap)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnivTorsion
namespace GlobalTheory.UnivTorsion
theorem _root_.solution (g : ℕ) :
    IsDatum (siegel g) tauU (stdLat g) (thJ g) (thH g) ∧ ChernIsFlat (siegel g) tauU (thH g) := by
  have hτ := (GlobalTheory.SiegelOpen.isPeriodMap_tauU_and_simplyConnected g).1
  obtain ⟨hm, hc⟩ := GlobalTheory.ThetaMet.isMetric_chernIsFlat hτ
  exact ⟨⟨hτ, isLat_stdLat g, (GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.theta_factor hτ).1, hm⟩, hc⟩
end GlobalTheory.UnivTorsion
