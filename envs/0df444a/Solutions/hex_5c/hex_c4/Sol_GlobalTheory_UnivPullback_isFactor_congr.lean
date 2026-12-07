-- Prove2me | solution 1 for GlobalTheory.UnivPullback.isFactor_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:33:41.643688+00:00
-- url     : https://prove2.me/submissions/63e411be-c929-42a3-ab4d-759d64f40e7f

import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionFormCongrOfEventuallyEqStatement
import Definitions.hex_1e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapRigidityStatement
import Definitions.hex_4f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMetricChernFlatStatement
import Definitions.hex_ca.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricTranslationPullbackFlatStatement
import Definitions.hex_23.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnectedStatement
import Definitions.hex_b7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFormUniversalFlatChern
import Theorems.hex_01.hex_48.Thm_GlobalTheory_UnivPullback_transl_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Set Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.ArInt GlobalTheory.TorsionForm GlobalTheory.ThetaRR
open GlobalTheory.LB (toMod)
open GlobalTheory.LieVB (omega)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt stdLat symMat tauU siegel symPart ChernIsFlat IsMetric InducesPolarisation cov)
open ReciprocityTheory.L2DbarEstimates (V)
open Filter Topology
open scoped ContDiff Real
open GlobalTheory GlobalTheory.UnivPullback
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {B : Set E} {τ τ' : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.UnivPullback
theorem _root_.solution {M : Submodule ℤ (Fl g)} {j : Fl g → Pt E g → ℂ} (h : IsFactor B τ M j)
    (hE : EqOn τ τ' B) : IsFactor B τ' M j :=
  ⟨h.1, fun l hl l' hl' P hP => by rw [← transl_congr hE l' hP]; exact h.2 l hl l' hl' P hP⟩
end GlobalTheory.UnivPullback
