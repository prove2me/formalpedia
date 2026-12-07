-- Prove2me | solution 1 for GlobalTheory.T.universal_torsion_rational_symplectic_invariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:50:02.021807+00:00
-- url     : https://prove2.me/submissions/f8e26c1d-a09e-4920-8e38-ecad1c63214d

import Mathlib
import Definitions.hex_eb.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneChainDescentFirst
import Mathlib
import Definitions.hex_9b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsTateZero
import Definitions.hex_51.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneChainDescentFirstStatement
import Theorems.hex_11.hex_e0.Thm_GlobalTheory_RatInv_univTorsion_ratInv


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BismutKoehlerTorsion → Naturality → ∀ (g : ℕ) (γ : GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe.Sp g), (∀ i l, ∃ r : ℚ, γ.mat i l = r) → ∀ s ∈ siegel g, actB γ s ∈ siegel g ∧ ∀ (v : symMat g) (T : Ext (1 + 1)), IsUnivTorsion g (actB γ s) (fderiv ℂ (actB γ) s v) T → IsUnivTorsion g s v T := by
  first | exact @GlobalTheory.RatInv.univTorsion_ratInv | exact GlobalTheory.RatInv.univTorsion_ratInv | (intros; apply GlobalTheory.RatInv.univTorsion_ratInv <;> assumption)
end _root_.GlobalTheory.T
