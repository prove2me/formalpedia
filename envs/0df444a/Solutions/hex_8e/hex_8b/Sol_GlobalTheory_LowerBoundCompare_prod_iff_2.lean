-- Prove2me | solution 2 for GlobalTheory.LowerBoundCompare.prod_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:31.577486+00:00
-- url     : https://prove2.me/submissions/847d5b8e-9e72-4d5a-a6ad-0f6034c5f2a3

import Mathlib
import Definitions.hex_c4.hex_32.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHLAM
import Definitions.hex_a3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FrameNormRestrictedDensity
import Definitions.hex_63.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConjCmHostRootNeSelf
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Theorems.hex_2d.hex_42.Thm_GlobalTheory_LowerBoundCompare_eq_wsmul_iff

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
open GlobalTheory GlobalTheory.LowerBoundCompare
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 GlobalTheory.IndefiniteRowSideFullHecke.FrameNormRestrictedDensity
variable {D : D7} {T : Core D}
namespace GlobalTheory.LowerBoundCompare
theorem _root_.solution (h : LawsCore T) (j : ℕ) (ka wL : WeightFamilies.Wt D j) {N : ℕ} (w : Fin (N + 1) → T.R j) (n : ℕ)
    (hka : wtZ (wtA ka) ka.n = n • wtZ (wtA wL) wL.n) :
    ProdInLat h j ka w n ↔ ProdInLattice h j wL w n := by
  obtain rfl := (eq_wsmul_iff h ka wL n).1 hka
  exact Iff.rfl
end GlobalTheory.LowerBoundCompare
