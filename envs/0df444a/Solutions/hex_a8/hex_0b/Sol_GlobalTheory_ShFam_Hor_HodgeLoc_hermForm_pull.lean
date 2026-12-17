-- Prove2me | solution 1 for GlobalTheory.ShFam.Hor.HodgeLoc.hermForm_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:13:20.94014+00:00
-- url     : https://prove2.me/submissions/72cda8b5-4ff6-4501-9b2d-b08101dcfe10

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsExponentialChartAtPointStatement
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstantPeriodMarkingUniversalCover
import Definitions.hex_e5.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannFormFramePoint
import Definitions.hex_75.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrPtPtFOfEigFrame
import Definitions.hex_87.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogChartLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open scoped Topology ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.HodgeLoc
open GlobalTheory.ArcQ
namespace GlobalTheory.ShFam.Hor.HodgeLoc
theorem _root_.solution {g g' : ℕ} (M : Matrix (Fin g') (Fin g) ℂ) (Hm : Matrix (Fin g') (Fin g') ℂ) (z w : Fin g → ℂ) :
    hermForm (Mᵀ * Hm * Mᵀᴴ) z w = hermForm Hm (M *ᵥ z) (M *ᵥ w) := by
  have : Mᵀᴴ *ᵥ (star w) = star (M *ᵥ w) := by
    rw [Matrix.star_mulVec, ← Matrix.mulVec_transpose]
    rfl
  rw [hermForm, hermForm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, this, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
end GlobalTheory.ShFam.Hor.HodgeLoc
