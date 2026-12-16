-- Prove2me | solution 1 for GlobalTheory.ShFam.MetLaws.conj_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:40:07.285378+00:00
-- url     : https://prove2.me/submissions/a336aadf-e8d1-4f41-821a-1a27b444457e

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramTransformOfCoordinateChangeStatement
import Definitions.hex_84.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GramInvariantUnderGroupActionStatement
import Definitions.hex_52.hex_b6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PairUnfoldPfA
import Definitions.hex_84.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricPullbackGramAndInvariance
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.MetLaws
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.UG
namespace GlobalTheory.ShFam.MetLaws
theorem _root_.solution {n : Type} [Fintype n] [DecidableEq n] {T A B : Matrix n n ℂ} (hT : IsUnit T.det)
    (h : Tᴴ * A * T = Tᴴ * B * T) : A = B := by
  have hT' : IsUnit Tᴴ.det := by rw [det_conjTranspose]; exact hT.star
  have e : ∀ M : Matrix n n ℂ, M = (Tᴴ)⁻¹ * (Tᴴ * M * T * T⁻¹) := fun M => by
    rw [mul_nonsing_inv_cancel_right _ _ hT, nonsing_inv_mul_cancel_left _ _ hT']
  rw [e A, e B, h]
end GlobalTheory.ShFam.MetLaws
