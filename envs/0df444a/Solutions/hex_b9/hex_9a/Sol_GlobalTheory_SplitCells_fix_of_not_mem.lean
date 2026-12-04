-- Prove2me | solution 1 for GlobalTheory.SplitCells.fix_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:47.47887+00:00
-- url     : https://prove2.me/submissions/1d0109d8-5fe5-41d9-ba3e-563ff2d8f7c4

import Mathlib
import Definitions.hex_30.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsCompletedStrictHens
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
import Theorems.hex_7e.hex_ea.Thm_GlobalTheory_SplitCells_pt_mem_field
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor
open MvPolynomial GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.SplitCells
variable {R : Type} [CommRing R] {N r : ℕ}
variable {Q : Matrix (Fin (N + 1)) (Fin (r + 1)) R} {Q' : Matrix (Fin (r + 1)) (Fin (N + 1)) R} (h : Q' * Q = 1)
include h
omit h
namespace GlobalTheory.SplitCells
theorem _root_.solution {K : Type} [Field K] (c : R →+* K) (w : Fin (N + 1) → K) (hw) (y : Sp K)
    (H : ∀ k, pt c w hw y ∉ Proj.basicOpen (grading R N) (lin (res Q Q' k))) :
    (Q.map c).mulVec ((Q'.map c).mulVec w) = w := by
  have : ((res Q Q').map c).mulVec w = 0 := funext fun k => by
    have := H k
    rwa [pt_mem_field, not_not] at this
  rw [res, Matrix.map_sub _ (map_sub c), Matrix.map_one _ (map_zero c) (map_one c), Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.map_mul, ← Matrix.mulVec_mulVec, sub_eq_zero] at this
  exact this.symm
end GlobalTheory.SplitCells
