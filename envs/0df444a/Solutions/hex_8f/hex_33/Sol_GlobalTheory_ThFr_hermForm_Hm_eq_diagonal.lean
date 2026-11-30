-- Prove2me | solution 1 for GlobalTheory.ThFr.hermForm_Hm_eq_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:14:14.631962+00:00
-- url     : https://prove2.me/submissions/dd874895-3d51-46b8-b362-9653ece7a11f

import Mathlib
import Definitions.hex_46.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOrthogonality
import Definitions.hex_48.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_PolyDerivSmulLetter
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemIffConjugateNotMem
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_c4.hex_85.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnLeftInverse
import Definitions.hex_59.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_MajLactRmul
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Theorems.hex_1c.hex_e2.Thm_GlobalTheory_ThFr_hermForm_Hm_rmul
import Theorems.hex_dd.hex_04.Thm_GlobalTheory_ThFr_Hm_of_isOrtho
import Theorems.hex_1d.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_bOf_mem
import Theorems.hex_84.hex_34.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_ortho_bOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm omegaStd)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r) {g : ℕ}
variable {X}
variable (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
variable {bas}
variable (hs : IsSympl X bas) {x : Frame X.Ψ r} (hx : x ∈ X.dom)
include hs hx
namespace GlobalTheory.ThFr
theorem _root_.solution (z w : Fin g → ℂ) :
    hermForm (Hm X bas idx x) z w = hermForm (Matrix.diagonal fun i => (X.c (idx i).1 : ℂ))
      ((borMat X (FrameDegreeData.bOf X x)).submatrix idx idx *ᵥ z)
      ((borMat X (FrameDegreeData.bOf X x)).submatrix idx idx *ᵥ w) := by
  rw [← hermForm_Hm_rmul bas idx x (FrameDegreeData.bOf_mem X hx),
    Hm_of_isOrtho idx hs (FrameDegreeData.ortho_bOf X hx)]
end GlobalTheory.ThFr
