-- Prove2me | solution 1 for Auto.aux_caseOne_orthogonal_decay_swap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:12:06.945262+00:00
-- url     : https://prove2.me/submissions/ae499817-ab4e-4067-ae76-0b7f8566a7ab

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_bd.hex_d2.Thm_Auto_aux_caseOne_orthogonal_decay
public import Theorems.hex_2a.hex_60.Thm_Auto_aux_scaledBracketBumpReal_neg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (x y lam t : ℝ)
    (hlam : 0 < lam) (ht : 0 < t) :
    scaledBracketBumpReal (3 / 2 : ℝ) lam x *
      scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2) ≤
      8 *
        (scaledBracketBumpReal (3 / 2 : ℝ) lam x *
            scaledBracketBumpReal (3 / 2 : ℝ) t y +
          scaledBracketBumpReal (3 / 2 : ℝ) lam ((x + y) / Real.sqrt 2) *
            scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2)) := by
  have h := aux_caseOne_orthogonal_decay y x lam t hlam ht
  have hneg : scaledBracketBumpReal (3 / 2 : ℝ) t ((x - y) / Real.sqrt 2) =
      scaledBracketBumpReal (3 / 2 : ℝ) t ((-x + y) / Real.sqrt 2) := by
    rw [show (x - y) / Real.sqrt 2 = -((-x + y) / Real.sqrt 2) by ring,
      aux_scaledBracketBumpReal_neg]
  rw [show -y + x = x - y by ring, hneg] at h
  simpa [add_comm] using h
end Auto
