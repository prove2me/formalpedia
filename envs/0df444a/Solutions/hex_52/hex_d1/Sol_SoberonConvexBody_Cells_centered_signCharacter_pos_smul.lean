-- Prove2me | solution 1 for SoberonConvexBody.Cells.centered_signCharacter_pos_smul
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:37.014801+00:00
-- url     : https://prove2.me/submissions/af593b4d-ffad-4ad4-9f0a-e98de82ff46e

import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set MeasureTheory
open scoped BigOperators
open SoberonConvexBody.Cells
theorem _root_.solution (q : Fin 4 -> E4)
    (I : Walsh4.Index) (r : Real) (hr : 0 < r) (x : E4) :
    signCharacter ⟨ q, fun _ => 0 ⟩ I (r • x) =
      signCharacter ⟨ q, fun _ => 0 ⟩ I x  := by
  unfold SoberonConvexBody.Cells.signCharacter
  congr 1
  funext i
  simp only [SoberonConvexBody.Cells.pattern]
  congr 1
  rw [real_inner_smul_left]
  simp only [not_lt]
  exact propext (mul_nonneg_iff_of_pos_left hr)

