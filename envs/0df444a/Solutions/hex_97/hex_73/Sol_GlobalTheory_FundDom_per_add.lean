-- Prove2me | solution 1 for GlobalTheory.FundDom.per_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:53:57.110137+00:00
-- url     : https://prove2.me/submissions/d6e5d9be-cf9a-4ff9-a289-229cad9cd97c

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusFundamentalDomainCovers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FundDom
namespace GlobalTheory.FundDom
theorem _root_.solution {g : ℕ} (A : Matrix (Fin g) (Fin g) ℂ) (x y : Fl g) :
    per A (x + y) = per A x + per A y := by
  have h : (fun i => (((x + y) (Sum.inl i) : ℝ) : ℂ)) =
      (fun i => (x (Sum.inl i) : ℂ)) + fun i => (y (Sum.inl i) : ℂ) := by
    ext i; simp
  have h2 : (fun i => (((x + y) (Sum.inr i) : ℝ) : ℂ)) =
      (fun i => (x (Sum.inr i) : ℂ)) + fun i => (y (Sum.inr i) : ℂ) := by
    ext i; simp
  unfold per
  rw [h, h2, Matrix.add_vecMul]
  abel
end GlobalTheory.FundDom
