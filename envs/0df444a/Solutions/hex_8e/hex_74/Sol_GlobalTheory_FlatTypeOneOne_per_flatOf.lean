-- Prove2me | solution 1 for GlobalTheory.FlatTypeOneOne.per_flatOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:09.825861+00:00
-- url     : https://prove2.me/submissions/15e3ca90-eccd-41dc-814e-e259dd08e683

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
import Theorems.hex_e7.hex_a1.Thm_GlobalTheory_FlatTypeOneOne_per_re
import Theorems.hex_06.hex_e5.Thm_GlobalTheory_FlatTypeOneOne_per_im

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
open GlobalTheory GlobalTheory.FlatTypeOneOne
namespace GlobalTheory.FlatTypeOneOne
theorem _root_.solution {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : GlobalTheory.IsSiegel τ)
    (z : Fin g → ℂ) : per τ (flatOf τ z) = z := by
  have hu : IsUnit (τ.map Complex.im).det := hτ.2.det_pos.ne'.isUnit
  have hY : (τ.map Complex.im)⁻¹ * τ.map Complex.im = 1 := Matrix.nonsing_inv_mul _ hu
  have hr := per_re τ (flatOf τ z)
  have hi := per_im τ (flatOf τ z)
  simp only [flatOf, Sum.elim_inl, Sum.elim_inr, add_sub_cancel, Matrix.vecMul_vecMul, hY,
    Matrix.vecMul_one] at hr hi ⊢
  funext j
  exact Complex.ext (congrFun hr j) (congrFun hi j)
end GlobalTheory.FlatTypeOneOne
