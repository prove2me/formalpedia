-- Prove2me | solution 1 for ReciprocityTheory.MultiplicativeHeights.sdd_quad_self
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:15:51.401857+00:00
-- url     : https://prove2.me/submissions/6ea5d509-1441-4b7e-b73a-2450ac39e520

import Definitions.hex_cb.hex_a3.Def_ReciprocityTheory_SemistableReduction_SemiDegSt
import Definitions.hex_4d.hex_75.Def_ReciprocityTheory_SemistableReduction_SemiDegDA
import Theorems.hex_57.hex_47.Thm_ReciprocityTheory_MultiplicativeHeights_sdd_quad_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open Matrix NumberField
open scoped ComplexOrder MatrixOrder
namespace ReciprocityTheory.MultiplicativeHeights
theorem _root_.solution {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (hu : IsUnit B.det) (w : Fin n → ℂ) :
    star w ⬝ᵥ w = star (B⁻¹ *ᵥ w) ⬝ᵥ ((Bᴴ * B) *ᵥ (B⁻¹ *ᵥ w)) := by
  have hw : B *ᵥ (B⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hu, Matrix.one_mulVec]
  have e := sdd_quad_conj B 1 (B⁻¹ *ᵥ w)
  rw [Matrix.mul_one, hw, Matrix.one_mulVec] at e
  exact e.symm
end ReciprocityTheory.MultiplicativeHeights
