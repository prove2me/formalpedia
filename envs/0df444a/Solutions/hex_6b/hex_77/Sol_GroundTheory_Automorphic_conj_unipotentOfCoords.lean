-- Prove2me | solution 1 for GroundTheory.Automorphic.conj_unipotentOfCoords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:53:56.282723+00:00
-- url     : https://prove2.me/submissions/a82f2427-88a2-4471-9a02-fb2f366ed841

import Mathlib
import Definitions.hex_43.hex_55.Def_GroundTheory_AutomorphicForms_RealGroups
import Definitions.hex_56.hex_d8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StrictlyUpperRank
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Theorems.hex_93.hex_58.Thm_GroundTheory_Automorphic_coe_diagPosOf_inv
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Matrix Set
open scoped ComplexOrder NNReal
set_option linter.unusedSectionVars false
variable {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [LinearOrder n]
namespace GroundTheory.Automorphic
theorem _root_.solution (a : PosDiag n) (v : StrictUpperIndex n → 𝕜) :
    diagPosOf a * unipotentOfCoords v * (diagPosOf a)⁻¹ =
      unipotentOfCoords (fun p => ((a.1 p.1.1 / a.1 p.1.2 : ℝ) : 𝕜) * v p) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, coe_diagPosOf, coe_diagPosOf_inv, coe_unipotentOfCoords,
    coe_unipotentOfCoords]
  ext i j
  rw [mul_diagonal, diagonal_mul, Matrix.add_apply, Matrix.add_apply, one_apply, strictUpperMatrix_apply,
    strictUpperMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have h0 : (a.1 i : 𝕜) ≠ 0 := by exact_mod_cast (a.2 i).ne'
    simp [h0]
  · by_cases h : i < j
    · simp only [hij, h, if_false, dite_true, zero_add]
      push_cast
      ring
    · simp [hij, h]
end GroundTheory.Automorphic
