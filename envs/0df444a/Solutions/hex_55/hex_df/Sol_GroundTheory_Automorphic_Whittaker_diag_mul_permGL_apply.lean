-- Prove2me | solution 1 for GroundTheory.Automorphic.Whittaker.diag_mul_permGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T17:51:16.905242+00:00
-- url     : https://prove2.me/submissions/157e1d31-4818-4089-869c-8e268e9a8b9b

import Mathlib
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_70.hex_4e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_NormZpow
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_d0.hex_61.Thm_GroundTheory_Automorphic_permGL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk



set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Matrix DoubleCoset
variable {F : Type*} [Field F] {n : ℕ}
variable (ψ₀ : AddChar F ℂ)
namespace GroundTheory.Automorphic.Whittaker
theorem _root_.solution (t : Fin n → Fˣ) (w : Equiv.Perm (Fin n)) (r c : Fin n) :
    ((Iwasawa.diagGL F n t * permGL F w : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) r c =
      if r = w c then (t r : F) else 0 := by
  rw [Units.val_mul, Iwasawa.coe_diagGL, Matrix.diagonal_mul, permGL_apply]
  split_ifs <;> simp
end GroundTheory.Automorphic.Whittaker
