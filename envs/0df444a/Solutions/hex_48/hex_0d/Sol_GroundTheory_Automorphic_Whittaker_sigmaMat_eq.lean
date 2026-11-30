-- Prove2me | solution 1 for GroundTheory.Automorphic.Whittaker.sigmaMat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T00:02:07.795787+00:00
-- url     : https://prove2.me/submissions/f88de438-9048-4bfc-a3cd-2f5395fefb57

import Mathlib
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_70.hex_4e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_NormZpow
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Theorems.hex_16.hex_61.Thm_GroundTheory_Automorphic_mul_permGL_apply
import Theorems.hex_11.hex_9e.Thm_GroundTheory_Automorphic_permGL_mul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Whittaker
open Matrix DoubleCoset
variable {F : Type*} [Field F] {n : ℕ}
variable (ψ₀ : AddChar F ℂ)
namespace GroundTheory.Automorphic.Whittaker
theorem _root_.solution (M : Matrix (Fin n) (Fin n) F) :
    sigmaMat M = ((permGL F (Fin.revPerm (n := n)) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) * Mᵀ *
      ((permGL F (Fin.revPerm (n := n)) : GL (Fin n) F) : Matrix (Fin n) (Fin n) F) := by
  ext i j
  rw [mul_permGL_apply, permGL_mul_apply, Matrix.transpose_apply, sigmaMat_apply]
  congr 1
end GroundTheory.Automorphic.Whittaker
