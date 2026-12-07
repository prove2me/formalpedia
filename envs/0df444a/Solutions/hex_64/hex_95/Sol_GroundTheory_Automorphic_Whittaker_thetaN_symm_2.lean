-- Prove2me | solution 2 for GroundTheory.Automorphic.Whittaker.thetaN_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:27:43.503847+00:00
-- url     : https://prove2.me/submissions/df3de8ff-a6b0-4dbd-a046-574fccfd45b4

import Mathlib
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_5e.hex_ed.Def_GroundTheory_AutomorphicForms_Iwasawa
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_8f.hex_e4.Def_GroundTheory_AutomorphicForms_LocallyProfinite
import Definitions.hex_d7.hex_d1.Def_GroundTheory_AutomorphicForms_MeasuresModulus
import Definitions.hex_70.hex_4e.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_NormZpow
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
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
theorem solution : (thetaN : Iwasawa.unipotent F n ≃* Iwasawa.unipotent F n).symm = thetaN := by 
  first | rfl | exact Eq.symm (by rfl) | (ext; simp) | simp | simp_all | ring | tauto
