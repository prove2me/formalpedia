-- Prove2me | solution 2 for Formalism.L2.G.castGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:41:05.240703+00:00
-- url     : https://prove2.me/submissions/796b2471-61b0-45b9-b90f-b87aca8ce8e9

import Definitions.hex_fc.hex_2f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_HostPlacesWeight
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_37.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_CastGLApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.G Formalism.UG NumberField IsDedekindDomain
open scoped TensorProduct
theorem solution {a b : ℕ} (h : a = b) (R : Type) [CommRing R] (g : GL (Fin a) R) (x y : Fin b) :
    (castGL h R g : Matrix (Fin b) (Fin b) R) x y = (g : Matrix (Fin a) (Fin a) R) (Fin.cast h.symm x) (Fin.cast h.symm y) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
