-- Prove2me | solution 2 for Formalism.L2.Herm.FullTied.base_model_level_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:44:25.160739+00:00
-- url     : https://prove2.me/submissions/87ed902f-1f72-4add-8ef9-c7e382cc8a96

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem solution {D : D7} (X : FullTied D) : X.to0.lev0 = X.base.lev0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
