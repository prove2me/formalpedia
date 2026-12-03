-- Prove2me | solution 1 for Formalism.L2.Herm.heq_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:27.807885+00:00
-- url     : https://prove2.me/submissions/00ada3d1-f2dc-44d6-9780-8210bbf7da52

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_e0.hex_26.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQC
import Definitions.hex_d0.hex_b1.Def_Formalism_LocalToGlobal_HermitianColumns_TiedQCJoint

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
namespace Formalism.L2.Herm
theorem _root_.solution {R : Ranks} {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C C' : ColumnChain R ι hc} (h : C' = C) (j : ℕ)
    (f : C'.cls j → C'.Y j → ℂ) (g : C.cls j → C.Y j → ℂ) (hfg : HEq f g) (c : C.cls j) (y : C.Y j) :
    f (Equiv.cast (congrArg (fun C => C.cls j) h.symm) c) (Equiv.cast (congrArg (fun C => C.Y j) h.symm) y) = g c y := by
  subst h
  rw [eq_of_heq hfg]
  rfl
end Formalism.L2.Herm
