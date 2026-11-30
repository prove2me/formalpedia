-- Prove2me | solution 1 for LateralTheory.E.LocFormPf.S_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:56:41.951761+00:00
-- url     : https://prove2.me/submissions/25c76f98-ac07-4cbf-9f90-9cbe40c7b78f

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
import Theorems.hex_2d.hex_27.Thm_LateralTheory_E_LocFormPf_sec_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf
namespace LateralTheory.E.LocFormPf
theorem _root_.solution (q : ℕ) (i : ℤ) (V : Scheme.{0}) (f g : Prim q Γ(V, ⊤) →₀ ULift.{1} (ZMod q)) :
    S q i V (f + g) = S q i V f + S q i V g :=
  sec_add q i V (Submodule.Quotient.mk f) (Submodule.Quotient.mk g)
end LateralTheory.E.LocFormPf
