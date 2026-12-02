-- Prove2me | solution 1 for LateralTheory.KummerTheory.HomKillPf.hom_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:15:14.110863+00:00
-- url     : https://prove2.me/submissions/263f63be-92dc-4a45-b91e-e917b612bf52

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_40.hex_0d.Def_Development_EtaleCohomology_KummerTheory_HomKillPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.HomKillPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ] {S : Scheme.{0}}
namespace LateralTheory.KummerTheory.HomKillPf
theorem _root_.solution {F G : SlShv Λ S} (f : F ⟶ G)
    (h : ∀ (U : Over S) (x : F.obj.obj (op U)), (f.hom.app (op U)).hom x = 0) : f = 0 := by
  apply Sheaf.hom_ext
  ext U x
  exact h U.unop x
end LateralTheory.KummerTheory.HomKillPf
