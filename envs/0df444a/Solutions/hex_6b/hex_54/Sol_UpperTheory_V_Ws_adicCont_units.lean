-- Prove2me | solution 1 for UpperTheory.V.Ws.adicCont_units
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:11.919312+00:00
-- url     : https://prove2.me/submissions/66748be6-8ece-4de8-b6e5-93afadb39441

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_e6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom



set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution {G R : Type} [TopologicalSpace G] [CommRing R] (m : Ideal R) (f : G → Rˣ) :
    AdicCont m (fun g => ((f g : Rˣ) : R)) ↔
      ∀ N, IsLocallyConstant fun g => Units.map (Ideal.Quotient.mk (m ^ N) : R →* R ⧸ m ^ N) (f g) := by
  unfold AdicCont
  refine forall_congr' fun N => ⟨fun h => ?_, fun h => ?_⟩
  · refine IsLocallyConstant.desc _ Units.val ?_ fun a b hab => Units.ext hab
    convert h using 1
    ext g
    simp
  · convert h.comp Units.val using 1
    ext g
    simp
end UpperTheory.V.Ws
