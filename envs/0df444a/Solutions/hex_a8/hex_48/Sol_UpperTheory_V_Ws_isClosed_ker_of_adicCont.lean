-- Prove2me | solution 1 for UpperTheory.V.Ws.isClosed_ker_of_adicCont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:16:22.462868+00:00
-- url     : https://prove2.me/submissions/89649153-8337-4da5-ba3b-68420af084cf

import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_e6.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NnDefs
import Theorems.hex_37.hex_c8.Thm_UpperTheory_V_Ws_Pins_eq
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
theorem _root_.solution {G R : Type} [Group G] [TopologicalSpace G] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (ψ : G →* Rˣ) (hc : AdicCont (maximalIdeal R) fun g => ((ψ g : Rˣ) : R)) : IsClosed (ψ.ker : Set G) := by
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal R) Ideal.IsPrime.ne_top'
  have e : (ψ.ker : Set G) = ⋂ N, {g | Ideal.Quotient.mk (maximalIdeal R ^ N) ((ψ g : Rˣ) : R) =
      Ideal.Quotient.mk (maximalIdeal R ^ N) 1} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_iInter, Set.mem_setOf_eq, Ideal.Quotient.eq]
    constructor
    · intro h N
      simp [h]
    · intro h
      have hm : ((ψ g : Rˣ) : R) - 1 ∈ ⨅ N, maximalIdeal R ^ N := (Submodule.mem_iInf _).2 h
      rw [hK, Ideal.mem_bot, sub_eq_zero] at hm
      exact Units.ext hm
  rw [e]
  exact isClosed_iInter fun N => (hc N).isClosed_fiber _
end UpperTheory.V.Ws
