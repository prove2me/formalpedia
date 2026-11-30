-- Prove2me | solution 1 for GlobalTheory.ConjRep.map_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:07:06.675176+00:00
-- url     : https://prove2.me/submissions/b9f32dd4-de76-4514-b2fb-545a886ce25e

import Mathlib
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_6c.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SemilinearEquivPreservesProperties
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory GlobalTheory.ConjRep
variable {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {ρ' : Representation ℂ G W}
namespace GlobalTheory.ConjRep
theorem _root_.solution (e : V ≃ₛₗ[starRingEnd ℂ] W) (he : ∀ g x, e (ρ g x) = ρ' g (e x)) (U : Subgroup G) :
    (fixed ρ U).map (e : V →ₛₗ[starRingEnd ℂ] W) = fixed ρ' U := by
  ext w
  obtain ⟨v, rfl⟩ := e.surjective w
  constructor
  · rintro ⟨x, hx, hxe⟩
    have hxe' : e x = e v := hxe
    rw [← hxe', GlobalTheory.LGrp.mem_fixed]
    intro k hk
    rw [← he, GlobalTheory.LGrp.mem_fixed.1 hx k hk]
  · intro h
    refine ⟨v, GlobalTheory.LGrp.mem_fixed.2 fun k hk => e.injective ?_, rfl⟩
    rw [he, GlobalTheory.LGrp.mem_fixed.1 h k hk]
end GlobalTheory.ConjRep
