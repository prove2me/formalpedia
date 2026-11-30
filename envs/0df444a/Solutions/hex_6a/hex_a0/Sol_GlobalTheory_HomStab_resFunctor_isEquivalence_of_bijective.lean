-- Prove2me | solution 1 for GlobalTheory.HomStab.resFunctor_isEquivalence_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:34:49.933132+00:00
-- url     : https://prove2.me/submissions/9db11e6e-097f-458e-b08a-aaa975c9805e

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_3c.hex_83.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ProjectiveResFreeRepOfInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open GlobalTheory GlobalTheory.HomStab
namespace GlobalTheory.HomStab
theorem _root_.solution {k G H : Type} [CommRing k] [Group G] [Group H]
    (ψ : H →* G) (hψ : Function.Bijective ψ) : (Rep.resFunctor (k := k) ψ).IsEquivalence := by
  let e : H ≃* G := MulEquiv.ofBijective ψ hψ
  haveI : (Rep.resFunctor (k := k) ψ).Full := Rep.full_res ψ hψ.2
  haveI : (Rep.resFunctor (k := k) ψ).EssSurj := ⟨fun N => ⟨Rep.of (N.ρ.comp e.symm.toMonoidHom),
    ⟨Rep.mkIso (.mk (LinearEquiv.refl k N.V) fun h => by
      ext x
      change N.ρ (e.symm (ψ h)) x = N.ρ h x
      have : e.symm (ψ h) = h := e.symm_apply_apply h
      rw [this])⟩⟩⟩
  exact { }
end GlobalTheory.HomStab
