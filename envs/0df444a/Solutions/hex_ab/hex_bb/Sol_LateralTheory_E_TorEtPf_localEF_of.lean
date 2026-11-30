-- Prove2me | solution 1 for LateralTheory.E.TorEtPf.localEF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:08:06.917337+00:00
-- url     : https://prove2.me/submissions/67de034a-9e8f-4aaa-a3b9-016820c8db34

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Theorems.hex_1c.hex_01.Thm_LateralTheory_E_TorEtPf_away_prop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory.E.t_E1Cut LateralTheory.E.LCSplitPf
open LateralTheory LateralTheory.E LateralTheory.E.TorEtPf
namespace LateralTheory.E.TorEtPf
theorem _root_.solution : LocalEF := by
  intro S C ι _ _ _ _ _ f g hfg ⟨ef⟩ ⟨eg⟩
  have key : ∀ (P : ∀ {R S : Type} [CommRing R] [CommRing S], (R →+* S) → Prop), RingHom.RespectsIso @P →
      RingHom.OfLocalizationSpan @P →
      (∀ h : S, P (algebraMap (Localization.Away h) (ι → Localization.Away h))) → P (algebraMap S C) := by
    intro P hP hL hb
    apply hL (algebraMap S C) {f, g} hfg
    rintro ⟨r, hr⟩
    rcases hr with rfl | rfl
    · exact away_prop P hP S C ι _ ef (hb _)
    · exact away_prop P hP S C ι _ eg (hb _)
  refine ⟨?_, ?_⟩
  · rw [← RingHom.etale_algebraMap]
    exact key _ RingHom.Etale.respectsIso RingHom.Etale.ofLocalizationSpan
      (fun h => RingHom.etale_algebraMap.mpr inferInstance)
  · rw [← RingHom.finite_algebraMap]
    exact key _ RingHom.finite_respectsIso RingHom.finite_ofLocalizationSpan
      (fun h => RingHom.finite_algebraMap.mpr inferInstance)
end LateralTheory.E.TorEtPf
