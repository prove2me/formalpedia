-- Prove2me | solution 1 for GlobalTheory.IndEtaleLoc.isIndEtale_of_isLocalization
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:08:48.794819+00:00
-- url     : https://prove2.me/submissions/1201a1bf-2209-4e26-94fb-2a0088dd01f7

import Mathlib
import Definitions.hex_60.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ProjectiveSpaceOverSpec
import Definitions.hex_e7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfIsLocalization

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits
noncomputable section
open GlobalTheory GlobalTheory.IndEtaleLoc
namespace GlobalTheory.IndEtaleLoc
theorem _root_.solution : ∀ (R S S' : Type) [CommRing R] [CommRing S] [CommRing S']
    [Algebra R S] [Algebra S S'] [Algebra R S'] [IsScalarTower R S S'] (M : Submonoid S)
    [IsLocalization M S'], GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R S) →
      GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveSpaceOverSpec.IsIndEtale (algebraMap R S') := by
  intro R S S' _ _ _ _ _ _ _ M _ h
  obtain ⟨J, _, _, D, t, s, hs, hst⟩ := h
  refine ⟨Idx D s M, inferInstance, inferInstance, diag D s M, fromBase t, toLoc S',
    isColimitToLoc S' hs, fun a => ⟨?_, ?_⟩⟩
  · show RingHom.Etale ((algebraMap (D.obj a.j) (Localization.Away a.e)).comp (t.app a.j).hom)
    exact RingHom.Etale.stableUnderComposition _ _ (hst a.j).1
      (RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway a.e))
  · ext x
    have h := congr(($((hst a.j).2)).hom x)
    change (s.app a.j).hom ((t.app a.j).hom x) = algebraMap R S x at h
    change leg S' a (algebraMap _ (Localization.Away a.e) ((t.app a.j).hom x)) = algebraMap R S' x
    rw [leg_algebraMap]
    change algebraMap S S' ((s.app a.j).hom ((t.app a.j).hom x)) = _
    rw [h, ← IsScalarTower.algebraMap_apply]
end GlobalTheory.IndEtaleLoc
