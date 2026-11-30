-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.freeK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:39:40.504452+00:00
-- url     : https://prove2.me/submissions/f605f839-e3ea-4869-b498-20ca96faf0e4

import Definitions.hex_a0.hex_15.Def_Formalism_WachLatticeTwists_HodgeTateChains_FrobeniusPowerCongruence
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
import Definitions.hex_c5.hex_42.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FiltPow
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Theorems.hex_88.hex_26.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_tf_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatFreeK := by
  intro ℓ _ H1K H1m H0m H0KQ H0mQ H1mQ _ _ _ _ _ _ _ _ _ _ _ _ res cup a0 a1 r0 cupQ al hc hinj htf hF y z hyz
  obtain ⟨zm, t, hz⟩ := hF (res y)
  refine ⟨zm, ?_⟩
  have h1 := congrArg a1 hz
  rw [map_smul, map_sub, map_smul, hyz, hc, map_zero, ← map_smul, ← map_sub] at h1
  have h2 := tf_pow htf t _ h1
  have h3 : ((ℓ : ℤ_[ℓ]) ^ al) • r0 z - a0 zm = 0 := hinj (by rw [h2, map_zero])
  exact (sub_eq_zero.1 h3).symm
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
