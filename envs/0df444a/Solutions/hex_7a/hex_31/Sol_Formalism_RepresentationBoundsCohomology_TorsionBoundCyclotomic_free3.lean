-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.free3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:32:27.596087+00:00
-- url     : https://prove2.me/submissions/dd908f44-3c1f-43a3-8ce2-2db5557910b1

import Definitions.hex_8c.hex_59.Def_Formalism_WachLatticeTwists_HodgeTateChains_XiAdicFiltrationData
import Definitions.hex_ca.hex_79.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Imports
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill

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
theorem _root_.solution : StatFree3 := by
  intro ℓ _ N G HB T b La0 ⟨hI1, hI2⟩ hT4 hT3 htf hlog x
  obtain ⟨a, y, hay⟩ := (hI1 ((ℓ : ℤ_[ℓ]) • x)).1 (by rw [map_smul]; exact hT4 _)
  obtain ⟨y', hy'⟩ := hT3 y
  have h1 : T.infX ((ℓ : ℤ_[ℓ]) • y) = 0 := by
    have := (hI2 0 ((ℓ : ℤ_[ℓ]) • y)).2 ⟨⟨0, by simp⟩, y', hy'⟩
    rw [map_zero, zero_add] at this
    exact this
  have h2 : b (T.infX y) = 0 := htf _ (by rw [← map_smul, ← map_smul, h1, map_zero])
  have h3 : (ℓ : ℤ_[ℓ]) • b x = b (T.infm a) := by rw [← map_smul, hay, map_add, h2, add_zero]
  rw [add_comm, pow_succ, mul_smul, h3]
  exact hlog a
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
