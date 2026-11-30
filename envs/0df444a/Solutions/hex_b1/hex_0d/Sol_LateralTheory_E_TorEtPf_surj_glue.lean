-- Prove2me | solution 1 for LateralTheory.E.TorEtPf.surj_glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:03:13.740131+00:00
-- url     : https://prove2.me/submissions/f72f0314-6656-4bd2-aa7c-bd043b7b5757

import Definitions.hex_f1.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LCSplitPf
import Definitions.hex_ba.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_TorEtPf
import Theorems.hex_e0.hex_d6.Thm_LateralTheory_E_TorEtPf_surj_local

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
theorem _root_.solution (S C ι : Type) [CommRing S] [CommRing C] [Algebra S C] [Nonempty ι] (f g : S) (hfg : Ideal.span {f, g} = ⊤)
    (ef : Localization.Away (algebraMap S C f) ≃ₐ[S] (ι → Localization.Away f))
    (eg : Localization.Away (algebraMap S C g) ≃ₐ[S] (ι → Localization.Away g)) :
    Function.Surjective (PrimeSpectrum.comap (algebraMap S C)) := by
  intro p
  by_cases hf : f ∈ p.asIdeal
  · have hg : g ∉ p.asIdeal := by
      intro hg
      apply p.isPrime.ne_top
      rw [eq_top_iff, ← hfg, Ideal.span_le]
      rintro x (rfl | rfl) <;> assumption
    exact surj_local S C ι g eg p hg
  · exact surj_local S C ι f ef p hf
end LateralTheory.E.TorEtPf
