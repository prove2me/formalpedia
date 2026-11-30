-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.ll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T06:55:16.673298+00:00
-- url     : https://prove2.me/submissions/13708e09-3ad9-48da-a6d1-0bf2d996d610

import Definitions.hex_60.hex_e2.Def_Formalism_WachLatticeTwists_HodgeTateChains_InvariantsCohomologyData
import Definitions.hex_0f.hex_09.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_InverseOperatorFromInjectivity
import Definitions.hex_ca.hex_79.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Imports
import Theorems.hex_3b.hex_e1.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_piece
import Theorems.hex_04.hex_15.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_cores
import Theorems.hex_bf.hex_08.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_devSum
import Theorems.hex_77.hex_18.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_reindex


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
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatLL := by
  intro ℓ _ w m hm h2 hw U a n d D hd hP ⟨h0, hex⟩ hT5 hcr
  have hGr : ∀ k, TorsKilled ℓ (D.Gr k) (2 + max 1 (rI ℓ m U (a + k))) :=
    fun k => piece ℓ w m hm h2 hw U (a + k) (D.Gr k) (D.piece k) (hP k)
  have hm' := devSum ℓ (fun k => D.Hm k) (fun k => D.Gr k) D.f D.p _ h0 hex hT5 hGr n
  rw [← reindex] at hm'
  exact cores ℓ D.HK (D.Hm n) D.res D.cor d _ hd hcr hm'
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
