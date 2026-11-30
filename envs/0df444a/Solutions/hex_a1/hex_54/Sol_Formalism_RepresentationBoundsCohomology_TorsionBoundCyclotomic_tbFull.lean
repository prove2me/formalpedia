-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.tbFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:07:44.921307+00:00
-- url     : https://prove2.me/submissions/f79cd8c9-ad2d-4ea2-901d-8b9b0facfefb

import Definitions.hex_8c.hex_59.Def_Formalism_WachLatticeTwists_HodgeTateChains_XiAdicFiltrationData
import Definitions.hex_ca.hex_79.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_Imports
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Theorems.hex_40.hex_8c.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_kill3
import Theorems.hex_7a.hex_31.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_free3
import Theorems.hex_4e.hex_fd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_ll
import Theorems.hex_4d.hex_67.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_tb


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
theorem _root_.solution : StatTBFull := by
  intro ℓ _ u w s m e d hs h2 hsm hu hw U D L K T φ ψ hd hP hLES hT5 hCR hK hTI hT4 hT3 htf hlog
    hC hL hdR hH2 hR hCor
  have hℓ : ℓ.Prime := Fact.out
  have hLL := ll ℓ w m (by omega) (fun h => le_trans (h2 h) hsm) hw U 0 (e + 1) (ℓ ^ (m - s)) L
    (pow_ne_zero _ hℓ.ne_zero) hP hLES hT5 hCR
  have hcast : (0 : ℤ) + ((e + 1 : ℕ) : ℤ) = (e : ℤ) + 1 := by push_cast; ring
  rw [hcast] at hLL
  have hLL' : TorsKilled ℓ D.HYL (cLL ℓ m U 0 ((e : ℤ) + 1) (ℓ ^ (m - s))) := fun x ⟨k, hk⟩ =>
    φ.injective (by
      rw [map_smul, map_zero]
      exact hLL _ ⟨k, by rw [← map_smul, hk, map_zero]⟩)
  have hK3 : D.Kill3 s e := fun x =>
    ψ.injective (by rw [map_smul, map_zero]; exact kill3 ℓ u s hs h2 hu e K hK _)
  have hF3 : D.Free3 s e := fun x => by
    have h := free3 ℓ (s + ceilE ℓ e) D.HGe D.HB T (D.bW ∘ₗ D.gE) D.La0 hTI hT4 hT3 htf hlog x
    rw [← add_assoc] at h
    exact h
  exact tb ℓ s m e d U D hd hC hL hdR hLL' hH2 hK3 hF3 hR hCor
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
