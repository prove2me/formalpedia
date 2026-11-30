-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wUm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:29:36.912859+00:00
-- url     : https://prove2.me/submissions/0f9357c7-5bf2-4046-a36d-912e2df426d3

import Definitions.hex_ae.hex_05.Def_Formalism_WachLatticeTwists_HodgeTateChains_ProductEqXiPowerSmulOne
import Definitions.hex_8d.hex_36.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbationStatement
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Theorems.hex_34.hex_00.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wGam
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_bb.hex_f8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_w3Um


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
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatWUm := by
  intro ℓ _ As AA WC R _ _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ M0 h0 W γ σ ϑ z ϖ ϖ' s n hfix hinj hσ
    h1 h2 h3 h4 h5 h6 h7 i j
  have := w3Um ℓ Fact.out As R σ πs ϑ z ϖ ϖ' r s n (W.Gm γ) h1 h2 (W.W3 γ) h3 h4 h5 h6 h7 i j
  rw [wGam ℓ As AA WC jA ι φ Gg H act GK inc r ρ πs ξ M0 h0 W γ σ hfix hinj hσ] at this
  rw [Matrix.sub_apply]
  exact this
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
