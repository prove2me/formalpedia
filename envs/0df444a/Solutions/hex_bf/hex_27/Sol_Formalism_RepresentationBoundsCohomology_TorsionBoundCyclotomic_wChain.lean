-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:23:05.948575+00:00
-- url     : https://prove2.me/submissions/7edeb84a-893e-4487-aef3-8e9f6102ad1d

import Definitions.hex_fe.hex_6e.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatWChain
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
import Theorems.hex_fe.hex_99.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wAct
import Theorems.hex_4a.hex_f7.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_xNzd
import Theorems.hex_4b.hex_13.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_mapmap_sub_one
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_56.hex_2b.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wUm
import Theorems.hex_d5.hex_e8.Thm_P2M_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wSandwich__f23eae69c978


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
theorem _root_.solution : StatWChain := by
  intro ℓ _ As AA WC OC _ _ _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ x M0 h0 W ϑ c γ σ gA τ z ϖ ϖ' s
    hL hι hx hξ hc hal hfix hj hσ hσ1 hσ2 hπ hϖ' hz hϖ hzϖ hgA hϑ hτ hl
  obtain ⟨A, Y', hA, h1, h2⟩ := wSandwich' ℓ As AA WC OC jA ι φ Gg H act GK inc r ρ πs ξ x M0 h0 W ϑ c
    hL hι hx hξ hc
  have hk : 1 ≤ ℓ ^ n0 ℓ (M0 + h0) * (ℓ - 1) :=
    Nat.mul_pos (pow_pos (Fact.out : ℓ.Prime).pos _) (by have := (Fact.out : ℓ.Prime).two_le; omega)
  refine ⟨A, Y', hA, h1, h2, ?_, ?_⟩
  · exact wAct ℓ As AA WC OC jA ι φ Gg H act GK inc r ρ πs ξ x M0 h0 W ϑ A _ gA τ hι hal hA hgA hϑ hτ
      (xNzd ℓ OC _ c _ hk hc hl)
  · intro i j
    rw [mapmap_sub_one]
    exact wUm ℓ As AA WC OC jA ι φ Gg H act GK inc r ρ πs ξ M0 h0 W γ σ (ϑ.comp jA) z ϖ ϖ' s
      (n0 ℓ (M0 + h0)) hfix (hι.comp hj) hσ hσ1 hσ2 hπ hϖ' hz hϖ hzϖ i j
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
