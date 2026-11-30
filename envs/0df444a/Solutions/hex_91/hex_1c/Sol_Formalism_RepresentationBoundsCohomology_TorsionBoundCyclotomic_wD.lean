-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.wD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:35:08.225335+00:00
-- url     : https://prove2.me/submissions/7c16a3e9-47b8-48b9-9565-7aa23c76640e

import Definitions.hex_fe.hex_6e.Def_Formalism_WachLatticeTwists_HodgeTateChains_StatWChain
import Definitions.hex_5b.hex_df.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_CancelRight
import Definitions.hex_f9.hex_2b.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MapmapSubOne
import Theorems.hex_c8.hex_f2.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wActU
import Theorems.hex_4a.hex_f7.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_xNzd
import Theorems.hex_bf.hex_27.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wChain
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_e7.hex_73.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wEnd
import Theorems.hex_5b.hex_6f.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_wFix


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
theorem _root_.solution : StatWD := by
  intro ℓ _ As AA WC OC _ _ _ _ _ _ jA ι φ Gg _ H act GK _ inc r ρ πs ξ x M0 h0 W ϑ c γ σ actA actO z ϖ ϖ' s
    hL hι hx hξ hc hal hfix hj hσ hσ1 hσ2 hπ hϖ' hz hϖ hzϖ hgA hϑ hτ hl hH hu
  obtain ⟨A, Y', hA, h1, h2, h3, h4⟩ := wChain ℓ As AA WC OC jA ι φ Gg H act GK inc r ρ πs ξ x M0 h0 W ϑ c γ σ
    (actA (γ ^ (ℓ ^ (s + n0 ℓ (M0 + h0) + 1))) : AA →+* AA) (actO (γ ^ (ℓ ^ (s + n0 ℓ (M0 + h0) + 1))) : OC →+* OC)
    z ϖ ϖ' s hL hι hx hξ hc hal hfix hj hσ hσ1 hσ2 hπ hϖ' hz hϖ hzϖ (hgA _) (hϑ _) hτ hl
  have hk : 1 ≤ ℓ ^ n0 ℓ (M0 + h0) * (ℓ - 1) :=
    Nat.mul_pos (pow_pos (Fact.out : ℓ.Prime).pos _) (by have := (Fact.out : ℓ.Prime).two_le; omega)
  have hnz := xNzd ℓ OC _ c _ hk hc hl
  have hU : ∀ (g : Gg) (u : As), act g (ι (jA x)) = ι (jA (u * x)) →
      (A.map ϑ).map (actO g) *
        (((ρ (inc g) : Matrix (Fin r) (Fin r) ℤ_[ℓ])ᵀ.map (algebraMap ℤ_[ℓ] AA)).map ϑ)
          = ((u ^ M0 • W.Gm g).map jA).map ϑ * A.map ϑ := by
    intro g u hgu
    refine wActU ℓ As AA WC OC jA ι φ Gg H act GK inc r ρ πs ξ x M0 h0 W ϑ A g (actA g : AA →+* AA)
      (actO g : OC →+* OC) u hι hal hA (hgA g) (hϑ g) ?_ hnz
    have : actA g (jA x) = jA (u * x) := hι (by rw [hgA, hgu])
    show actO g (ϑ (jA x)) = _
    rw [← hϑ, this, map_mul, map_mul]
  refine ⟨A, Y', hA, h1, h2, ?_, ?_, ?_, h3, h4⟩
  · intro h hh
    have e := hU h 1 (by rw [one_mul]; exact hH h hh x)
    rw [one_pow, one_smul, wFix ℓ As AA WC jA ι φ Gg H act GK inc r ρ πs ξ M0 h0 W (hι.comp hj) h hh] at e
    rw [e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  · intro g
    obtain ⟨u, hgu⟩ := hu g
    exact ⟨_, hU g u hgu⟩
  · exact wEnd ℓ As AA WC OC jA ι φ Gg H act GK inc r ρ πs ξ x M0 h0 W ϑ A hι hal hA
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
