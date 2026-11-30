-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.BR.theorem_n_five_top_variant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T20:49:24.707864+00:00
-- url     : https://prove2.me/submissions/d3677214-ebbb-419a-9528-526cae9742a4

import Definitions.hex_5f.hex_5c.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_WachTwistTheoremDeltaClause
import Definitions.hex_5f.hex_33.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveTopHolds
import Definitions.hex_37.hex_05.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_SelmerInjColumnPlace
import Definitions.hex_9a.hex_a8.Def_Formalism_CharacterColumnKernels_IdempotentNormalForms_LengthKerOfDetEqZero
import Definitions.hex_ab.hex_d7.Def_Formalism_WachLatticeTwists_CoprimeLiftBounds_CoprimeLiftProofs_TheoremNFiveDeltaClause
import Theorems.hex_b9.hex_76.Thm_Formalism_RepresentationBoundsCohomology_BR_theorem_n_five_delta_clause
import Theorems.hex_fe.hex_14.Thm_Formalism_RepresentationBoundsCohomology_BR_deltaPt
import Theorems.hex_03.hex_80.Thm_Formalism_RepresentationBoundsCohomology_BR_inputs_from_selmer_inj
import Theorems.hex_a0.hex_f5.Thm_Formalism_RepresentationBoundsCohomology_BR_theorem_n_five_top_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.BR
open Formalism.NG IsDiscreteValuationRing
set_option maxHeartbeats 4000000
namespace Formalism.RepresentationBoundsCohomology.BR
theorem _root_.solution : WachTwistTheoremVariant := by
  intro O _ _ _ X X' T T' Z p q b ha hb d _ _ R' _ hc Tc _ _ _ _ G _ r χ E e₁ δ ι _ _ colIdx hinj
    D j e' Kc k0 hEE hee hpts g₀ n hspan π' ρπ hρπ t ht bl hbl ρk hsurj hblk _ _ _ _ hcard hcard1
    sE tE δO ℓ cB what₂ qs deg s vhE H0 Sha hEsum hk0 NNc cols eO vδ N h0
    L _ _ _ _ tens v₁ κ V _ _ _ _ _ _ iL qV Ff κz HcG Hc F Vo VS Io IS ε T₁ T₂ _ _ _ _ ρ₁ ρ₂ inc π γ
    lam Cs _ _ cls pr Fs Im cT I γQ ζ ζO nQ u rr gI s₀ u₁ y hℓ hℓu hs hs2 hx hδ hδO hrr
    hE0 hτ0 hne hIn0 hC hOne
  have hδm : ∀ (c : Fin (t + 1)) (m : blockRestrictedRepresentationType bl ρk c), δ • m = δO • m := by
    intro c m
    have h := deltaPt O Tc (blockRestrictedRepresentationType bl ρk c) t rr
      (fun i => (u₁ : O) * (((ε gI)⁻¹ ^ i : Oˣ) : O)) (hrr c) m
    simp only [pow_zero, Units.val_one, mul_one] at h
    rw [hδ, hδO]
    exact h
  obtain ⟨hv1, hv2⟩ := theorem_n_five_delta_clause O ℓ hℓ hℓu s₀ hs hs2 (ε gI) y u₁ hx t
  refine ⟨?_, ?_, ?_⟩
  · exact theorem_n_five_top_holds O X X' T T' Z p q b ha hb d R' hc Tc G r χ E e₁ δ ι colIdx hinj D j e' Kc k0 hEE hee
      hpts g₀ n hspan π' ρπ hρπ t ht bl hbl ρk hsurj hblk hcard hcard1 sE tE δO ℓ cB what₂ qs deg
      s vhE H0 Sha hEsum hk0 L tens v₁ κ HcG Hc F Vo VS Io IS ε T₁ T₂ ρ₁ ρ₂ inc π γ lam Cs cls pr
      Fs Im cT I γQ ζ ζO nQ u hE0 (hδm 0) hτ0 hne
      (inputs_from_selmer_inj O R' Tc G (blockRestrictedRepresentationType bl ρk 0) r χ E e₁ δ ι colIdx D j e' Kc k0 ℓ what₂ s L tens v₁ κ V
        iL qV Ff κz (HcG 0) (Hc 0) (F 0) Vo Io ε T₁ T₂ ρ₁ ρ₂ inc π γ lam Cs cls pr Fs Im hIn0)
      (fun c hc2 => by
        obtain ⟨a1, a2, a4, a5, a6⟩ := hC c hc2
        exact ⟨a1, a2, hδm c, a4, a5, a6⟩)
      (by
        obtain ⟨a1, a2, a3, a5, a6, a7, a8, a9⟩ := hOne
        exact ⟨a1, a2, a3, hδm _, a5, a6, a7, a8, a9⟩)
  · show addVal O δO = _
    rw [hδO]
    exact hv1
  · show addVal O δO ≤ _
    rw [hδO]
    exact hv2
end Formalism.RepresentationBoundsCohomology.BR
