-- Prove2me | solution 1 for Formalism.ExponentWindows.G.third_partner_estimate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T09:38:38.150147+00:00
-- url     : https://prove2.me/submissions/4259299c-ddee-4cda-835a-ad96c6da86ef

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_a9.hex_d9.Thm_Formalism_ExponentWindows_G_PT_xi_mono
import Theorems.hex_b7.hex_be.Thm_Formalism_ExponentWindows_G_PT_fil_top
import Theorems.hex_79.hex_08.Thm_Formalism_ExponentWindows_G_third_partner_orders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open PT
namespace Formalism.ExponentWindows.G
theorem _root_.solution : FiltrationLeOf := by
  intro O _ B n V _ _ L c ell Λ r S LL _ _ Ks _ _ Δ D _ _ R j M g G Sz h H hN hH hF hFl s hs
  have hord := third_partner_orders ell j B.ℓ M g G Sz R.η h R.kind R.b hN s hs
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hN
  obtain ⟨hfil, hJ⟩ := hF s hs
  have hHs := hH s hs
  constructor
  · intro e he
    rw [R.mem_Nl s hs]
    refine xi_mono (fun i => ?_) ((hFl s hs e).1 he)
    simp only [Tw]
    split_ifs with hi
    · refine le_of_eq (Eq.symm ?_)
      cases hk : R.kind s with
      | thin =>
        rw [hk] at hJ hord hHs
        simp only [HK] at hord hHs
        refine fil_top _ hfil (-(G : ℤ)) (fun u hu => ?_) _ (by omega)
        by_contra hne
        have := hJ u hne
        omega
      | up =>
        rw [hk] at hJ hord hHs
        simp only [HK] at hord hHs
        refine fil_top _ hfil (-(R.η : ℤ)) (fun u hu => ?_) _ (by omega)
        by_contra hne
        have := hJ u hne
        omega
      | down =>
        rw [hk] at hJ hord hHs
        simp only [HK] at hord hHs
        obtain ⟨h8, h9⟩ := h6 s hs (by rw [hk]; intro h; cases h)
        have h10 : ordF ell j B.ℓ M g s = (B.ℓ - 1) * M := if_pos h9
        rw [h10] at hord hi
        by_cases hc : R.η ≤ R.b s + Sz
        · refine fil_top _ hfil (-(R.b s : ℤ) - Sz) (fun u hu => ?_) _ (by omega)
          by_contra hne
          have := hJ u hne
          omega
        · refine fil_top _ hfil (-(R.η : ℤ)) (fun u hu => ?_) _ (by push_cast at hi; omega)
          by_contra hne
          have := hJ u hne
          omega
    · exact bot_le
  · intro e he
    rw [R.mem_Nb s hs]
    refine xi_mono (fun i => ?_) ((hFl s hs e).1 he)
    simp only [Tw]
    split_ifs with hi
    · cases hk : R.kind s with
      | thin =>
        rw [hk] at hord hHs
        simp only [HK] at hord hHs
        simp only [NbK, NbThin]
        rw [if_neg (by omega)]
      | up =>
        rw [hk] at hord hHs
        simp only [HK] at hord hHs
        simp only [NbK, NbUp]
        rw [if_neg (by omega), if_neg (by omega)]
      | down =>
        rw [hk] at hord hHs
        simp only [HK] at hord hHs
        simp only [NbK, NbDown]
        rw [if_neg (by omega), if_neg (by omega)]
    · exact bot_le
end Formalism.ExponentWindows.G
