-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cloud_prop_of_maps_retraction_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:16:22.058486+00:00
-- url     : https://prove2.me/submissions/bcfe3e42-3d2d-4f7a-84aa-a49707028e87

import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Definitions.hex_93.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LemmaSMat
import Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
import Theorems.hex_67.hex_68.Thm_Formalism_MainNotions_flipOneThree_Pf_lemmaSMat
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_40.hex_78.Thm_Formalism_MainNotions_flipOneThree_Pf_KP_lemmaSMat
import Theorems.hex_94.hex_bc.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_count
import Theorems.hex_78.hex_e3.Thm_Formalism_MainNotions_flipOneThree_Pf_flattened_weight_dominant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hC : RestCloudMaps) (hRet : LatRetract) (hBP : BePerfect) (hD3 : DualHeightBasis) : CloudLowerBoundWeyl := by
  intro p n' R mm hmm TT a ccl aw bw lam0 A B hBase hDom hzero hAB h8 t c₂ D₁ κ₁ κ₂ hD hDc hNc hκ0 hκ1 hκ2 hρ1 hρ2 e he
  obtain ⟨nb, io, U, L, ka, hnb, hka, h24, hiso, hmem⟩ :=
    hC p n' R mm hmm TT a ccl aw bw lam0 A B hBase hDom hzero hAB h8 e he
  obtain ⟨hio, hU, hL⟩ := hmem t c₂ hNc
  obtain ⟨n1, hX1, f1⟩ := hρ1 e he
  obtain ⟨n2, hX2, f2⟩ := hρ2 e he
  obtain ⟨r, hr, hfac⟩ := cloud_count R lemmaSMat hRet hBP hD3 _ _ lam0 (flattened_weight_dominant _ _ _) (flattened_weight_dominant _ _ _) e he t c₂
    (c₂ - 2 * TT.card * ccl) (Nat.sub_le _ _) D₁ hD hDc nb (TT.card * ⌈kappaOneExponent p a (mm + 1)⌉₊) io U L ka hka h24 hiso hio
    hU hL n1 n2 f1 f2
  refine ⟨nb * r, ?_, ?_⟩
  · rw [← hnb]
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    linarith
  · have : (2 * D₁ + ((TT.card * ⌈kappaOneExponent p a (mm + 1)⌉₊ : ℕ) : ℝ)) =
        2 * D₁ + (TT.card : ℝ) * (⌈kappaOneExponent p a (mm + 1)⌉₊ : ℕ) := by push_cast; ring
    rw [← this]
    exact hfac
end Formalism.MainNotions.flipOneThree.Pf
