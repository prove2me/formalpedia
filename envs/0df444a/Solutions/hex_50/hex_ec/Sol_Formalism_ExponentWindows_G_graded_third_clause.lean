-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_third_clause
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:12:34.313587+00:00
-- url     : https://prove2.me/submissions/34d5be42-7998-44bc-83f0-7ef6b1baf1c0

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_c7.hex_25.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sub
import Theorems.hex_d4.hex_1b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst_zero
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi
import Theorems.hex_6c.hex_12.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_exists_const_mem
import Theorems.hex_e0.hex_f5.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_k2iii_core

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
namespace Formalism.ExponentWindows.G
theorem _root_.solution : K2iii := by
  intro LL Ks Δ D _ _ _ _ _ Lev ℓ s hℓ h1 hV X X' hXX' f hf hδ hγ
  obtain ⟨d, hd⟩ := k2iii_core Lev ℓ s hℓ h1 hV X' f hδ hγ
  have h0 : (1 : Ks) ⊗ₜ[LL] d ∈ (X 0).baseChange Ks := by
    have a1 := (mem_Xi.mp hd) 0
    have a2 := (mem_Xi.mp hf) 0
    rw [cf_sub, cf_cst_zero] at a1
    have hle : (X' 0).baseChange Ks ≤ (X 0).baseChange Ks := by
      first
        | exact Submodule.baseChange_mono Ks (hXX' 0)
        | (apply Submodule.span_mono
           rintro x ⟨y, hy, rfl⟩
           exact ⟨y, hXX' 0 hy, rfl⟩)
    have a3 : cf f 0 - (1 : Ks) ⊗ₜ[LL] d ∈ (X 0).baseChange Ks := hle a1
    have a4 := Submodule.sub_mem _ a2 a3
    rwa [sub_sub_cancel] at a4
  obtain ⟨d', hd', heq⟩ := exists_const_mem (X 0) d h0
  refine ⟨d', hd', ?_⟩
  have e : cstD (LL := LL) Ks d' = cstD Ks d := by
    unfold cstD
    rw [heq]
  rw [e]
  exact hd
end Formalism.ExponentWindows.G
