-- Prove2me | solution 1 for GlobalTheory.PsiShiftProof.mem_of_map_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:11:07.431296+00:00
-- url     : https://prove2.me/submissions/4d994f60-f0b3-44a5-8ddd-eb660401175a

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Definitions.hex_fb.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZpowSmulMem
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemOfAssembleMem
import Theorems.hex_42.hex_c8.Thm_GlobalTheory_PsiShiftProof_Dp_mul
import Theorems.hex_41.hex_d6.Thm_GlobalTheory_PsiShiftProof_Dp_mono
import Theorems.hex_be.hex_90.Thm_GlobalTheory_PsiShiftProof_order_mem
import Theorems.hex_0c.hex_c4.Thm_GlobalTheory_PsiShiftProof_one_not_mem
import Theorems.hex_d4.hex_40.Thm_GlobalTheory_PsiShiftProof_map_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiShiftProof
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.PhiGam.Inh GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.OnePlusPowerCharacters GlobalTheory.PsiLemmaCompare
variable {k : Type} [Field k]
namespace GlobalTheory.PsiShiftProof
theorem _root_.solution {σ : k⸨X⸩ →+* k⸨X⸩} (hint : ∀ a : k⟦X⟧, ∃ b : k⟦X⟧, σ (a : k⸨X⸩) = (b : k⸨X⸩)) {e : ℕ}
    (hv : ∃ u : (k⟦X⟧)ˣ, σ (vv k) = ((u : k⟦X⟧) : k⸨X⸩) * vv k ^ e) {a s : ℤ} (hs : e * (a - 1) < s)
    {x : k⸨X⸩} (hx : σ x ∈ Dp k s) : x ∈ Dp k a := by
  by_cases h0 : x = 0
  · rw [h0]; exact Submodule.zero_mem _
  by_contra hc
  have h1 : x.order ≤ a - 1 := by
    by_contra h
    exact hc (Dp_mono (by omega) (order_mem x))
  have h2 : x.order + (x⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul h0 (inv_ne_zero h0), mul_inv_cancel₀ h0, HahnSeries.order_one]
  have h3 := map_mem hint hv (order_mem x⁻¹)
  have h4 := Dp_mul hx h3 (u := 1) (by
    have : (x⁻¹).order = -x.order := by omega
    rw [this]
    have : (0 : ℤ) ≤ e := by positivity
    nlinarith)
  rw [← map_mul, mul_inv_cancel₀ h0, map_one] at h4
  exact one_not_mem h4
end GlobalTheory.PsiShiftProof
