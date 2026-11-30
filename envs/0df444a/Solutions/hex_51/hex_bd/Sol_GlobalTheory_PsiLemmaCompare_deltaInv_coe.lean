-- Prove2me | solution 1 for GlobalTheory.PsiLemmaCompare.deltaInv_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:48:52.665567+00:00
-- url     : https://prove2.me/submissions/69203986-f541-4076-9a22-1d05593c81ea

import Mathlib
import Definitions.hex_d9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_OnePlusPowerAssembly
import Definitions.hex_5e.hex_44.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_KernelCharacterDelta
import Definitions.hex_37.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicExistsIff
import Theorems.hex_f6.hex_95.Thm_GlobalTheory_PsiLemmaCompare_act_coe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PsiLemmaCompare
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam GlobalTheory.IndefiniteRowSideFullHecke
variable {k : Type} [Field k] {l : ℕ} [hl : Fact l.Prime] [CharP k l]
namespace GlobalTheory.PsiLemmaCompare
theorem _root_.solution (b : k⟦X⟧) : FrobeniusBinomialReduction.DeltaInv k l (b : k⸨X⸩) ↔
    ∀ z : ℤ_[l], z ^ (l - 1) = 1 → OnePlusPowerCharacters.deltaPi k l z b = b := by
  have h1 : l - 1 ≠ 0 := by have := hl.out.two_le; omega
  constructor
  · intro h z hz
    obtain ⟨t, rfl⟩ := IsUnit.of_pow_eq_one hz h1
    have := h t (Units.ext (by simpa using hz))
    rw [act_coe] at this
    exact HahnSeries.ofPowerSeries_injective this
  · intro h t ht
    rw [act_coe, h t (by rw [← Units.val_pow_eq_pow_val, ht, Units.val_one])]
end GlobalTheory.PsiLemmaCompare
