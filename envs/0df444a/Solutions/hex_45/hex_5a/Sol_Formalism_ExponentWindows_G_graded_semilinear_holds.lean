-- Prove2me | solution 1 for Formalism.ExponentWindows.G.graded_semilinear_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:02:44.632602+00:00
-- url     : https://prove2.me/submissions/96a213f2-a6b8-40b5-a82e-22fa06ad0167

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_bc.hex_54.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_tD_smul
import Theorems.hex_aa.hex_d8.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_amb_ext
import Theorems.hex_56.hex_d3.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_grd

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
theorem _root_.solution : GrdSemi := by
  intro LL Ks D _ _ _ _ _ τ a x f
  apply amb_ext
  intro n
  rw [cf_grd]
  unfold cf
  rw [HahnModule.coeff_smul, HahnModule.coeff_smul, map_sum, Finset.smul_sum]
  symm
  have hsub : ∀ ij : ℤ × ℤ, ij ∈ Finset.VAddAntidiagonal n
      (Set.VAddAntidiagonal.finite_of_isPWO (grdB τ a x).isPWO_support
        ((HahnModule.of Ks).symm (grd τ a f)).isPWO_support n) →
      ij ∈ Finset.VAddAntidiagonal n
      (Set.VAddAntidiagonal.finite_of_isPWO x.isPWO_support
        ((HahnModule.of Ks).symm f).isPWO_support n) := by
    intro ij hij
    rw [Finset.mem_vaddAntidiagonal] at hij ⊢
    refine ⟨fun h0 => hij.1 ?_, fun h0 => hij.2.1 ?_, hij.2.2⟩
    · change algebraMap LL Ks ((a ^ ij.1 : LLˣ) : LL) * τ (x.coeff ij.1) = 0
      rw [h0, map_zero, mul_zero]
    · change ((a ^ ij.2 : LLˣ) : LL) • tD D τ (((HahnModule.of Ks).symm f).coeff ij.2) = 0
      rw [h0, map_zero, smul_zero]
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_vaddAntidiagonal] at hij
    have hn : ij.1 + ij.2 = n := hij.2.2
    change (algebraMap LL Ks ((a ^ ij.1 : LLˣ) : LL) * τ (x.coeff ij.1)) •
      (((a ^ ij.2 : LLˣ) : LL) • tD D τ (((HahnModule.of Ks).symm f).coeff ij.2)) = _
    rw [tD_smul, ← hn, zpow_add, Units.val_mul, mul_smul, mul_smul, algebraMap_smul,
      smul_comm (τ (x.coeff ij.1))]
  · intro ij hmem hnot
    rw [Finset.mem_vaddAntidiagonal] at hmem hnot
    by_cases h1 : (grdB τ a x).coeff ij.1 = 0
    · rw [h1, zero_smul]
    · by_cases h2 : ((HahnModule.of Ks).symm (grd τ a f)).coeff ij.2 = 0
      · rw [h2, smul_zero]
      · exact absurd ⟨h1, h2, hmem.2.2⟩ hnot
end Formalism.ExponentWindows.G
