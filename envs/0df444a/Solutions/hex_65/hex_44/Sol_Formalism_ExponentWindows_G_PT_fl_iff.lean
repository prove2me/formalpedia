-- Prove2me | solution 1 for Formalism.ExponentWindows.G.PT.fl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:21.858852+00:00
-- url     : https://prove2.me/submissions/90e3651b-b8f2-4d9c-bc80-76d51f244275

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_24.hex_a2.Thm_Formalism_ExponentWindows_G_PT_tw_mono
import Theorems.hex_1e.hex_7a.Thm_Formalism_ExponentWindows_G_PT_tp_mem_tw
import Theorems.hex_dd.hex_5e.Thm_Formalism_ExponentWindows_G_PT_tp_mul
import Theorems.hex_53.hex_b2.Thm_Formalism_ExponentWindows_G_PT_ofPS_unit_X
import Theorems.hex_36.hex_05.Thm_Formalism_ExponentWindows_G_PT_ofPS_inv_mul
import Theorems.hex_bc.hex_57.Thm_Formalism_ExponentWindows_G_xi_module_structure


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
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]
namespace Formalism.ExponentWindows.G.PT
theorem _root_.solution (ε₁ ε₃ : (PowerSeries Ks)ˣ) (a b : ℕ) (f : Amb LL Ks D) :
    (∃ x ∈ Xi Ks (Tw (LL := LL) (D := D) 0),
      HahnSeries.ofPowerSeries ℤ Ks ((ε₁ : PowerSeries Ks) * PowerSeries.X ^ a) • f =
        HahnSeries.ofPowerSeries ℤ Ks ((ε₃ : PowerSeries Ks) * PowerSeries.X ^ b) • x) ↔
      f ∈ Xi Ks (Tw (LL := LL) (D := D) ((b : ℤ) - a)) := by
  rw [ofPS_unit_X, ofPS_unit_X]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [← tp_mem_tw]
    have h1 : tp Ks (a : ℤ) • f =
        HahnSeries.ofPowerSeries ℤ Ks (((ε₁⁻¹ * ε₃ : (PowerSeries Ks)ˣ)) : PowerSeries Ks) •
          (tp Ks (b : ℤ) • x) := by
      have h2 := congrArg (fun z => HahnSeries.ofPowerSeries ℤ Ks
        ((ε₁⁻¹ : (PowerSeries Ks)ˣ) : PowerSeries Ks) • z) he
      simp only [← mul_smul, ← mul_assoc, ofPS_inv_mul, one_mul] at h2
      rw [h2, Units.val_mul, map_mul, mul_smul, mul_smul]
    rw [h1]
    refine xi_module_structure LL Ks D _ (tw_mono _) _ _ ?_
    rw [tp_mem_tw, sub_self]
    exact hx
  · intro hf
    refine ⟨HahnSeries.ofPowerSeries ℤ Ks (((ε₃⁻¹ * ε₁ : (PowerSeries Ks)ˣ)) : PowerSeries Ks) •
      (tp Ks ((a : ℤ) - b) • f), ?_, ?_⟩
    · refine xi_module_structure LL Ks D _ (tw_mono _) _ _ ?_
      rw [tp_mem_tw]
      have : (0 : ℤ) - ((a : ℤ) - b) = (b : ℤ) - a := by ring
      rw [this]
      exact hf
    · rw [← mul_smul, ← mul_smul]
      congr 1
      rw [Units.val_mul, map_mul]
      have h3 : tp Ks (a : ℤ) = tp Ks (b : ℤ) * tp Ks ((a : ℤ) - b) := by
        rw [tp_mul]
        congr 1
        ring
      have h4 := ofPS_inv_mul ε₃
      rw [h3]
      calc _ = (HahnSeries.ofPowerSeries ℤ Ks ((ε₃⁻¹ : (PowerSeries Ks)ˣ) : PowerSeries Ks) *
            HahnSeries.ofPowerSeries ℤ Ks (ε₃ : PowerSeries Ks)) *
            (HahnSeries.ofPowerSeries ℤ Ks (ε₁ : PowerSeries Ks) *
              (tp Ks (b : ℤ) * tp Ks ((a : ℤ) - b))) := by rw [h4, one_mul]
        _ = _ := by ring
end Formalism.ExponentWindows.G.PT
