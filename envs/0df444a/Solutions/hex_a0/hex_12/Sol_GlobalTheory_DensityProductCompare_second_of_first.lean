-- Prove2me | solution 1 for GlobalTheory.DensityProductCompare.second_of_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:10:40.119492+00:00
-- url     : https://prove2.me/submissions/177ecab8-9b95-4d8c-bbae-b61aef3fa6e5

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_be.hex_21.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDensityEuler
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultipliableEulerFac
import Theorems.hex_04.hex_e5.Thm_GlobalTheory_DensityProductCompare_multipliable_eulerFac
import Theorems.hex_41.hex_6b.Thm_GlobalTheory_DensityProductCompare_normDifferentV_eq
import Theorems.hex_4a.hex_50.Thm_GlobalTheory_DensityProductCompare_absDiscr_eq
import Theorems.hex_e7.hex_53.Thm_GlobalTheory_DensityProductCompare_isStdChar_iff
import Theorems.hex_92.hex_51.Thm_GlobalTheory_DensityProductCompare_isScalingInf_iff
import Theorems.hex_4a.hex_9b.Thm_GlobalTheory_DensityProductCompare_absInf_eq
import Theorems.hex_d4.hex_2d.Thm_GlobalTheory_DensityProductCompare_eulerInv_eq
import Theorems.hex_e7.hex_fe.Thm_GlobalTheory_DensityProductCompare_localDensity_eq
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DensityProductCompare_eulerInv_pos
import Theorems.hex_3f.hex_25.Thm_GlobalTheory_DensityProductCompare_scaling_unique
import Theorems.hex_f8.hex_b1.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LocalDualIndex_isScalingInf_of_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DensityProductCompare
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
namespace GlobalTheory.DensityProductCompare
theorem _root_.solution [IsTotallyReal F] (hE : Formalism.HermitianLatticesTheory.IsCMUnram E)
    (h : FirstConclusion F E) : SecondConclusion F E := by
  obtain ⟨⟨ψ₁, hψ₁, -⟩, hdual, ⟨hfin, hprod, hd⟩, htw, hL, hdens⟩ := h
  refine ⟨⟨⟨ψ₁, (isStdChar_iff F _).1 hψ₁⟩, ?_⟩, ⟨?_, ?_, hfin, ?_⟩, ?_, ?_⟩
  · intro ψ₀ h₀ ψ hψ
    have h₀' := (isStdChar_iff F _).2 h₀
    obtain ⟨a, ha, hx⟩ := htw ψ₀ h₀' ψ hψ
    refine ⟨Units.mk0 a ha, hx, fun b hb => Units.ext ?_⟩
    exact scaling_unique F ψ _ _ (IndefiniteRowSideFullHecke.LocalDualIndex.isScalingInf_of_eq F h₀' hb)
      (IndefiniteRowSideFullHecke.LocalDualIndex.isScalingInf_of_eq F h₀' hx)
  · intro ψ₀ h₀
    exact hdual ψ₀ ((isStdChar_iff F _).2 h₀)
  · intro v h0
    have h1 := (hdual ψ₁ hψ₁ v).2
    obtain ⟨h2, h3⟩ := (hdens ψ₁ hψ₁.1).1 v
    rw [normDifferentV_eq, h0, Nat.cast_zero, IndefiniteRowSideFullHecke.LocalDualIndex.dualIndex, div_eq_zero_iff] at h1
    rcases h1 with h1 | h1
    · exact h2 (by exact_mod_cast h1)
    · exact h3 (by exact_mod_cast h1)
  · rw [absDiscr_eq, normDifferentV_eq] at hprod
    exact Int.cast_injective (α := ℝ) (by rw [Int.cast_natCast]; exact hprod)
  · rw [← absDiscr_eq]; exact hd
  · intro M hM
    refine ⟨⟨multipliable_eulerFac E hE M hM, (hL M hM).1, ?_⟩, fun ψ hψ => ⟨?_, ?_⟩⟩
    · rw [← eulerInv_eq]; exact (hL M hM).2
    · obtain ⟨a, ha, hx⟩ := htw ψ₁ hψ₁ ψ hψ
      exact ⟨Units.mk0 a ha, (isScalingInf_iff F ψ _).1 (IndefiniteRowSideFullHecke.LocalDualIndex.isScalingInf_of_eq F hψ₁ hx)⟩
    · intro a ha
      obtain ⟨hidx, hrest⟩ := hdens ψ hψ
      obtain ⟨hs, P, hP, hPr, hval⟩ := hrest a a.ne_zero ((isScalingInf_iff F ψ a).2 ha) M hM
      unfold IndefiniteRowSideFullHecke.LocalAdditiveCharacterDual.DensityProduct
      rw [← localDensity_eq, hPr.tprod_eq, ← absInf_eq]
      refine ⟨hidx, fun v => ?_, hs, hPr.multipliable, hP, ?_⟩
      · refine mul_pos (Real.rpow_pos_of_pos (div_pos ?_ ?_) _) (eulerInv_pos F E M (by omega) v)
        · exact_mod_cast Nat.pos_of_ne_zero (hidx v).1
        · exact_mod_cast Nat.pos_of_ne_zero (hidx v).2
      · rw [hval, hd]; rfl
end GlobalTheory.DensityProductCompare
