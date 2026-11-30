-- Prove2me | solution 1 for GlobalTheory.StdLatDeg.deg_le_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:33:21.103655+00:00
-- url     : https://prove2.me/submissions/cd029e0c-762f-4650-a516-3371d8634dfd

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
import Theorems.hex_09.hex_bb.Thm_GlobalTheory_StdLatDeg_fg_of_le_stdLat
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_a0.hex_b2.Thm_ReciprocityTheory_GeometryOfNumbersTheory_HadamardFrameExtension_deg_bot
import Theorems.hex_95.hex_b9.Thm_ReciprocityTheory_GeometryOfNumbersTheory_deg_of_le
import Theorems.hex_c3.hex_9b.Thm_ReciprocityTheory_GeometryOfNumbersTheory_deg_stdLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul



set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.StdLatDeg
theorem _root_.solution (W : Submodule (𝓞 K) (Fin 1 → K)) (hW : W ≤ stdLat K 1) :
    deg (stdHerm K 1) W ≤ 0 := by
  rcases eq_or_ne W ⊥ with rfl | hne
  · rw [HadamardFrameExtension.deg_bot]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hx00 : x 0 ≠ 0 := fun h => hx0 (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
  have hFG : (stdLat K 1).FG := Submodule.fg_span (Set.finite_range _)
  have hspan : (stdLat K 1 : Set (Fin 1 → K)) ⊆ Submodule.span K (W : Set (Fin 1 → K)) := by
    intro y _
    have : y = (y 0 / x 0) • x := by
      funext i
      rw [Subsingleton.elim i 0]
      simp [hx00]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  rw [deg_of_le _ (fg_of_le_stdLat hW) hFG hW hspan, deg_stdLat, zero_sub, neg_nonpos]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
end GlobalTheory.StdLatDeg
