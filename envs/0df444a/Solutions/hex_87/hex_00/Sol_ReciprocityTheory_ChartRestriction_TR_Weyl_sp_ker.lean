-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.TR.Weyl.sp_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:26:42.149276+00:00
-- url     : https://prove2.me/submissions/289db015-a9c9-4e33-9d9b-272feee46748

import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Definitions.hex_de.hex_39.Def_ReciprocityTheory_ReductiveGroups_SymplecticTraces_WeylCharacters_SplitC
import Theorems.hex_a8.hex_ea.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_tmul_cancel
import Theorems.hex_86.hex_6b.Thm_ReciprocityTheory_ChartRestriction_TR_Weyl_sp_left
import Theorems.hex_28.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_hw_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset TensorProduct
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.TR ReciprocityTheory.ChartRestriction.TR.Weyl
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.HW
variable {p q : ℕ} {Λ1 : Fin p → ℝ} {Λ2 : Fin q → ℝ}
namespace ReciprocityTheory.ChartRestriction.TR.Weyl
theorem _root_.solution (T1 : KType (fun _ : Fin p => true) Λ1) (T2 : KType (fun _ : Fin q => true) Λ2)
    (x : T1.V ⊗[ℂ] T2.V) (hx0 : x ≠ 0) (ν1 : Fin p → ℝ) (ν2 : Fin q → ℝ)
    (hw1 : ∀ r, TensorProduct.map (kunits T1 r r) LinearMap.id x = ((ν1 r : ℝ) : ℂ) • x)
    (hr1 : ∀ r s, r < s → TensorProduct.map (kunits T1 r s) LinearMap.id x = 0)
    (hw2 : ∀ r, TensorProduct.map LinearMap.id (kunits T2 r r) x = ((ν2 r : ℝ) : ℂ) • x)
    (hr2 : ∀ r s, r < s → TensorProduct.map LinearMap.id (kunits T2 r s) x = 0) :
    ∃ c : ℂ, x = c • (T1.w ⊗ₜ T2.w) := by
  obtain ⟨y, rfl⟩ := sp_left T1 x ν1 hw1 hr1
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (TensorProduct.tmul_zero _ _)
  have h : IsKHWVec (fun _ : Fin q => true) (kunits T2) ν2 y := by
    refine ⟨fun r => ?_, fun r s hrs _ => ?_⟩
    · have e := hw2 r
      rw [TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.tmul_smul] at e
      exact sp_tmul_cancel T1.w_norm e
    · have e := hr2 r s hrs
      rw [TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.tmul_zero T2.V T1.w] at e
      exact sp_tmul_cancel T1.w_norm e
  obtain ⟨-, c, hc⟩ := KType.hw_unique T2 hy0 h
  exact ⟨c, by rw [hc, TensorProduct.tmul_smul]⟩
end ReciprocityTheory.ChartRestriction.TR.Weyl
