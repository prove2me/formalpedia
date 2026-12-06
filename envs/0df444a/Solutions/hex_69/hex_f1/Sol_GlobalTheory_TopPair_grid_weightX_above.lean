-- Prove2me | solution 1 for GlobalTheory.TopPair.grid_weightX_above
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:14:48.620895+00:00
-- url     : https://prove2.me/submissions/affb30f3-36de-4c38-b4fe-e83f4ca89b75

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrows
import Theorems.hex_28.hex_ed.Thm_GlobalTheory_Grid_grid_nearMid
import Theorems.hex_54.hex_de.Thm_GlobalTheory_SignedHC_GridData_a_m
import Theorems.hex_67.hex_83.Thm_GlobalTheory_SignedHC_GridData_mem_cloudHalf
import Theorems.hex_d6.hex_50.Thm_GlobalTheory_SignedHC_GridData_mem_tops
import Theorems.hex_e2.hex_3b.Thm_GlobalTheory_SignedHC_GridData_mem_weightX
import Theorems.hex_25.hex_1b.Thm_GlobalTheory_SignedHC_GridData_mid_eq
import Theorems.hex_f1.hex_0e.Thm_GlobalTheory_SignedHC_abs_sub_le_of_mem_block
import Theorems.hex_70.hex_89.Thm_GlobalTheory_TopPair_grid_a_le
import Theorems.hex_99.hex_ba.Thm_GlobalTheory_TopPair_grid_be
import Theorems.hex_5b.hex_72.Thm_GlobalTheory_TopPair_grid_blockMPlus_bd
import Theorems.hex_4e.hex_91.Thm_GlobalTheory_TopPair_grid_cloud
import Theorems.hex_84.hex_ef.Thm_GlobalTheory_TopPair_grid_e_lt
import Theorems.hex_37.hex_0f.Thm_GlobalTheory_TopPair_grid_length_odd
import Theorems.hex_06.hex_3e.Thm_GlobalTheory_TopPair_grid_s_lt_gap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
namespace GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.SignedHC Finset
section Comb
variable {G : GlobalTheory.SignedHC.GridData}
end Comb
end GlobalTheory.ChiGrid
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.TopPair
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)
local notation "Γ" => grid D τ
theorem solution {j : ℕ} (hj : j + 1 ≤ D.R.m) {x y : ℚ} (hx : x ∈ (Γ).weightX j)
    (hy : y ∈ (Γ).blockMPlus (j + 1)) : y < x := by
  have hm : 1 ≤ D.R.m := by omega
  have hk : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have ht : (0 : ℚ) ≤ D.R.t := by positivity
  have hg : (0 : ℚ) ≤ (Γ).ga := by positivity
  obtain ⟨y1, y2⟩ := grid_blockMPlus_bd D τ hy
  have hbe := grid_be D τ (l := 1) le_rfl hm
  have he1 : ((Γ).e 1 : ℚ) ≤ (Γ).e (j + 1) := by
    rcases Nat.eq_zero_or_pos j with rfl | h
    · exact le_rfl
    · linarith [grid_e_lt D τ (l := 1) (l' := j + 1) le_rfl (by omega) hj]
  have hlow : y < -((Γ).b 1 : ℚ) := by linarith
  have hc2 := grid_cloud D τ (i := 2) le_rfl hk
  have ham : (Γ).a (Γ).m = (Γ).v 2 + (Γ).ga + 1 / 2 := (Γ).a_m
  rcases GridData.mem_weightX.1 hx with h | h | ⟨i, h1, h2, h⟩ | ⟨l, h1, h2, h⟩
  · obtain ⟨i, hi, rfl⟩ := GridData.mem_tops.1 h
    linarith [grid_a_le D τ hi]
  · obtain ⟨i, h1, h2, rfl⟩ := GridData.mem_cloudHalf.1 h
    have := grid_cloud D τ h1 h2
    simp only [GridData.vHalf]
    linarith
  · have := (GlobalTheory.ChiGrid.blockC'_between (grid_nearMid D τ) (grid_length_odd D τ).pos (grid_s_lt_gap D τ) h1 h2 h).1
    linarith [grid_a_le D τ h2]
  · have := grid_e_lt D τ h1 (by omega : l < j + 1) hj
    have := (grid_blockMPlus_bd D τ h).1
    linarith
