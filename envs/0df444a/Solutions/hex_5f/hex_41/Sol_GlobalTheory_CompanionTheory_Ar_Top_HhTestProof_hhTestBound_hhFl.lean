-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.HhTestProof.hhTestBound_hhFl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:21:53.192387+00:00
-- url     : https://prove2.me/submissions/ba1dc574-888f-4ad8-9e5d-98133826f9e2

import Mathlib
import Definitions.hex_3e.hex_28.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_RefLinked
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_f3.hex_ce.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_DegreeTautologicalLineProjectiveLine
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_b4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightPowerSumOneZeroStatement
import Definitions.hex_2a.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TestPolynomialShiftTotalStatement
import Definitions.hex_a7.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagVarietyBoundaryDimensionDropStatement
import Definitions.hex_ea.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FlagHeightTestBound
import Theorems.hex_32.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_half_log_det_le
import Theorems.hex_11.hex_8c.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_fibClass_homog
import Theorems.hex_10.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_dimN_eq
import Theorems.hex_12.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hhFl_muR
import Theorems.hex_7d.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_testDeg_eq
import Theorems.hex_7c.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_degree_count
import Theorems.hex_3d.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_Top_HhTestProof_hhFl_test
import Theorems.hex_3a.hex_5f.Thm_GlobalTheory_T_flag_height_power_sum_one_zero
import Theorems.hex_b8.hex_61.Thm_GlobalTheory_T_flag_variety_boundary_dimension_drop
import Theorems.hex_ff.hex_c6.Thm_GlobalTheory_T_test_polynomial_shift_total
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
namespace GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
theorem _root_.solution : GroundTheory.Heights₂.Heights.LowerBoundFree.GrassmannianHeightZTwo.Statement → PB.Inputs →
    ∀ II : IntersectionSystem, IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ)
      [Nonempty Ψ] (j : ℕ), 1 ≤ j → j < N → HhTestBound j (hhFl Ψ N II) := by
  intro hZ2 _ II hII Ψ _ _ N _ j hj hjN
  have hN : 2 ≤ N := by omega
  obtain ⟨hT, hdeg, -, -⟩ := GlobalTheory.T.test_polynomial_shift_total Ψ N j hj hjN
  have hA : IsArithVar (GroundTheory.Heights₂.Heights.LowerBoundFree.PFl Ψ N) (dimFl Ψ N + 1) := by
    have := (GlobalTheory.T.flag_variety_boundary_dimension_drop Ψ N hN).1
    rwa [GroundTheory.Heights₂.Heights.antisymDegree, Nat.choose_two_right] at this
  have hkill : ∀ τ (Q : RP Ψ N), Q.IsHomogeneous (dimFl Ψ N) → hhFl Ψ N II (pk τ 1 * Q) = 0 :=
    fun τ Q hQ => GlobalTheory.T.flag_height_power_sum_one_zero II hII Ψ N τ Q hN hA hQ
  have hn : dimX Ψ N j ≠ 0 := by
    have h1 : 0 < Fintype.card Ψ := Fintype.card_pos
    have h2 : 0 < N - j := by omega
    exact (Nat.mul_pos h1 (Nat.mul_pos (by omega) h2)).ne'
  obtain ⟨d, hf⟩ := fibClass_homog (Ψ := Ψ) (N := N) j
  have hd := degree_count hn hT hdeg hf
  have hJ := testDeg_eq (Ψ := Ψ) (N := N) j
  have hJ0 : 0 < GroundTheory.Heights₂.Heights.LowerBoundFree.Jint Ψ N j ((-1) ^ dimX Ψ N j) := by
    rw [hJ] at hdeg
    exact_mod_cast hdeg
  have hb := hZ2 II Ψ N j ((-1) ^ dimX Ψ N j) (((min j (N - j) : ℕ) : ℝ) / 2 * Real.log ((N : ℝ) + 1))
    hII.1 hN hj (by omega) hJ0
    (fun Z hZ => half_log_det_le (by omega) Z hZ)
  rw [HhTestBound, hhFl_test II hkill hf hd, hhFl_muR, hJ]
  rw [dimN_eq] at hb
  refine hb.trans (le_of_eq ?_)
  push_cast
  ring
end GlobalTheory.CompanionTheory.Ar.Top.HhTestProof
