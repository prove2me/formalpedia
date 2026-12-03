-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_exists_chartLatQ_le_26fc4b4518a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:25:37.123869+00:00
-- url     : https://prove2.me/submissions/69fb455a-89d1-4951-a164-4431230c05ed

import Mathlib
import Definitions.hex_3f.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDiagonalSectionDifference
import Definitions.hex_33.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsDimZero
import Definitions.hex_5b.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSerreGraded
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMultigradedHilbertPolynomial
import Definitions.hex_84.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PEventualPolynomial
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_e3.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_GradedSpanProducts
import Definitions.hex_56.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDiagonalSectionDifference
import Theorems.hex_51.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_natCast_mul_538b49626f01
import Theorems.hex_4e.hex_27.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_sw_equiv_9a60da47c65c
import Theorems.hex_3b.hex_69.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_chart_mem_0c0a8991b863
import Theorems.hex_7d.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_pc_le_valueSpan_29a3e5e2f6ed
import Theorems.hex_60.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DiagonalSectionDifference_prod_neg_mul_0c6acdd58ff8
import Theorems.hex_20.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_EventualPolynomial_proof_d71a9f72ffb5
import Theorems.hex_b1.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbFnValueSpan_proof_c08ea4c65cf4
import Theorems.hex_4f.hex_37.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_MultigradedHilbertPolynomial_proof_7a4174071d37
import Theorems.hex_81.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionsDimZero_proof_864e016f3310
import Theorems.hex_ad.hex_df.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SerreGraded_proof_9a25c772c89f
import Theorems.hex_c4.hex_80.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ShiftDegreePolynomial_proof_f1b5a78ce660
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_12.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_ObjectsChow_GenericFibreDim_proof_78a7cae5f150


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [CharZero Ω]
open Classical
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
theorem _root_.solution (y : (Σ k, ι k) → Ω) (hrel : ∃ c : ∀ k, ι k, ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → chartLatQ y ((n : ℤ) • (1 : K → ℤ)) 1 ≤ valueSpan y (fun _ => n) := by
  obtain ⟨c0, hc0⟩ := hrel
  have hw : ∃ j, sw y j ≠ 0 :=
    ⟨Fintype.equivFin _ c0, by rw [sw_equiv]; exact Finset.prod_ne_zero_iff.2 fun k _ => hc0 k⟩
  obtain ⟨n₀, hn₀⟩ := SerreGraded.proof Ω _ 1 (sw y) (fun _ => 0) (fun _ => 1) hw
  refine ⟨n₀, fun n hn s hs => ?_⟩
  have hloc : ∀ c : ∀ k, ι k, ∃ N : ℕ, 0 < N ∧ ∃ D : ℕ,
      (∀ k, y ⟨k, c k⟩ ≠ 0) → (N : Ω) * s * segre y c ^ D ∈ pc (sw y) (n + D) := by
    intro c
    by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
    · obtain ⟨N, hN, D, hD⟩ := chart_mem y c hc (hs c hc)
      refine ⟨N, hN, D, fun _ => ?_⟩
      have h := hD (n + D) (Nat.le_add_left _ _)
      rw [mul_assoc, prod_neg_mul y c hc n D s] at h
      rwa [mul_assoc]
    · exact ⟨1, one_pos, 0, fun h => absurd h hc⟩
  choose N hN D hD using hloc
  have hM : 0 < ∏ c, N c := Finset.prod_pos fun c _ => hN c
  have hmem : ((∏ c, N c : ℕ) : Ω) * s ∈ pc (sw y) n := by
    refine hn₀ n hn _ fun j hj => ?_
    have hjc : sw y j = segre y ((Fintype.equivFin (∀ k, ι k)).symm j) := rfl
    have hc : ∀ k, y ⟨k, ((Fintype.equivFin (∀ k, ι k)).symm j) k⟩ ≠ 0 := fun k h0 =>
      hj (by rw [hjc, segre]; exact Finset.prod_eq_zero (Finset.mem_univ k) h0)
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ ((Fintype.equivFin (∀ k, ι k)).symm j))
    refine ⟨D ((Fintype.equivFin (∀ k, ι k)).symm j), ?_⟩
    have h := pc_natCast_mul _ m (hD _ hc)
    rw [hjc, hm]
    convert h using 1
    push_cast; ring
  have hV := pc_le_valueSpan y n hmem
  have hM0 : ((∏ c, N c : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have e : s = ((∏ c, N c : ℕ) : ℚ)⁻¹ • (((∏ c, N c : ℕ) : Ω) * s) := by
    rw [Algebra.smul_def, ← mul_assoc, map_inv₀, map_natCast, inv_mul_cancel₀ hM0, one_mul]
  rw [e]
  exact Submodule.smul_mem _ _ hV
end GroundTheory.Heights₂.Heights.HilbertSamuel.DiagonalSectionDifference
