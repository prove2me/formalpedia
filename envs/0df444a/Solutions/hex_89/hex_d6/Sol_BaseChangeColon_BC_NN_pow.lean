-- Prove2me | solution 1 for BaseChangeColon.BC.NN_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:22:06.078046+00:00
-- url     : https://prove2.me/submissions/382a5133-d089-47bd-92e0-152e38d7afae

import Mathlib
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_5f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PLocCyclePos
import Definitions.hex_b1.hex_f0.Def_Development_WeilBound_CoreStatements_IdealCycleValues_OfIdealCycleNe
import Theorems.hex_15.hex_4a.Thm_BaseChangeColon_BC_dim_mono
import Theorems.hex_75.hex_3f.Thm_BaseChangeColon_BC_cycEval_eq_zero
import Theorems.hex_02.hex_c8.Thm_BaseChangeColon_BC_homog_C
import Theorems.hex_e1.hex_3b.Thm_BaseChangeColon_BC_le_colon
import Theorems.hex_4b.hex_4e.Thm_BaseChangeColon_BC_NN_add
import Theorems.hex_ff.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_full_5416d4f8697b
import Theorems.hex_56.hex_65.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_full_27b78af63e63
import Theorems.hex_a5.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_full_3c31a3970a42
import Theorems.hex_8a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_full_ee704963d4c9
import Theorems.hex_50.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_full_0c66abb922ae
import Theorems.hex_74.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_full_9be0f785df3c
import Theorems.hex_58.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_full_387bac3abff8
import Theorems.hex_cf.hex_82.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_full_76382d88c543
import Theorems.hex_53.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_full_d76226a470e7
import Theorems.hex_4b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_full_6946d5894041
import Theorems.hex_48.hex_46.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_full_79815419df15
import Theorems.hex_ee.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_full_1343954b1686
import Theorems.hex_b9.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_full_2b57b4d2e6f6
import Theorems.hex_36.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_full_d5706813b6b6
import Theorems.hex_23.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_full_d5874b23092e
import Theorems.hex_88.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_full_cc691bbcb599
import Theorems.hex_cf.hex_27.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_full_7edb3c42e515
import Theorems.hex_a6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_full_691111804308
import Theorems.hex_98.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_full_f4fcd26110e0
import Theorems.hex_bb.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_full_2dc75e0b6f64
import Theorems.hex_7e.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_full_e4a37910a9db
import Theorems.hex_cb.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_full_168c8be204f7
import Theorems.hex_1c.hex_36.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_full_2a840cdbfb6a
import Theorems.hex_b6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_full_5651e788a99f
import Theorems.hex_61.hex_59.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_full_a6913b264424
import Theorems.hex_5b.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_full_79502d829842
import Theorems.hex_84.hex_39.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_full_2db4fff2cfec
import Theorems.hex_5b.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_full_9f97c7a61be3
import Theorems.hex_ff.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_full_8fe07c1aa7fb
import Theorems.hex_db.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_full_e8abe55b867c
import Theorems.hex_d7.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_full_47011ebc762b
import Theorems.hex_0c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_full_2811bc85ebb5
import Theorems.hex_36.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_full_77390cb64252
import Theorems.hex_d3.hex_94.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_full_bee9ac9009be
import Theorems.hex_96.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_full_07a10348de93
import Theorems.hex_b8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_full_dd96a1e44d7a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
namespace BaseChangeColon.BC
theorem _root_.solution (hϖ : Irreducible ϖ) {d : ℕ} {J : Ideal (MRing ι O)} (hJ : IsMultiHomogIdeal J)
    (hd : ringKrullDim (MRing ι O ⧸ J) < ((d + 1 + Fintype.card K : ℕ) : WithBot ℕ∞)) (e : ℕ)
    (he : C ϖ ^ e ∈ J)
    (hk : ∀ k < e, ∀ g, C ϖ ^ k * g ∈ J → g ∈ J ⊔ Ideal.span {C ϖ}) (bs : Fin d → K → ℤ) :
    NN J bs = e * NN (J ⊔ Ideal.span {C ϖ}) bs := by
  have h : ∀ j ≤ e, NN J bs = j * NN (J ⊔ Ideal.span {C ϖ}) bs + NN (J.colon {C ϖ ^ j}) bs := by
    intro j hj
    induction j with
    | zero =>
      have : J.colon {C ϖ ^ 0} = J := by
        ext y; rw [Submodule.mem_colon_singleton]; simp
      rw [this]; simp
    | succ j ih =>
      have hh : IsMultiHomogIdeal (J.colon {C ϖ ^ j}) :=
        ColonMultiHomog.full O K ι J _ 0 hJ (by rw [← C_pow]; exact homog_C _)
      have h1 := NN_add hϖ hh ((dim_mono (le_colon J _)).trans_lt hd) (homog_C ϖ) bs
      have h2 : J.colon {C ϖ ^ j} ⊔ Ideal.span {C ϖ} = J ⊔ Ideal.span {C ϖ} := by
        refine le_antisymm (sup_le (fun y hy => ?_) le_sup_right) (sup_le_sup_right (le_colon J _) _)
        rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hy
        exact hk j (by omega) y hy
      have h3 : (J.colon {C ϖ ^ j}).colon {C ϖ} = J.colon {C ϖ ^ (j + 1)} := by
        ext y
        simp only [Submodule.mem_colon_singleton, smul_eq_mul, mul_assoc, pow_succ']
      rw [ih (by omega), h1, h2, h3]
      push_cast
      ring
  have h1 : J.colon {C ϖ ^ e} = ⊤ := by
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    exact he
  have h2 : NN (⊤ : Ideal (MRing ι O)) bs = 0 :=
    cycEval_eq_zero fun W hW => absurd (top_le_iff.1 hW.1.2) hW.1.1.ne_top
  rw [h e le_rfl, h1, h2, add_zero]
end BaseChangeColon.BC
