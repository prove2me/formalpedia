-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.fourth_identity_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:19:31.887515+00:00
-- url     : https://prove2.me/submissions/7c3cd5d0-9038-4c93-a135-ba717f2716ca

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_26.hex_0e.Thm_Formalism_FourierDecayAlt_P_MAx3_gL_cont
import Theorems.hex_b0.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx3_dwW_meas
import Theorems.hex_11.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx3_F_plusWord_letters_plus
import Theorems.hex_8d.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx3_R_plusWord_letters_plus
import Theorems.hex_b7.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_pos
import Theorems.hex_51.hex_ad.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_th_meas
import Theorems.hex_51.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_gs_int
import Theorems.hex_0d.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_ee_rep
import Theorems.hex_00.hex_94.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_ptMat_listsum
import Theorems.hex_b5.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_jbox_facts
import Theorems.hex_da.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_inGw
import Theorems.hex_14.hex_4d.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_listsum_ptMat
import Theorems.hex_53.hex_14.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_memLp_finsum
import Theorems.hex_6c.hex_a9.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_part_unif
import Theorems.hex_65.hex_f3.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4_kap__cont_cefc7af7619b
import Theorems.hex_94.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_gx_true_bound
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_dom_bound
import Theorems.hex_08.hex_f4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_cont_integrand
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_cf.hex_30.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_add
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_1f.hex_08.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPolyS_add
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_65.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_add
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_0d.hex_25.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_add
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_bc.hex_01.Thm_Formalism_FourierDecayAlt_P_analytic_laws


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.MA.I4'Q := by
  intro P l L j lam α β Lb c Ntot hH w hw hl ε hε
  have hOK := hH.1.1
  have hTTp : 0 < P.TT := mul_pos hOK.T_pos hOK.T'_pos
  have hTT := hTTp.le
  have hL := hH.1.2.2.2.1
  have hLaw := Formalism.FourierDecayAlt.P.analytic_laws P.r P.TT hTT
  refine ⟨fun Y _ s => MAx3.I4.gs_int hH w hl ε hε Y s, ?_⟩
  have hJc : IsCompact (MAx3.I4.Jbox α β Lb w.length) := isCompact_Icc
  have hfacts : ∀ Y ∈ MAx3.I4.Jbox α β Lb w.length, (∀ p ∈ w, Lb ≤ Y - p) ∧ Y ∈ Set.Icc α β ∧
      Y + 1 ∈ Set.Icc α β ∧ 2 < Lb := fun Y hY => MAx3.I4.jbox_facts c hH w hw hl hY
  obtain ⟨BA, hBA, hBA0, hBAb⟩ := MAx3.I4.part_unif hH w hl false _ hJc
  obtain ⟨BR, hBR, hBR0, hBRb⟩ := MAx3.I4.part_unif hH w hl true _ hJc
  obtain ⟨ts, hts, hee⟩ := MAx3.I4.ee_rep hL hLaw l (wordP w) (MAx3.R.plusWord_letters_plus w)
  obtain ⟨E, hE⟩ := MAx3.I4.listsum_ptMat hTTp hL hLaw _ hJc (MAx3.I4.Gw P (wordP w))
    (fun Y hY => MAx3.I4.inGw hH w (hfacts Y hY).2.1 (hfacts Y hY).1 (hfacts Y hY).2.2.2) ts hts
  have hpt : ∀ (Y : ℝ) q i i', ptMat P ((frW P l L w).ee (Y : ℂ)) q i i' =
      (ts.map fun t => t.1 (Y : ℂ) * ptMat P t.2 q i i').sum := fun Y q i i' =>
    (congrArg (fun b => ptMat P b q i i') (hee (Y : ℂ))).trans (MAx3.I4.ptMat_listsum ts (Y : ℂ) q i i')
  have hgx : ∀ Y ∈ MAx3.I4.Jbox α β Lb w.length, ∀ q a,
      ‖gL P l L w Y (Xw P l L (ju P j) w) q a‖ * MAx3.I4.Dabs q ^ (w.length + 1) ≤ MAx3.I4.BdF BA BR E a q := by
    intro Y hY q a
    rcases a with ⟨_ | _, i⟩
    · exact hBAb Y hY q i
    · have hR := hBRb Y hY q i
      simp only [if_true] at hR
      exact MAx3.I4.gx_true_bound hL w Y _ q i BA BR E _ (pow_nonneg (MAx3.I4.Dabs_pos hTT q).le _) hR
        (fun i' => hBAb Y hY q i') (fun i' => by rw [hpt]; exact ((hE q i i').1 Y hY).trans (le_abs_self _))
  have hkc : ∀ a : Bool × Iota P w.length, ContinuousOn (MAx3.I4.kap' P l w a.1 a.2) (MAx3.I4.Jbox α β Lb w.length) :=
    fun a Y hY => (MAx3.I4.kap'_cont hH w a.1 a.2 (hfacts Y hY).1 (hfacts Y hY).2.1 (hfacts Y hY).2.2.2).continuousWithinAt
  choose K hK using fun a => hJc.exists_bound_of_continuousOn (hkc a)
  have hσ : ((w.length + 1 : ℕ) : ℝ) ≤ 4 * (Ntot : ℝ) := by
    have : w.length + 1 ≤ Ntot := by omega
    have h2 : ((w.length + 1 : ℕ) : ℝ) ≤ Ntot := by exact_mod_cast this
    nlinarith [(Nat.cast_nonneg Ntot : (0 : ℝ) ≤ Ntot)]
  show ContinuousOn (fun Y : ℝ => ∫ ω, LE.th ε (4 * Ntot) (Gq P ω) *
    LE.sq (baseQ P) (dwW P l (Y :: w)) (gL P l L w Y (Xw P l L (ju P j) w)) ω ∂(mu0 P.r P.TT))
    (MAx3.I4.Jbox α β Lb w.length)
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun q => ∑ a : Bool × Iota P w.length, |K a| * (ε⁻¹) ^ (w.length + 1) * (MAx3.I4.BdF BA BR E a q) ^ 2)
    ?_ ?_ ?_ ?_
  · intro Y hY
    exact ((MAx3.I4.th_meas ε _).mul (Finset.measurable_sum _ fun a _ => (MAx3.dwW_meas P l (Y :: w) a).mul
      ((MAx3.gL_cont P l L w Y _ a).measurable.norm.pow_const 2))).aestronglyMeasurable
  · intro Y hY
    refine Filter.Eventually.of_forall fun q => ?_
    exact MAx3.I4.dom_bound hTT ε hε hσ K (MAx3.I4.BdF BA BR E) _ (fun a => hK a Y hY) (fun a => hgx Y hY q a)
  · refine integrable_finset_sum _ fun a _ => ?_
    have hBd : MemLp (MAx3.I4.BdF BA BR E a) 2 (mu0 P.r P.TT) := by
      rcases a with ⟨_ | _, i⟩
      · exact hBA i
      · exact (hBR i).add ((MAx3.I4.memLp_finsum _ _ fun i' _ => hBA i').const_mul |E|)
    exact hBd.integrable_sq.const_mul _
  · refine Filter.Eventually.of_forall fun q => ?_
    exact MAx3.I4.cont_integrand hL w _ hkc ts (fun i i' => (hE q i i').2) (fun Y i i' => hpt Y q i i')
end Formalism.FourierDecayAlt.P
