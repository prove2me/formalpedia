-- Prove2me | solution 1 for GlobalTheory.ThLoc.LocJets.shape_paired_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:24:01.795919+00:00
-- url     : https://prove2.me/submissions/2bb5c36a-19a8-476a-9373-e5a5c243d0ab

import Mathlib
import Definitions.hex_42.hex_c6.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementH
import Definitions.hex_75.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementJ
import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_5d.hex_bb.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_MkLeOfDenseRange
import Definitions.hex_d3.hex_01.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_HasSubstBlock
import Definitions.hex_43.hex_f7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_GramFrameCompositionMvExpFact
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_f4.hex_3f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MulRing
import Definitions.hex_e1.hex_22.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_LocNormFreeProof
import Definitions.hex_4f.hex_9e.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Inertia
import Definitions.hex_68.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_AgreeOnAdjoin
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Definitions.hex_16.hex_12.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFrameEOf
import Definitions.hex_01.hex_8b.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_Tensor
import Definitions.hex_36.hex_d7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenFinal
import Definitions.hex_0e.hex_1d.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_NormLtOne
import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_f1.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OrthogonalShapeOneLetter
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Definitions.hex_24.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_IntegralOperatorTwoOrthogonal
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_0b.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_OfClosedInt
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
import Definitions.hex_93.hex_0a.Def_Formalism_GaussJetBounds_FinalB
import Definitions.hex_c1.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FourthPowerTheta
import Theorems.hex_49.hex_92.Thm_GlobalTheory_ThLoc_LocJets_data
import Theorems.hex_b4.hex_9b.Thm_GlobalTheory_ThLoc_LocJets_jets_comb
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_66.hex_69.Thm_Formalism_L2_Th1_B_KFin_norm_two
import Theorems.hex_2c.hex_dd.Thm_Formalism_L2_Th1_B_KKer_norm_two
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_96.hex_91.Thm_Formalism_L2_Th1_D_GaussNormEstimates_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_81.hex_d1.Thm_Formalism_L2_Th1_Top_CAux_d_ne
import Theorems.hex_3d.hex_da.Thm_Formalism_L2_Th1_Top_CAux_frame
import Theorems.hex_bb.hex_63.Thm_Formalism_L2_Th1_Top_CAux_ne_two
import Theorems.hex_d6.hex_23.Thm_Formalism_L2_Th1_Top_CAux_norm_two
import Theorems.hex_1d.hex_11.Thm_Formalism_L2_Th1_Top_CMDatum_proof
import Theorems.hex_d1.hex_c2.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_two
import Theorems.hex_de.hex_f0.Thm_Formalism_L2_Th1_Top_ShapeCM_of
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_c0.hex_ce.Thm_PI_UnitaryGroupMassFormula_UnimodLocStd_smulHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] PI.UnitaryGroupMassFormula.UnimodLocStd.smulHom_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.Th1.H
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.LocJets
open scoped ComplexConjugate
open Formalism.L2.Th1.GD
open Formalism.L2.Th1.Top (IsLatH phC thetaZ)
open Formalism.L2.Th1.E (IntCurve curveL Unif)
open Formalism.L2.Th1.A (logSer expSer)
open Formalism.L2.Th1.G (linSub toZ phSum betaPair)
open Formalism.G (unitBall)
open Formalism.DworkPowerSeriesWeights (JetsIntegral jetPair jetPairPoly minorProd)
open Formalism.L2.Th1.CM (omegaK)
open Formalism.L2.Th1.Top.CAux
namespace GlobalTheory.ThLoc.LocJets
theorem _root_.solution (hT : TensStd) (hG : GramTransfer) (hI : IotaOK) (hF : FrameCompose) (hS : ShapeLin) :
    ShapeLoc := by
  intro a₀ b₀ c₀ dK ha hdK lam hlam hcmok n _ _ h Λ hsd hst θ hθ p _ hd ι hW hLN κx _ r t N hr hN hpN ht
    J _ v H _ _ N0 N1 A u th q hth hPF
  obtain ⟨-, hmod, hcm⟩ := data ha hdK lam hlam hcmok
  obtain ⟨hlp, hu, hph0⟩ := frame (cmL a₀ b₀ dK ha hdK lam hlam) ι hW
  have hSh := (Formalism.L2.Th1.Top.ShapeCM_of Formalism.L2.Th1.Top.CMDatum_proof) dK _ hmod hcm p hd ι hW
  have h2 : p ≠ 2 := ne_two hmod hd
  obtain ⟨g₁, ε, hiso, hidx, hidx', hε, hten⟩ := hLN
  obtain ⟨hv, hA, hq, hid⟩ := hPF
  obtain ⟨D, q0, hD, hq0, hfac, hgram⟩ :=
    hG a₀ b₀ c₀ dK ha hdK lam hlam hcmok n h Λ g₁ hiso p ι hidx J v hv
  have hθn := (hI dK hmod p ι).1
  generalize ι (Complex.I * ((Real.sqrt dK : ℝ) : ℂ)) = θ₀ at hgram hθn
  obtain ⟨Cm, q1, hCm, hq1, hfacC, hgramC⟩ :=
    hF ℂ_[p] (Fin 4 × n) n J ((Bool × H) × Fin N0 × Fin N1)
      (fun w w' => ι (g₁.symm (Pi.single w' 1) w)) D (fun i j => ι (v j i))
      (fun j k => ι (hOK (cmL a₀ b₀ dK ha hdK lam hlam) h (v j) (v k))) θ₀ q0 A hD hq0 hA hfac hgram
  have hd0 : 0 < ‖(dK : ℂ_[p])‖ := norm_pos_iff.mpr (d_ne hmod)
  have hθpos : 0 < ‖θ₀‖ := by
    rw [hθn]
    exact Real.rpow_pos_of_pos hd0 _
  have hθ0 : θ₀ ≠ 0 := norm_pos_iff.mp hθpos
  have hquot : ‖th / θ₀‖ ≤ 1 := by
    rw [norm_div, div_le_one hθpos, hθn]
    exact hth
  have hq' : ∀ x y : Fin 4 × ((Bool × H) × Fin N0 × Fin N1),
      ‖q1 x y + (if x.1 = y.1 then (th / θ₀) * q x.2 y.2 else 0)‖ ≤ 1 := by
    intro x y
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq1 x y) ?_)
    split_ifs
    · rw [norm_mul]
      exact mul_le_one₀ hquot (norm_nonneg _) (hq _ _)
    · simp
  have hgram' : ∀ x y : Fin 4 × ((Bool × H) × Fin N0 × Fin N1), ∑ w, Cm w x * Cm w y =
      (if x.1 = y.1 ∧ x.2.1.2 = y.2.1.2 ∧ x.2.2 = y.2.2 ∧ x.2.1.1 ≠ y.2.1.1 then u x.2.1.2 else 0)
        + θ₀ * (q1 x y + (if x.1 = y.1 then (th / θ₀) * q x.2 y.2 else 0)) := by
    intro x y
    rw [hgramC x y]
    by_cases hxy : x.1 = y.1
    · have e := hid x.2 y.2
      simp only [RingEquiv.coe_toRingHom] at e
      simp only [hxy, if_true, true_and]
      rw [e]
      field_simp
      ring
    · simp only [hxy, if_false, false_and, add_zero]
  have key : ∀ k, ∃ sg : MvPowerSeries ((Bool × H) × Fin N0 × Fin N1) ℂ_[p], JetsIntegral sg ∧
      linSub (frameM (ι : ℂ →+* ℂ_[p]) v A)
        (MvPowerSeries.map (ι : ℂ →+* ℂ_[p]) (taylorMv (opU (matH h) (t k) θ))) =
      Formalism.DworkPowerSeriesWeights.mvExp ((-(Formalism.L2.Th1.C.jet (logSer (curveL p (cmL a₀ b₀ dK ha hdK lam hlam) ι))
        (phC p (cmL a₀ b₀ dK ha hdK lam hlam) ι) 2)) • betaPair H N0 N1 u) * sg := by
    intro k
    obtain ⟨G, hGi, hGe⟩ := hT a₀ b₀ c₀ dK ha hdK lam hlam hcmok n h Λ hsd hst θ hθ p h2 ι hW g₁ ε hiso hidx
      hidx' hε hten (t k) N hN hpN (ht k)
    exact hS ℂ_[p] _ _ _ dK hlp hu hph0 hSh (d_ne hmod) (norm_two h2) n _ _ G hGi hGe H N0 N1
      (frameM (ι : ℂ →+* ℂ_[p]) v A) Cm u θ₀ _ hCm hfacC hθn.le hq' hgram'
  choose sg hsg he using key
  refine ⟨hSh.1, ∑ k, MvPowerSeries.C (r k) * sg k, jets_comb r sg hr hsg, ?_⟩
  unfold thetaLin
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [he k]
  ring
end GlobalTheory.ThLoc.LocJets
