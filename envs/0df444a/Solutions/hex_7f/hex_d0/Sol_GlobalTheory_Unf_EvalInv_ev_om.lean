-- Prove2me | solution 1 for GlobalTheory.Unf.EvalInv.ev_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-11T04:58:14.311584+00:00
-- url     : https://prove2.me/submissions/03e050a0-d7cc-4155-bf0d-e2b2364c6ce1

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_ee.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroupStatement
import Definitions.hex_c1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleMixedModelBaseValueEquivariantStatement
import Definitions.hex_27.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMixedCoordinatesContinuousBoundedSupNormStatement
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientParaStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomainStatement
import Definitions.hex_a4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompactStatement
import Definitions.hex_c9.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctionsStatement
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProductStatement
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_91.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HomSymplecticHalfFormAlgebraicLawsContinuous
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInva
import Theorems.hex_3d.hex_9f.Thm_GlobalTheory_Unf_EvalInv_om_mul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_9d.hex_67.Thm_GlobalTheory_AdjLawPf_mt_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_cc.hex_26.Thm_GlobalTheory_Ker_Grp_mt_mul
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_LeviRes_mt_mul
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul
import Theorems.hex_82.hex_00.Thm_GlobalTheory_MixModel_HypDec_levi_jX
import Theorems.hex_27.hex_d0.Thm_GlobalTheory_MixModel_HypDec_nB_jX
import Theorems.hex_b8.hex_f1.Thm_GlobalTheory_MixModel_HypDec_nC_jX
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_49.hex_88.Thm_GlobalTheory_MixPer_flag_jacobi_structure
import Theorems.hex_c8.hex_b3.Thm_GlobalTheory_MixPer_jacT_levi_mul
import Theorems.hex_8d.hex_0d.Thm_GlobalTheory_MixPer_yZero_mul
import Theorems.hex_0b.hex_0d.Thm_GlobalTheory_SplitCharTrivial_mt_mul
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
import Theorems.hex_ff.hex_25.Thm_GlobalTheory_T_doubleMixedModel_baseValue_equivariant
import Theorems.hex_12.hex_96.Thm_GlobalTheory_UnipMean_om_mul
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.EvalInv
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ}
variable {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)
variable {om' : Om B.V₀ J.W} (hom : IsWeilDatumO ψ B.V₀ J.W s.χV s.χW om')
include hom
namespace GlobalTheory.Unf.EvalInv
theorem _root_.solution {Ψ : WO B.V J.W → ℂ} (hΨ : IsThetaFunO ψ B.V J.W Ψ) (u : UX D ρ) (h₀ : GA D B.A) {n : GA D J.W}
    (hn : n ∈ flagN J.d) (h' : GA D J.W₀) :
    ev s (s.om (embA B.d B.o h₀, n * J.d.emb0 h') Ψ) (mt J.W (n * J.d.emb0 h') ⬝ (J.d.jX ⬝ u.1.1)) =
      s.om₀ (B.o.emb (h₀, 1), 1) (opA ψ J.d B.o B.ζ s.om₀ n h' (ev s Ψ (J.d.jX ⬝ u.1.1))) := by
  have dec := flag_jacobi_structure D J.W J.W₀ ρ J.d
  obtain ⟨v, hv, b, c, rfl⟩ := (dec.1 n).1 hn
  have hr : J.d.nB b * J.d.nC c ∈ radX J.d := (dec.2.1 _).2 ⟨b, c, rfl⟩
  have e1 : mt J.W (J.d.levi v * (J.d.nB b * J.d.nC c) * J.d.emb0 h') ⬝ (J.d.jX ⬝ u.1.1) =
      xZero J.d ⬝ ((⟨v, hv⟩ : UX D ρ) * u).1.1 := by
    rw [← Matrix.mul_assoc, mt_mul, mt_mul, mt_mul, Matrix.mul_assoc _ _ J.d.jX, J.d.wittDecomp_anisotropicEmbedding_inclX,
      Matrix.mul_assoc _ _ J.d.jX, Matrix.mul_assoc _ _ J.d.jX, J.d.nC_jX, J.d.nB_jX, J.d.levi_jX, Matrix.mul_assoc]
    rfl
  have e2 := (GlobalTheory.T.doubleMixedModel_baseValue_equivariant D ψ ρ B J s om' hom _
    (s.weil.om_pres (embA B.d B.o h₀, J.d.nB b * J.d.nC c * J.d.emb0 h') _ hΨ)).2 ((⟨v, hv⟩ : UX D ρ) * u) ⟨v, hv⟩
  rw [inv_mul_cancel_left, ← om_mul, one_mul, ← mul_assoc,
    (GlobalTheory.T.doubleMixedModel_baseValue_equivariant D ψ ρ B J s om' hom _ hΨ).1 u h₀ _ hr h'] at e2
  rw [e1, opA, jacT_levi_mul ψ J.d B.V₀ _ (yZero_mul _ _ hv)]
  exact e2
end GlobalTheory.Unf.EvalInv
