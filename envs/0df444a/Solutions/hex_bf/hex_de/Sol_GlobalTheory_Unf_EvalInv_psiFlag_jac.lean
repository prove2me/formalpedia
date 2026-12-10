-- Prove2me | solution 1 for GlobalTheory.Unf.EvalInv.psiFlag_jac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T09:48:31.533611+00:00
-- url     : https://prove2.me/submissions/cbec9a38-a9f5-481a-a73b-eef9c1fb5b56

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
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_58.hex_ea.Thm_GlobalTheory_AdelicLatMove_mt_mul
import Theorems.hex_9d.hex_67.Thm_GlobalTheory_AdjLawPf_mt_mul
import Theorems.hex_9d.hex_b9.Thm_GlobalTheory_BesselChar_mt_mul
import Theorems.hex_67.hex_b6.Thm_GlobalTheory_BesselCompare_mt_mul
import Theorems.hex_fb.hex_b2.Thm_GlobalTheory_CharLaws_psiBes_rat
import Theorems.hex_59.hex_d9.Thm_GlobalTheory_CharLaws_psiFlag_conj
import Theorems.hex_cc.hex_26.Thm_GlobalTheory_Ker_Grp_mt_mul
import Theorems.hex_4d.hex_2d.Thm_GlobalTheory_LeviRes_mt_mul
import Theorems.hex_ec.hex_d7.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_f3.hex_07.Thm_GlobalTheory_MixModel_mt_mul
import Theorems.hex_49.hex_88.Thm_GlobalTheory_MixPer_flag_jacobi_structure
import Theorems.hex_5a.hex_fe.Thm_GlobalTheory_MixPer_psiFlag_eq
import Theorems.hex_58.hex_4a.Thm_GlobalTheory_MixPer_psiFlag_mul
import Theorems.hex_0b.hex_0d.Thm_GlobalTheory_SplitCharTrivial_mt_mul
import Theorems.hex_f3.hex_7e.Thm_GlobalTheory_T_unfolding_base_point_fourierJacobi_group
import Theorems.hex_5d.hex_ef.Thm_GlobalTheory_WeilVacMove_mt_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
namespace GlobalTheory.Unf.EvalInv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {ρ : ℕ} {W W₀ : HSp D} (d : HypDec W W₀ ρ)
    {γ : GA D W} (hγ : γ ∈ GQ W) (hγ' : γ ∈ jacGrp d) {r : GA D W} (hr : r ∈ jacGrp d) :
    psiFlag ψ d (γ * r) = psiFlag ψ d r := by
  have dec := flag_jacobi_structure D W W₀ ρ d
  obtain ⟨n, hn, δ, rfl⟩ := (dec.2.2.2.1 γ).1 hγ'
  obtain ⟨m, hm, k, rfl⟩ := (dec.2.2.2.1 r).1 hr
  obtain ⟨hnq, -⟩ := ((GlobalTheory.T.unfolding_base_point_fourierJacobi_group D W W₀ ρ d).2.2.2.2.2 n hn δ).1 hγ
  have h1 : ∀ g k, psiFlag ψ d (g * d.emb0 k) = psiFlag ψ d g := fun g k => by
    rw [psiFlag, psiFlag, blockX, blockX, mt_mul, Matrix.mul_assoc, d.wittDecomp_anisotropicEmbedding_inclX]
  rw [show n * d.emb0 δ * (m * d.emb0 k) = n * (d.emb0 δ * m * (d.emb0 δ)⁻¹) * d.emb0 (δ * k) by rw [map_mul]; group,
    h1, h1, psiFlag_mul d ψ hn (dec.2.2.2.2.1 m hm δ), GlobalTheory.CharLaws.psiFlag_conj, psiFlag_eq d ψ n,
    GlobalTheory.CharLaws.psiBes_rat ψ d hψ.1.2.2.1 1 0 hnq, one_mul]
end GlobalTheory.Unf.EvalInv
