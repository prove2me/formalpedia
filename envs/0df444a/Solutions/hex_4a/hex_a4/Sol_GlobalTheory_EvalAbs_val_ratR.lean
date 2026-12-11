-- Prove2me | solution 1 for GlobalTheory.EvalAbs.val_ratR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T05:01:17.97776+00:00
-- url     : https://prove2.me/submissions/fc5f1f11-21e1-45e2-bac2-3613965adeed

import Mathlib
import Definitions.hex_97.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_KerBF
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_95.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsQuotientIntegrableFoldUnimodular
import Definitions.hex_5b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroup
import Definitions.hex_d0.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleMixedModelBaseValueEquivariant
import Definitions.hex_38.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingEvaluationIntegrandContinuousInva
import Definitions.hex_ed.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiIntegralAbsLe
import Definitions.hex_e5.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalUnitarySubgroupCountableDiscreteFundDoma
import Definitions.hex_87.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomain
import Definitions.hex_41.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilMixedCoordinatesContinuousBoundedSupNorm
import Definitions.hex_4d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixedCoordinatesOfThetaFunctionAreThetaFunctions
import Definitions.hex_c2.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContAutRapidDecBoundedIntegrable
import Definitions.hex_d3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProduct
import Definitions.hex_bd.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentFourierJacobiGroupStructure
import Definitions.hex_cd.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulRightInvariantOfFundamentalDomain
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_88.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EvaluationFormAbsoluteConvergence
import Theorems.hex_a4.hex_be.Thm_GlobalTheory_EvalAbs_norm_theta_add
import Theorems.hex_26.hex_18.Thm_GlobalTheory_EvalAbs_yZero_mem
import Theorems.hex_2a.hex_9e.Thm_GlobalTheory_EvalAbs_incAdj_mem
import Theorems.hex_43.hex_a9.Thm_GlobalTheory_EvalAbs_val_theta
import Theorems.hex_a3.hex_02.Thm_GlobalTheory_EvalAbs_val_flag
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_fe.hex_58.Thm_GlobalTheory_MixModel_ratMx_mul
import Theorems.hex_43.hex_b5.Thm_GlobalTheory_MixModel_rat_mem
import Theorems.hex_1d.hex_65.Thm_GlobalTheory_MixPer_Decomp_mem_jacGrp_iff
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_76.hex_da.Thm_GlobalTheory_Unf_base_point
import Theorems.hex_ba.hex_03.Thm_GlobalTheory_WeilCube_val_theta
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.EvalAbs
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)
variable {om' : Om B.V₀ J.W} (hom : IsWeilDatumO ψ B.V₀ J.W s.χV s.χW om')
include hom
namespace GlobalTheory.EvalAbs
theorem _root_.solution {Ψ : WO B.V J.W → ℂ} (hΨ : IsThetaFunO ψ B.V J.W Ψ) {γ : GA D J.W} (hγ : γ ∈ GQ J.W ⊓ jacGrp J.d)
    (u : UX D ρ) :
    ‖val s (s.om (1, γ) Ψ) (mt J.W γ ⬝ (xZero J.d ⬝ u.1.1)) 0‖ = ‖val s Ψ (xZero J.d ⬝ u.1.1) 0‖ := by
  obtain ⟨hq, hj⟩ := Subgroup.mem_inf.1 hγ
  obtain ⟨n, hn, h', rfl⟩ := (Decomp.mem_jacGrp_iff J.d).1 hj
  obtain ⟨hnq, hh⟩ := ((GlobalTheory.Unf.base_point D J.W J.W₀ ρ J.d).2.2.2.2.2 n hn h').1 hq
  have h := val_flag s hom hΨ 1 hn h' u
  rw [map_one, Prod.mk_one_one, map_one, Prod.mk_one_one, map_one, Module.End.one_apply] at h
  have ht := val_theta s hΨ (xZero J.d ⬝ u.1.1)
  have hp : ptT J.d B.V₀ (yZero B.V₀ ρ (vecB B.o B.ζ)) n ∈ ratMx D J.W₀.rank B.V₀.rank :=
    ratMx_mul (rat_mem _) (ratMx_mul ((mem_GQ_iff _ _).1 (inv_mem hnq)) (incAdj_mem J.d _ (yZero_mem _ _ _)))
  rw [h, opA, jacT, Pi.smul_apply, smul_eq_mul, heisO, norm_mul, norm_mul, s.weil.std.1.2.1, s.weil.std.1.2.1, one_mul,
    one_mul, add_comm, norm_theta_add s.weil.std (s.weil₀.om_pres _ _ ht) hp,
    s.weil₀.om_aut 1 (one_mem _) h' hh _ ht]
end GlobalTheory.EvalAbs
