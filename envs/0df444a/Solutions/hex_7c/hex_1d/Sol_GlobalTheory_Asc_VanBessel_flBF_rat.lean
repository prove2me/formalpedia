-- Prove2me | solution 1 for GlobalTheory.Asc.VanBessel.flBF_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:03:26.394482+00:00
-- url     : https://prove2.me/submissions/8f2f9bae-2d07-430b-85ff-e3547ead9aba

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_ee.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldingBasePointFourierJacobiGroupStatement
import Definitions.hex_31.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalUnitarySubgroupCountableDiscreteFundDomaStatement
import Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemidirectHaarMeasureFundamentalDomainStatement
import Definitions.hex_a4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagSubgroupsClosedNormalCocompactStatement
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousFlatMapWeilRepresentationJointStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_e7.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnfoldedBesselJacobiKernelLaws
import Definitions.hex_66.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodThetaLiftUnfolding
import Definitions.hex_c0.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiBesselGroupsClosedHaarProductStatement
import Definitions.hex_3f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicInfFinSplitPeriodsUnimodularStatement
import Definitions.hex_fb.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselMeanPeriodConvergesContinuousStatement
import Definitions.hex_2c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselToJacobiFlatMapEquivariantStatement
import Definitions.hex_03.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselLevelUnfoldingCharacterAndFlatMapStatement
import Definitions.hex_53.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralStripEqZeroOfRealModulationVanishingStatement
import Definitions.hex_de.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryQuotientHeightOrthogonalSumComparableStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousMeanVanishingOnStripsAtOneStatement
import Definitions.hex_47.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicStripSetMeasurableReadOnRealPartStatement
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftUnfoldingIntegratedOverFamilyStatement
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_55.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsBesselToFourierJacobi
import Theorems.hex_34.hex_90.Thm_GlobalTheory_Asc_VanBessel_flBF_theta
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_fb.hex_b2.Thm_GlobalTheory_CharLaws_psiBes_rat
import Theorems.hex_1d.hex_65.Thm_GlobalTheory_MixPer_Decomp_mem_jacGrp_iff
import Theorems.hex_5a.hex_fe.Thm_GlobalTheory_MixPer_psiFlag_eq
import Theorems.hex_00.hex_93.Thm_GlobalTheory_RowLev_Red_map_one
import Theorems.hex_e9.hex_9c.Thm_GlobalTheory_T_besselToJacobiFlatMap_equivariant
import Theorems.hex_f3.hex_7e.Thm_GlobalTheory_T_unfolding_base_point_fourierJacobi_group
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_ac.hex_68.Thm_GlobalTheory_UnfKer_jacT_rat
import Theorems.hex_7d.hex_db.Thm_GlobalTheory_UnfKer_zEll_rat
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
noncomputable section
open GlobalTheory GlobalTheory.Asc GlobalTheory.Asc.VanBessel
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {ρ : ℕ} {B : BesL D ρ} {J : JacL D ρ} (s : StBF ψ B J)
namespace GlobalTheory.Asc.VanBessel
theorem _root_.solution {Ψ : WO B.V J.W → ℂ} (hΨ : IsThetaFunO ψ B.V J.W Ψ) {γ : GA D J.W}
    (hγ : γ ∈ GQ J.W ⊓ jacGrp J.d) : flBF s (s.om (1, γ) Ψ) 0 = flBF s Ψ 0 := by
  obtain ⟨n, hn, h', rfl⟩ := (GlobalTheory.MixPer.Decomp.mem_jacGrp_iff J.d).1 hγ.2
  obtain ⟨hnQ, hh'⟩ := ((GlobalTheory.T.unfolding_base_point_fourierJacobi_group D J.W J.W₀ ρ J.d).2.2.2.2.2 n hn h').1 hγ.1
  have hψ := s.weil.std.1
  have hΞ := flBF_theta s hΨ
  have hy : yZero B.V₀ ρ (vecB B.o B.ζ) ∈ ratMx D B.V₀.rank ρ := neg_mem (GlobalTheory.UnfKer.zEll_rat _ _ _)
  rw [← map_one (embA B.d B.o), GlobalTheory.T.besselToJacobiFlatMap_equivariant D ψ ρ B J s Ψ hΨ 1 n hn h', psiFlag_eq,
    GlobalTheory.CharLaws.psiBes_rat ψ J.d hψ.2.2.1 1 0 hnQ,
    star_one, one_smul, Prod.mk_one_one, map_one, Prod.mk_one_one, map_one, Module.End.one_apply, opA,
    GlobalTheory.UnfKer.jacT_rat hψ J.d B.V₀ hy hnQ (s.weil₀.om_pres _ _ hΞ), s.weil₀.om_aut 1 (one_mem _) h' hh' _ hΞ]
end GlobalTheory.Asc.VanBessel
