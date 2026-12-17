-- Prove2me | solution 1 for GlobalTheory.RowOneCos.inBig_bf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:57:41.557751+00:00
-- url     : https://prove2.me/submissions/b545a8a8-bc45-4e17-85e1-1be95437687b

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_07.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepIntegrandBesselPeriodInvariantProof
import Definitions.hex_7a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapHandedFunctionVanishingPeriodInvariant
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlaces
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_61.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewiseStatement
import Definitions.hex_d3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSeStatement
import Definitions.hex_65.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitNormVectorsOneOrbitSelfDualLatticeSplitStatement
import Definitions.hex_4f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForallStatement
import Definitions.hex_1c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsHeisenbergTranslationLawStatement
import Definitions.hex_8c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProofStatement
import Definitions.hex_b8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFirstStepFlatMapSupportAllStatement
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicEqComponentAtPlaceMulOffPlaceStatement
import Definitions.hex_d7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicTrivialAtPlacesSubgroupAntitoneStatement
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingOrbitMemParabolicMulStabiliserStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InBigFb
import Theorems.hex_c4.hex_2e.Thm_GlobalTheory_RowOneCos_flatBF_src_ne
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b1.hex_28.Thm_Formalism_FourierDecayAlt_P_NormBallVolumes_one_mem
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_15.hex_38.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mt_one
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_c5.hex_c6.Thm_GlobalTheory_AdjLawPf_mt_one
import Theorems.hex_4b.hex_f2.Thm_GlobalTheory_AnisoMean_mt_one
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_7e.hex_bb.Thm_GlobalTheory_FinPlLoc_mt_one
import Theorems.hex_1a.hex_7f.Thm_GlobalTheory_FinPl_HandInvPf_om_mul
import Theorems.hex_bd.hex_96.Thm_GlobalTheory_FinPl_PlacesAdeles_mt_one
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b4.hex_cb.Thm_GlobalTheory_LeviRes_mt_one
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_RatSubst_mt_one
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
import Theorems.hex_87.hex_3d.Thm_GlobalTheory_T_besselToJacobiFirstStepFlatMapSupport_all
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_12.hex_96.Thm_GlobalTheory_UnipMean_om_mul
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_24.hex_c2.Thm_PI_PolynomialProperness_GN_one_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.FinPl GlobalTheory.FinPl.HandInvPf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowOneCos
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.RowOneCos
theorem _root_.solution {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J) {LV : Lat B.V} {LV₀ : Lat B.V₀} {LW : Lat J.W}
    {LW₀ : Lat J.W₀} {P : Pl D → Prop} (good : ∀ v, P v → GoodBF ψ B J LV LV₀ LW LW₀ v) (unr : ∀ v, P v → UnrAt s v)
    (sd : IsSelfDualC J.W LW) {Φ : WO B.V J.W → ℂ} (hΦ : Vac ψ B.V J.W LV LW P Φ) {g : GA D B.V} {h : GA D J.W}
    (hg : InBig B.V (besGrp B.d B.o) LV P g) (hne : flatBF s (s.om (g, h) Φ) ≠ 0) : InBig J.W (jacGrp J.d) LW P h := by
  obtain ⟨r, hr, -, g', hg', κ, hκ, rfl⟩ := hg
  obtain ⟨h1, h2⟩ := GlobalTheory.T.besselToJacobiFirstStepFlatMapSupport_all D ψ ρ B J s LV LV₀ LW LW₀ P good unr sd Φ hΦ
  refine (h2 g' hg').1 h (flatBF_src_ne s (s.weil.om_pres _ _ hΦ.1) hr ?_)
  have e : s.om (r * g' * κ, h) Φ = s.om (r, 1) (s.om (g', h) (s.om (κ, 1) Φ)) := by
    rw [← om_mul, ← om_mul, one_mul, mul_one]
  rwa [e, h1 κ 1 hκ ⟨one_mem _, fun y _ => by rw [mt_one, Matrix.one_mulVec]⟩] at hne
end GlobalTheory.RowOneCos
