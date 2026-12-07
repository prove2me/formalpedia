-- Prove2me | solution 1 for GlobalTheory.ChainLiftEquiv.th_of_thDn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:31.028246+00:00
-- url     : https://prove2.me/submissions/bf4a752d-7bc6-480e-9fa6-85ed6fd83bdc

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_56.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftLowestKTypeCompatibility
import Definitions.hex_bf.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActionPreservesPrincipalFlagMultiplic
import Definitions.hex_86.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaLiftTranslateOfKernelFixed
import Definitions.hex_f1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicitySpaceEqZeroOfApplyNonzeroTensorZero
import Definitions.hex_a4.hex_be.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelCharactersRamificationLevelPlaces
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_d8.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExistStatement
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_ee.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LastStepVectorLiftPairFlagLevelCharactersStatement
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainCompositeLiftIntertwinesFiniteGroupActions
import Theorems.hex_7e.hex_66.Thm_GlobalTheory_ChainLiftEquiv_thDn_type
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_74.hex_e7.Thm_GlobalTheory_ProjComm_proj_comm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_8c.hex_2d.Thm_GlobalTheory_RealWeil_Osc_proj_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ChainLiftEquiv
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)
namespace GlobalTheory.ChainLiftEquiv
theorem _root_.solution (h : R.toLevCh.Is A.μ0) (hr : R.grp_record) (hE : R.models_HE) (hg : R.models_gE) (hT : R.chain_Th)
    (t : T0) (g : G) (y y' : (R.HX t).H) (hact : ∀ v : (R.MY 0).Vec, R.thDn t y' (PiTensorProduct.tprod ℂ v) =
      actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) (R.thDn t y (PiTensorProduct.tprod ℂ v))) :
    R.Th t y' = R.gE g (R.Th t y) := by
  refine hE.1 (MultilinearMap.ext fun v => ?_)
  have e1 : R.HE.e (R.Th t y') v = R.e0 (R.thDn t y' (PiTensorProduct.tprod ℂ v)) :=
    congrArg (fun T : MMap (R.MY 0) => T v) (hT t y')
  have e2 : R.HE.e (R.Th t y) v = R.e0 (R.thDn t y (PiTensorProduct.tprod ℂ v)) :=
    congrArg (fun T : MMap (R.MY 0) => T v) (hT t y)
  have e3 : R.HE.e (R.gE g (R.Th t y)) v = actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g) (R.HE.e (R.Th t y) v) :=
    congrArg (fun T : MMap (R.MY 0) => T v) (hg g (R.Th t y))
  have e4 := (GlobalTheory.ProjComm.proj_comm R h hr).1 g _ (thDn_type R t y v)
  exact e1.trans ((congrArg R.e0 (hact v)).trans (e4.trans
    ((congrArg (actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) (R.eG g)) e2.symm).trans e3.symm)))
end GlobalTheory.ChainLiftEquiv
