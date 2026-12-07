-- Prove2me | solution 1 for GlobalTheory.ChainLiftEquiv.actL_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:08:34.797907+00:00
-- url     : https://prove2.me/submissions/ec202cfa-0e81-43c0-a0f5-caa6fd902fd1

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
import Theorems.hex_22.hex_d3.Thm_GlobalTheory_ChainLiftEquiv_lift_zero
import Theorems.hex_68.hex_6a.Thm_Formalism_IndefR_Lev_level_action_spec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
theorem _root_.solution (t : T0) (g0 : G0 R.Pg D.R.r) (κ : GA D (Yc D 0))
    (hκ : IsLevelLift (Yc D 0) (R.βY 0) (R.datYt t 0 R.triv) g0 κ) (f : GA D (Yc D 0) → ℂ)
    (hT : HasType (Yc D 0) (R.βY 0) (R.dat0 R.triv) f) (x : GA D (Yc D 0)) :
    actL (Yc D 0) (R.βY 0) (R.dat0 R.triv) g0 f x =
      (levChi (Yc D 0) (R.βY 0) (flagL (R.datYt t 0 R.triv)) κ)⁻¹ * f (x * κ) := by
  have h0 := lift_zero R t g0 κ hκ
  have h1 := level_action_spec (V := Yc D 0) (β := R.βY 0) (L := R.dat0 R.triv) hT ⟨κ, h0.1⟩ κ h0.1 x
  exact h1.trans (congrArg (fun c : ℂ => c⁻¹ * f (x * κ)) h0.2.symm)
end GlobalTheory.ChainLiftEquiv
