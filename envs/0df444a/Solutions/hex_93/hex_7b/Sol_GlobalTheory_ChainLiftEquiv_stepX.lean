-- Prove2me | solution 1 for GlobalTheory.ChainLiftEquiv.stepX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:56:32.652504+00:00
-- url     : https://prove2.me/submissions/6ab9152e-f466-4523-8ba8-a11a0d6fde09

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
import Theorems.hex_75.hex_03.Thm_GlobalTheory_ChainLiftEquiv_step
import Theorems.hex_ff.hex_36.Thm_GlobalTheory_ChainLiftEquiv_smul_eq_of
import Theorems.hex_b4.hex_6c.Thm_GlobalTheory_ChainLiftEquiv_exists_shift
import Theorems.hex_91.hex_20.Thm_GlobalTheory_ChainLiftEquiv_toMap_left
import Theorems.hex_88.hex_f1.Thm_GlobalTheory_ChainLiftEquiv_toMap_shift
import Theorems.hex_89.hex_a4.Thm_Formalism_IndefR_Lev_levChi_ne_zero
import Theorems.hex_bf.hex_fc.Thm_GlobalTheory_FiniteFock_om_pureTensorO_of_finite
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_37.hex_04.Thm_GlobalTheory_T_lastVector_lift_pair_flagLevel_characters
import Theorems.hex_04.hex_19.Thm_GlobalTheory_ThetaProjEquiv_integral_shift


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
theorem _root_.solution (h : R.toLevCh.Is A.μ0) (hM : R.IsModels) (hC : R.IsChain) (t : T0)
    (hS : SchurMult R.θ (R.MY (D.R.m - 1)) (levS _ (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) R.triv))
      (levChi _ (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) R.triv)) (R.νY t (D.R.m - 1)) (R.fdY t (D.R.m - 1)))
    (g0 : G0 R.Pg D.R.r) (κ : GA D (Yc D (D.R.m - 1))) (κ' : GA D D.sp.X')
    (hκ : IsLevelLift (Yc D (D.R.m - 1)) (R.βY (D.R.m - 1)) (R.datYt t (D.R.m - 1) R.triv) g0 κ)
    (hκ' : IsLevelLift D.sp.X' R.βX (R.datXt t) g0 κ') (y y' : (R.HX t).H)
    (hy : ∀ h, (R.HX t).e y' h =
      (levChi D.sp.X' R.βX (flagL (R.datXt t)) κ')⁻¹ • (R.HX t).e y (h * (finHom D.sp.X').rangeRestrict κ')) :
    IsShift R t (D.R.m - 1) κ (R.ioX t ((R.cX.toMap R.prX ∘ₗ (R.HX t).e).rangeRestrict y))
      (R.ioX t ((R.cX.toMap R.prX ∘ₗ (R.HX t).e).rangeRestrict y')) := by
  have ha := inv_ne_zero (levChi_ne_zero (V := Yc D (D.R.m - 1)) (β := R.βY (D.R.m - 1))
    (flagL (R.datYt t (D.R.m - 1) R.triv)) κ)
  have hv := smul_eq_of ha (GlobalTheory.T.lastVector_lift_pair_flagLevel_characters R h hM.inf hC.ωX hC.vX t g0 κ κ' hκ hκ')
  have hpt := GlobalTheory.FiniteFock.om_pureTensorO_of_finite R.ψ R.θ (Yc D (D.R.m - 1)) D.sp.X' _ _ (R.ωX t) hM.inf (hC.ωX t)
    _ _ _ _ _ (hC.ptX t) κ hκ.1 κ' hκ'.1 _ hv
  exact step R.ψ R.θ hM.inf _ _ (R.ωX t) (hC.ωX t) (R.MY (D.R.m - 1)) _ _ (R.ptX t) (hC.ptX t) R.ItX (hC.ItX t).ne
    (R.νY t (D.R.m - 1)) (R.fdY t (D.R.m - 1)) (hM.νY' t).1.1 (hM.νY' t).2 hS (R.νX t) (R.fdX t) _
    (toMap_left R hM.HX t) (R.ioX t) (hC.ioX t) κ κ' _ _ ha hpt
    (GlobalTheory.ThetaProjEquiv.integral_shift _ R.βX (R.datXt t) g0 κ' hκ' _ (hM.νX t).1.1 _ (hM.νX t).2)
    (exists_shift R hM.inf t (D.R.m - 1) g0 κ hκ) _ _
    (toMap_shift R.cX hM.cX R.prX κ' hκ'.1 _ (levChi_ne_zero (V := D.sp.X') (β := R.βX) (flagL (R.datXt t)) κ') _ _ hy)
end GlobalTheory.ChainLiftEquiv
