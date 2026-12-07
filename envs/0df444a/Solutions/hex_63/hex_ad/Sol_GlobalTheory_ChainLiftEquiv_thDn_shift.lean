-- Prove2me | solution 1 for GlobalTheory.ChainLiftEquiv.thDn_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:28:32.892584+00:00
-- url     : https://prove2.me/submissions/b35b7231-a4e1-4d55-b7b6-a12124b04b85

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
import Theorems.hex_04.hex_93.Thm_GlobalTheory_ChainLiftEquiv_dnFrom_rel
import Theorems.hex_81.hex_d1.Thm_GlobalTheory_ChainLiftEquiv_liftsExist_chain
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_ChainLiftEquiv_stepY
import Theorems.hex_93.hex_7b.Thm_GlobalTheory_ChainLiftEquiv_stepX
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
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
theorem _root_.solution (h : R.toLevCh.Is A.μ0) (hM : R.IsModels) (hC : R.IsChain) (t : T0)
    (hS : ∀ j, j < D.R.m → SchurMult R.θ (R.MY j) (levS _ (R.βY j) (R.datYt t j R.triv))
      (levChi _ (R.βY j) (R.datYt t j R.triv)) (R.νY t j) (R.fdY t j))
    (g0 : G0 R.Pg D.R.r) (κ' : GA D D.sp.X') (hκ' : IsLevelLift D.sp.X' R.βX (R.datXt t) g0 κ') (y y' : (R.HX t).H)
    (hy : ∀ h, (R.HX t).e y' h =
      (levChi D.sp.X' R.βX (flagL (R.datXt t)) κ')⁻¹ • (R.HX t).e y (h * (finHom D.sp.X').rangeRestrict κ'))
    (κ : GA D (Yc D 0)) (hκ : IsLevelLift (Yc D 0) (R.βY 0) (R.datYt t 0 R.triv) g0 κ) (v : SmT (R.MY 0)) (g : GA D (Yc D 0)) :
    R.thDn t y' v g = (levChi (Yc D 0) (R.βY 0) (flagL (R.datYt t 0 R.triv)) κ)⁻¹ * R.thDn t y v (g * κ) := by
  have hm : D.R.m - 1 < D.R.m := Nat.sub_lt (lt_of_lt_of_le two_pos D.R.two_le_m) one_pos
  exact dnFrom_rel (R.CC t) (R.ioY t)
    (fun j u u' => ∀ κ, IsLevelLift (Yc D j) (R.βY j) (R.datYt t j R.triv) g0 κ → IsShift R t j κ u u') (D.R.m - 1)
    (fun k hk u u' hu κ hκ => (liftsExist_chain R h t (k + 1) (Nat.add_lt_of_lt_sub hk) g0).elim fun κ₁ hκ₁ =>
      stepY R h hM hC t k (Nat.add_lt_of_lt_sub hk) (hS k (hk.trans hm)) g0 κ κ₁ hκ hκ₁ u u' (hu κ₁ hκ₁))
    _ _ (fun κ hκ => stepX R h hM hC t (hS _ hm) g0 κ κ' hκ hκ' y y' hy) κ hκ v g
end GlobalTheory.ChainLiftEquiv
