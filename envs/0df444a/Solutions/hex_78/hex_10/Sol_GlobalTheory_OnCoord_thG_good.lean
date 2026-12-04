-- Prove2me | solution 1 for GlobalTheory.OnCoord.thG_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:14:41.833293+00:00
-- url     : https://prove2.me/submissions/7e1e04c4-b945-498a-96ee-c474d12c36b3

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_cc.hex_7a.Thm_GlobalTheory_OnCoord_thG_eq_zero
import Theorems.hex_33.hex_b7.Thm_GlobalTheory_OnCoord_jVx_sub
import Theorems.hex_e6.hex_b9.Thm_Formalism_L2_DIV_CSD_I_apply
import Theorems.hex_c7.hex_a9.Thm_Formalism_L2_DIV_CyclotomicLifting_hform_eq_csum
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
import Theorems.hex_5c.hex_cf.Thm_GlobalTheory_OnCoord_orth_good_sub_proj
import Theorems.hex_a1.hex_3b.Thm_GlobalTheory_OntoChain_blockHyp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OnCoord
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Cx
open GlobalTheory.FormTies GlobalTheory.OnTies
open GlobalTheory.OntoChain (coordMap thetaMat thetaOp liftLvl liftSub supLat Mir mirIncl uni mirToGL)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.OnCoord
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (hM : R.IsModels) (hS : R.LStable F) (hZ : R.LRatZ F) (i : Fin D.R.m) (t : T0)
    (x : Fin (srcDim A i t F.P0 F.ψ0⁻¹) → D.what₂.LL) :
    R.thG i t (jVx R i t (srcForm A i t F.P0 F.ψ0⁻¹
      (((A.MtCSD i t).lvlOp (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹ (idemOf A.X)).mulVec x))) =
    R.thG i t (jVx R i t ((A.fam.L i t).toF (liftLvl F) (liftSub R F i t)
      (((A.fam.L i t).lPr (liftLvl F) (liftSub R F i t)).mulVec x))) := by
  refine sub_eq_zero.1 ((map_sub (R.thG i t) _ _).symm.trans ((congrArg (R.thG i t) (jVx_sub i t _ _).symm).trans ?_))
  refine thG_eq_zero hM hZ i t _ fun z hz => ?_
  have h := orth_good_sub_proj (OntoChain.blockHyp (F := F) hOk i t) (Z := liftSub R F i t)
    (fun g => hS.2 i t (Sum.inr g)) x ⟨z, hz, rfl⟩
  rw [CyclotomicLifting.hform_eq_csum, CSD.I_apply, CSD.I_apply, map_sub] at h
  unfold BlockDat.fE at h
  rw [← Matrix.mulVec_mulVec] at h
  refine Eq.trans (congrArg₂ (fun a b => (A.MtCSD i t).csum a b) ?_ rfl) h
  exact congrArg Subtype.val ((A.MtCSD i t).basis.equivFun.symm_apply_apply z).symm
end GlobalTheory.OnCoord
