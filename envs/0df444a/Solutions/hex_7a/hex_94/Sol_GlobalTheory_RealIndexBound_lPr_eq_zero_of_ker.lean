-- Prove2me | solution 1 for GlobalTheory.RealIndexBound.lPr_eq_zero_of_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:04:47.852591+00:00
-- url     : https://prove2.me/submissions/f2e41f82-ac42-49f8-bc24-7fd819788f3c

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_25.hex_16.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_ExistsCharNotOnto
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Theorems.hex_68.hex_fb.Thm_GlobalTheory_RealIndexBound_lPr_eq_zero
import Theorems.hex_c0.hex_68.Thm_GlobalTheory_RealIndexBound_csum_eq_zero
import Theorems.hex_bd.hex_bd.Thm_Formalism_L2_DIV_CSD_isClassSum
import Theorems.hex_df.hex_d7.Thm_Formalism_L2_DIV_subspace_image_spec
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF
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
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.RealIndexBound
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory.OntoChain GlobalTheory.RealIndexBoundProbe
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
open GlobalTheory.OnTies Formalism.IndefR.Mult Formalism.IndefR.FWT
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.RealIndexBound
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (hHV : R.models_HV) (hjV : R.models_jV) (i : Fin D.R.m) (t : T0)
    (k : Fin (OntoChain.srcDim F i t) → D.what₂.LL) (hk : R.thG i t (R.jV i t (srcF F i t k)) = 0) :
    ((A.fam.L i t).lPr (liftLvl F) (liftSub R F i t)).mulVec k = 0 := by
  refine lPr_eq_zero (Z := liftSub R F i t) (blockHyp (F := F) hOk i t) k fun y' => ?_
  have hm : (A.fam.L i t).toF (liftLvl F) (liftSub R F i t) y' ∈ liftSub R F i t := by
    obtain ⟨f, hf, e⟩ : ((A.fam.L i t).zE (liftLvl F) (liftSub R F i t)).mulVec y' ∈
      (A.fam.L i t).Z0 (liftLvl F) (liftSub R F i t) := (subspace_image_spec _ _ _).2.le ⟨y', rfl⟩
    have : (A.fam.L i t).toF (liftLvl F) (liftSub R F i t) y' = f :=
      (congrArg (A.fam.L i t).S.basis.equivFun.symm e.symm).trans ((A.fam.L i t).S.basis.equivFun.symm_apply_apply f)
    exact this ▸ hf
  have := csum_eq_zero hHV hjV i t hm hk
  rw [(A.fam.L i t).S.isClassSum, BlockDat.fE, ← Matrix.mulVec_mulVec]
  exact this
end GlobalTheory.RealIndexBound
