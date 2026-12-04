-- Prove2me | solution 1 for GlobalTheory.OnCoord.eOp_classSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:44.899401+00:00
-- url     : https://prove2.me/submissions/a7cdc34b-41b9-46ca-9e2c-7f7af7531944

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_78.hex_10.Thm_GlobalTheory_OnCoord_thG_good
import Theorems.hex_49.hex_ed.Thm_GlobalTheory_OnCoord_sign_at_base_place_eq_embedding
import Theorems.hex_f3.hex_1f.Thm_GlobalTheory_OnCoord_adForm_injective
import Theorems.hex_f4.hex_57.Thm_GlobalTheory_OnCoord_adForm_eOp
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f4.hex_3c.Thm_GlobalTheory_OntoChain_j_thetaOp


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
theorem _root_.solution {s : ℕ} (hOk : A.fam.Ok s) (hM : R.IsModels) (hP : R.IsThP) (hU : R.LUnif) (hS : R.LStable F)
    (hZ : R.LRatZ F) (h5 : R.LTheta F) (hr : R.LRatTh F) (i : Fin D.R.m) (t : T0) (a : D.what₂.LL)
    {θ : (Fin (srcDim A i t F.P0 F.ψ0⁻¹) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL)}
    (hθ : IsClassSum R i t F.P0 F.ψ0⁻¹ (D.what₂.embLL a) θ) (x : Fin (srcDim A i t F.P0 F.ψ0⁻¹) → D.what₂.LL) :
    (R.FW i).eOp (fun g => (idemOf A.X).coeff g)
      (θ (((A.MtCSD i t).lvlOp (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹ (idemOf A.X)).mulVec x)) = a • thetaOp R F i t x := by
  apply adForm_injective hM hU i
  have h1 : adForm R i (a • thetaOp R F i t x) = D.what₂.embLL a • adForm R i (thetaOp R F i t x) := by
    unfold adForm
    rw [map_smulₛₗ, map_smul, sign_at_base_place_eq_embedding R]
  rw [adForm_eOp hU, hθ, map_smul, h1]
  refine congrArg _ ((hP.thG i t _).symm.trans (congrArg (R.HW i (sg0 D A)).e ?_))
  exact (thG_good hOk hM hS hZ i t x).trans (OntoChain.j_thetaOp h5 hr i t x).symm
end GlobalTheory.OnCoord
