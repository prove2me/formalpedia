-- Prove2me | solution 1 for GlobalTheory.KeepLevel.topLift_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:32:00.461955+00:00
-- url     : https://prove2.me/submissions/b36ebc77-7787-45fa-a66e-0144687a0651

import Mathlib
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsAdelicChain
import Definitions.hex_17.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftSchurMultiplierCompatibility
import Definitions.hex_79.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ActEqTranslate
import Definitions.hex_52.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PostOnGaLMemGoodPart
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_4c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChainStatement
import Definitions.hex_50.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorLevelMultiplicitySpaceMemGoodRows
import Theorems.hex_66.hex_67.Thm_GlobalTheory_KeepLevel_mem_lvlPart_iff
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_7e.Thm_GlobalTheory_ChainEquiv_rel_ioX
import Theorems.hex_15.hex_09.Thm_GlobalTheory_FormAction_act_eq_translate
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_48.hex_09.Thm_GlobalTheory_MultFinite_schurMult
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain MeasureTheory Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR
  Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum
open scoped InnerProductSpace TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KeepLevel
open GlobalTheory.Mem GlobalTheory.Mem.Th GlobalTheory.ChainEquiv
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
namespace GlobalTheory.KeepLevel
theorem _root_.solution (hD : GlobalTheory.Published.CuspRapidDecay) (hl : R.toLevCh.Is A.μ0) (hr : R.grp_red_R) (hM : R.IsModels) (hc : R.IsChain)
    (Q : Subgroup G) (ψ : Q →* D.what₂.LLˣ) (t : T) (f : (A.MtildeCSD t).Forms)
    (hf : f ∈ lvlForms (A.MtildeCSD t) (A.leftGroupActionRight t) Q ψ) :
    topLift R t (R.jX t f) ∈ lvlPart R (levPOf R.eG D.what₂.embLL Q ψ) t (D.R.m - 1) := by
  refine (mem_lvlPart_iff _ t _ _).2 fun p => ?_
  refine (GlobalTheory.FormAction.act_eq_translate R hr hM.jX t (R.eG.symm p) f).elim fun κ h => ?_
  have hκ : IsLevelLift D.sp.X' R.βX (R.datXt t) p.1 κ :=
    (congrArg (fun g => IsLevelLift D.sp.X' R.βX (R.datXt t) g κ) (R.eG.apply_symm_apply p.1)).mp h.1
  have a : Rel R t p (D.R.m - 1) (topLift R t (R.jX t f)) (topLift R t (R.jX t ((A.fam.R t).r (R.eG.symm p) f))) :=
    rel_ioX hl hM.inf hM.νY hM.νY' hc hM.νX hM.cX hM.HX (fun _ _ _ => GlobalTheory.MultFinite.schurMult hD _ _) t p κ hκ _ _ h.2
  have e : topLift R t (R.jX t ((A.fam.R t).r (R.eG.symm p) f)) =
      (((levPOf R.eG D.what₂.embLL Q ψ).chi p : ℂˣ) : ℂ) • topLift R t (R.jX t f) :=
    (congrArg (fun z => topLift R t (R.jX t z)) (hf ⟨R.eG.symm p, p.2⟩)).trans
      ((congrArg (topLift R t) ((R.jX t).map_smulₛₗ _ f)).trans ((topLift R t).map_smul _ _))
  exact (congrArg (Rel R t p (D.R.m - 1) (topLift R t (R.jX t f))) e).mp a
end GlobalTheory.KeepLevel
