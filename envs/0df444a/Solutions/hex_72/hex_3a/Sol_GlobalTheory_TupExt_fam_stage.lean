-- Prove2me | solution 1 for GlobalTheory.TupExt.fam_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T12:37:56.827764+00:00
-- url     : https://prove2.me/submissions/9e3511f9-ffd0-488c-868b-fb0ddf5449e8

import Mathlib
import Definitions.hex_e1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasTuplesOfLaws
import Definitions.hex_43.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelsExt
import Definitions.hex_c0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntValuationEqOfMem
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_06.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSideV
import Theorems.hex_18.hex_85.Thm_GlobalTheory_TupExt_exists_sideX
import Theorems.hex_54.hex_76.Thm_GlobalTheory_TupExt_exists_sideV
import Theorems.hex_87.hex_44.Thm_Formalism_DivisionValues_ValuationRepresentative_gramR_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_7f.Thm_Formalism_IndefR_Links_exists_cond
import Theorems.hex_fd.hex_fd.Thm_Formalism_L2_Col_CharT_WeilTied_ok
import Theorems.hex_57.hex_3d.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SR
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_a8.hex_7f.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b3
import Theorems.hex_a9.hex_18.Thm_Formalism_MainNotions_S_TieN_JtOrbOKN_ok
import Theorems.hex_b4.hex_24.Thm_GlobalTheory_Dict_ZGeo_roots
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupExt
open GlobalTheory.BigOn.Exp.TwConj
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T N : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {V : NewLev D N}
set_option maxHeartbeats 2000000
namespace GlobalTheory.TupExt
theorem _root_.solution (hS : SideLev) {F : Face D A} (hC : GlobalTheory.Hk3.Core R F) (hL' : (extL R.toLevCh V).Is (.inl A.μ0))
    (hV : ∀ n, TwLev R (V.xiH n) (V.xi n) (V.Q n) (V.xiR n)) : ∃ (X : NewFam A N) (Y : NewReal R V X), FamC Y := by
  choose SR actR opR BR a1 a2 a3 using fun n => exists_sideX hS hC hL' n (hV n)
  choose SL actL opL BL b1 b2 b3 using fun i n => exists_sideV hS hC hL' i n (hV n)
  choose mu hmu using fun i n P => exists_cond (1 : D.what₂.LLˣ) ((hV n).muVal i P)
  refine ⟨⟨okOf R V, mu, SR, actR, opR, SL, actL, opL⟩, newRealOfSideData BR BL, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (t | n)
    · exact (by with_unfolding_all exact (hC.grp.red_R t :))
    · exact (by with_unfolding_all exact (a1 n :))
  · rintro i (t | n)
    · exact (by with_unfolding_all exact (hC.grp.red_L i t :))
    · exact (by with_unfolding_all exact (b1 i n :))
  · intro g c c' ht
    refine ⟨ht.ranks, ht.v0, ht.tauL_ok, ht.pl_inj, ht.q, ht.S_fin, ?_, ht.gramR_eq, ht.mapR, ht.mapL, ?_, ?_⟩
    · rintro (t | n)
      · exact (by with_unfolding_all exact (ht.ok t :))
      · exact fun _ => Iff.rfl
    · rintro (t | n)
      · exact (by with_unfolding_all exact (ht.coefR t :))
      · exact (by with_unfolding_all exact (a2 n _ _ _ _ _ (ht.coefR A.μ0) :))
    · rintro i (t | n)
      · exact (by with_unfolding_all exact (ht.coefL i t :))
      · exact (by with_unfolding_all exact (b2 i n _ _ _ _ _ (ht.coefL i A.μ0) :))
  · rintro (t | n)
    · exact (by with_unfolding_all exact (hC.fam.roots t :))
    · exact fun PP h => h.elim (fun h => hC.fam.roots A.μ0 PP (Or.inl h)) ((hV n).roots PP)
  · rintro (t | n)
    · exact (by with_unfolding_all exact (hC.fam.degR t :))
    · exact (by with_unfolding_all exact (a3 n :))
  · rintro i (t | n)
    · exact (by with_unfolding_all exact (hC.fam.degL i t :))
    · exact (by with_unfolding_all exact (b3 i n :))
  · rintro i (t | n)
    · exact (by with_unfolding_all exact (hC.fam.muVal i t :))
    · exact (by with_unfolding_all exact (hmu i n :))
end GlobalTheory.TupExt
