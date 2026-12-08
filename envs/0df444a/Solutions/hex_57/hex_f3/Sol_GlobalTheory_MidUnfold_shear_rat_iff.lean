-- Prove2me | solution 1 for GlobalTheory.MidUnfold.shear_rat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T01:51:21.597118+00:00
-- url     : https://prove2.me/submissions/50db5280-96a6-439f-af9f-d2f158464f89

import Mathlib
import Definitions.hex_73.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainOneFlagTwo
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibility
import Definitions.hex_b5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSet
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
import Definitions.hex_85.hex_06.Def_Development_AutomorphicArithmetic_LocalEmbeddings_MidUnfold
import Theorems.hex_ed.hex_cb.Thm_GlobalTheory_MidUnfold_shearHom_apply
import Theorems.hex_bd.hex_d6.Thm_GlobalTheory_MidUnfold_shear_coef
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_SwapShearLines_inv_mulVec_of
import Theorems.hex_d5.hex_90.Thm_GlobalTheory_SwapShearLines_pair_incV
import Theorems.hex_1c.hex_ee.Thm_GlobalTheory_ThK_FlagSemi_mem_ratU_iff
import Theorems.hex_06.hex_8b.Thm_GlobalTheory_UnipCocptForm_key
import Theorems.hex_72.hex_07.Thm_P2M_GlobalTheory_LeviPlaneSection_cA_inclR__eaa8f29c5d21
import Theorems.hex_e6.hex_ba.Thm_P2M_GlobalTheory_SwapShearLines_cA_inclR__dc5b1ee4975f
import Theorems.hex_48.hex_63.Thm_P2M_GlobalTheory_SwapShearLines_incM_mulVec__da9821fb18d2
import Theorems.hex_2a.hex_e6.Thm_P2M_GlobalTheory_SwapShearLines_incM_mul__baa9dce910cc
import Theorems.hex_88.hex_b0.Thm_P2M_GlobalTheory_SwapShearLines_incV_add__dbe5ebb222ce
import Theorems.hex_0e.hex_c4.Thm_P2M_GlobalTheory_SwapShearLines_incV_smul__65d391018bb7
import Theorems.hex_97.hex_8e.Thm_P2M_GlobalTheory_SwapShearLines_incV_sub__6bd2bd1fd15f
import Theorems.hex_f1.hex_a9.Thm_P2M_GlobalTheory_SwapShearLines_incV_zero__5c3cc7161013
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ConeSmallMidJB
noncomputable section
open GlobalTheory GlobalTheory.MidUnfold
open Matrix GlobalTheory.ThK.FlagSemi
open GlobalTheory.SwapShearLines (incM_mulVec' incM_mul' inv_mulVec_of pair_incV incV_add' incV_smul' incV_sub' incV_zero' cA_inclR')
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d d₁ e : ℕ}
variable {W : Spc F E d} {J₁ : Matrix (Fin d₁) (Fin d₁) E} {H' : Plane E d d₁} {H₂ : Plane E d₁ e}
  {π : Matrix (Fin d₁) (Fin d) E} (hF : IsFrame σ W.J J₁ H' π) (hS : Spans F H₂)
  {nn : AE F E → UA σ W.J} (hn : IsShear H' H₂ nn)
variable (hxy : form σ W.J H'.x H'.y = 1) (ho : form σ W.J (H'.ι *ᵥ H₂.x) H'.y = 0)
include hxy ho
namespace GlobalTheory.MidUnfold
theorem _root_.solution (hr : ∀ c : E, nn (inclR (F := F) (AF F) c) ∈ ratU σ W.J) : ∀ n ∈ stabY σ W H' H₂, ∀ h,
    n * shearHom hF hS hn h ∈ ratU σ W.J ↔ n ∈ ratU σ W.J ∧
      h ∈ AddSubgroup.toSubgroup (inclR (F := F) (E := E) (AF F)).toAddMonoidHom.range := by
  intro n h1 h
  have key : h ∈ AddSubgroup.toSubgroup (inclR (F := F) (E := E) (AF F)).toAddMonoidHom.range →
      shearHom hF hS hn h ∈ ratU σ W.J := by
    rintro ⟨c, hc⟩
    have hc' : inclR (F := F) (AF F) c = h.toAdd := hc
    rw [shearHom_apply, ← hc']
    exact hr c
  refine ⟨fun hm => ?_, fun hm => mul_mem hm.1 (key hm.2)⟩
  obtain ⟨A, hA⟩ := (mem_ratU_iff _).1 hm
  have h2 := shear_coef hF hS hn hxy ho h1 h
  rw [← hA, incM_mulVec', pair_incV] at h2
  have h3 : h ∈ AddSubgroup.toSubgroup (inclR (F := F) (E := E) (AF F)).toAddMonoidHom.range := ⟨_, h2⟩
  exact ⟨(mul_mem_cancel_right (key h3)).1 hm, h3⟩
end GlobalTheory.MidUnfold
