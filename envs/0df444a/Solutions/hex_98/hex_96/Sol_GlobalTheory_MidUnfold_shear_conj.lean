-- Prove2me | solution 1 for GlobalTheory.MidUnfold.shear_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T01:06:39.949486+00:00
-- url     : https://prove2.me/submissions/7ee1a181-3570-4390-8020-910101e4f65e

import Mathlib
import Definitions.hex_73.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainOneFlagTwo
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibility
import Definitions.hex_b5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSet
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
import Definitions.hex_85.hex_06.Def_Development_AutomorphicArithmetic_LocalEmbeddings_MidUnfold
import Theorems.hex_ed.hex_cb.Thm_GlobalTheory_MidUnfold_shearHom_apply
import Theorems.hex_f5.hex_04.Thm_GlobalTheory_MidUnfold_shear_mem
import Theorems.hex_ae.hex_ad.Thm_GlobalTheory_MidUnfold_stab_mul_shear
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_60.hex_39.Thm_GlobalTheory_GLDoubling_shear_mem
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_9f.hex_4b.Thm_GlobalTheory_Orb_IsGroupCoord_inv_mem
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_SwapShearLines_inv_mulVec_of
import Theorems.hex_d5.hex_90.Thm_GlobalTheory_SwapShearLines_pair_incV
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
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
namespace GlobalTheory.MidUnfold
theorem _root_.solution (u : UA σ W.J) (hu : u ∈ stabY σ W H' H₂) (c : Multiplicative (AE F E)) :
    shearHom hF hS hn c * u * (shearHom hF hS hn c)⁻¹ ∈ stabY σ W H' H₂ := by
  have hm : ∀ c, shearHom hF hS hn c ∈ unip σ W H' := fun c => shear_mem hS hn _
  refine ⟨mul_mem (mul_mem (hm c) hu.1) (inv_mem (hm c)), ?_⟩
  rw [← map_inv, mul_assoc, mat_mul, ← mulVec_mulVec, stab_mul_shear hF hS hn hu, mulVec_add, mulVec_smul,
    shearHom_apply, (hn _).1, (hn _).2.1, toAdd_inv, neg_smul, add_neg_cancel_right]
end GlobalTheory.MidUnfold
