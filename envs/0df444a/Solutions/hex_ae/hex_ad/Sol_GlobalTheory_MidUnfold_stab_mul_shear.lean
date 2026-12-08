-- Prove2me | solution 1 for GlobalTheory.MidUnfold.stab_mul_shear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:15:54.422137+00:00
-- url     : https://prove2.me/submissions/1476c812-60cc-4507-b960-dc8275918ac2

import Mathlib
import Definitions.hex_73.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarFundamentalDomainOneFlagTwo
import Definitions.hex_05.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReconfiguredTripleCompatibility
import Definitions.hex_b5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactFundamentalSet
import Definitions.hex_57.hex_d8.Def_Development_AutomorphicArithmetic_LocalEmbeddings_SemiUnfold
import Definitions.hex_85.hex_06.Def_Development_AutomorphicArithmetic_LocalEmbeddings_MidUnfold
import Theorems.hex_ed.hex_cb.Thm_GlobalTheory_MidUnfold_shearHom_apply
import Theorems.hex_b5.hex_2a.Thm_GlobalTheory_Mem_VolExists_mat_mul
import Theorems.hex_8a.hex_ae.Thm_GlobalTheory_SwapShearLines_inv_mulVec_of
import Theorems.hex_d5.hex_90.Thm_GlobalTheory_SwapShearLines_pair_incV
import Theorems.hex_f1.hex_68.Thm_GlobalTheory_ThK_FlagSemi_mem_unip
import Theorems.hex_2d.hex_fc.Thm_GlobalTheory_VolPairExists_mat_mul
import Theorems.hex_72.hex_07.Thm_P2M_GlobalTheory_LeviPlaneSection_cA_inclR__eaa8f29c5d21
import Theorems.hex_e6.hex_ba.Thm_P2M_GlobalTheory_SwapShearLines_cA_inclR__dc5b1ee4975f
import Theorems.hex_48.hex_63.Thm_P2M_GlobalTheory_SwapShearLines_incM_mulVec__da9821fb18d2
import Theorems.hex_2a.hex_e6.Thm_P2M_GlobalTheory_SwapShearLines_incM_mul__baa9dce910cc
import Theorems.hex_88.hex_b0.Thm_P2M_GlobalTheory_SwapShearLines_incV_add__dbe5ebb222ce
import Theorems.hex_0e.hex_c4.Thm_P2M_GlobalTheory_SwapShearLines_incV_smul__65d391018bb7
import Theorems.hex_97.hex_8e.Thm_P2M_GlobalTheory_SwapShearLines_incV_sub__6bd2bd1fd15f
import Theorems.hex_f1.hex_a9.Thm_P2M_GlobalTheory_SwapShearLines_incV_zero__5c3cc7161013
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
theorem _root_.solution {u : UA σ W.J} (hu : u ∈ stabY σ W H' H₂) (c : Multiplicative (AE F E)) :
    mat (u * shearHom hF hS hn c) *ᵥ incV F (H'.ι *ᵥ H₂.x) = incV F (H'.ι *ᵥ H₂.x) + c.toAdd • incV F H'.x := by
  rw [mat_mul, ← mulVec_mulVec, shearHom_apply, (hn _).2.1, mulVec_add, mulVec_smul, hu.2, (mem_unip.1 hu.1).1]
end GlobalTheory.MidUnfold
