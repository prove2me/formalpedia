-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Chain.Frames.psiN_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:21:08.689592+00:00
-- url     : https://prove2.me/submissions/a9c8b410-ca00-41ef-9e2c-e57c93378995

import Mathlib
import Definitions.hex_10.hex_ea.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IsOrthSplit
import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsGLSubmatrix
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesExistG2OfStandardLattices
import Definitions.hex_37.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfCocompact
import Definitions.hex_ca.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryUnimodularExistsFundamentalDomain
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_5e.hex_31.Def_Development_AutomorphicSpectrum_Definitions_TwistedFlags_WittDecompositionZeroSectionEmbedEqOne
import Theorems.hex_57.hex_1f.Thm_GlobalTheory_CompanionTheory_Chain_psiBes_conj
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_CompanionTheory_Chain_Frames_emb_even
import Theorems.hex_2c.hex_94.Thm_GlobalTheory_CompanionTheory_Chain_Frames_conj_mem_grpN
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_MixModel_OrthDec_emb_jB
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_5a.hex_fe.Thm_GlobalTheory_MixPer_psiFlag_eq
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mi MeasureTheory NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Doubling
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Chain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.CompanionTheory.Chain.Frames
variable (F : Frames D)
variable {j : ℕ} (hj : j < D.R.m) (ψ : AddChar (AF D.host.F) ℂ)
include hj
namespace GlobalTheory.CompanionTheory.Chain.Frames
theorem _root_.solution (h : GA D (D.sp.X j)) {n : GA D (D.sp.Y j)} (hn : n ∈ F.grpN j) :
    F.psiN ψ j (F.emb j h * n * (F.emb j h)⁻¹) = F.psiN ψ j n := by
  have hn' := F.conj_mem_grpN hj h hn
  by_cases he : Even j
  · rw [F.psiN_even_eq hj ψ he hn, F.psiN_even_eq hj ψ he hn', F.emb_even hj he]
    refine psiBes_conj _ ψ _ _ _ ?_ n
    have e := (orthogonalDecompLineSum D j).emb_jB h⁻¹ 1
    rw [mt_one, Matrix.mul_one] at e
    rw [← map_inv, vecB, ratV_mulVec, Matrix.mulVec_mulVec]
    exact congrArg (· *ᵥ _) e
  · rw [F.psiN_odd_eq hj ψ he hn, F.psiN_odd_eq hj ψ he hn', F.emb_odd hj he, psiFlag_eq, psiFlag_eq]
    refine psiBes_conj _ ψ _ _ _ ?_ n
    have e : ratV (0 : Fin (D.sp.X j).rank → D.host.E) = 0 := funext fun _ => map_zero _
    rw [e, Matrix.mulVec_zero]
end GlobalTheory.CompanionTheory.Chain.Frames
