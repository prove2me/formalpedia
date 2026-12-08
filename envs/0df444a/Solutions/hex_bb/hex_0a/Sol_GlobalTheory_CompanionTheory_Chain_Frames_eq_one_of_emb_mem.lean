-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Chain.Frames.eq_one_of_emb_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:30:45.12349+00:00
-- url     : https://prove2.me/submissions/2c8afa15-816e-40c4-951f-3c8bc1e9505e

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
import Theorems.hex_0c.hex_c4.Thm_GlobalTheory_CompanionTheory_Chain_eq_one_of_levi_embedding_mem_flag
import Theorems.hex_5b.hex_8f.Thm_GlobalTheory_CompanionTheory_Chain_Frames_emb_even
import Theorems.hex_f7.hex_a7.Thm_GlobalTheory_CompanionTheory_Chain_Frames_emb_injective
import Theorems.hex_3f.hex_5b.Thm_Formalism_BasicNotions_Host_hypOdd
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a7.hex_65.Thm_GlobalTheory_AdelicU_emb_injective
import Theorems.hex_f2.hex_e8.Thm_GlobalTheory_MixModel_OrthDec_emb_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution {h : GA D (D.sp.X j)} (hh : F.emb j h ∈ F.grpN j) : h = 1 := by
  by_cases he : Even j
  · apply F.emb_injective hj
    rw [F.emb_even hj he] at hh
    rw [F.emb_even hj he, eq_one_of_levi_embedding_mem_flag (F.hypEven hj he rfl) hh, map_one, map_one]
  · rw [F.emb_odd hj he] at hh; exact eq_one_of_levi_embedding_mem_flag (F.hypOdd hj he rfl) hh
end GlobalTheory.CompanionTheory.Chain.Frames
