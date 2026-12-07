-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Chain.psiBes_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:40:06.989162+00:00
-- url     : https://prove2.me/submissions/1ff90e97-6fb1-4756-ab6a-36e1121ae85d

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
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3d.hex_89.Thm_GlobalTheory_MixModel_mem_GQ_iff
import Theorems.hex_ac.hex_d9.Thm_GlobalTheory_MixPer_ratV_mulVec
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_3e.hex_66.Thm_P2M_Formalism_BasicNotions_Examples__Tame_rat_mul_ec01f0845d23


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
variable {S S₀ A L : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
variable (ψ : AddChar (AF D.host.F) ℂ)
namespace GlobalTheory.CompanionTheory.Chain
theorem _root_.solution (hψ : PsiRat ψ) (θ : D.host.E) (z : Fin S₀.rank → D.host.E) {n : GA D S} (hn : n ∈ GQ S) :
    psiBes ψ d θ z n = 1 := by
  obtain ⟨γ, hγ⟩ := (mem_GQ_iff S n).1 hn
  replace hγ : rat γ = mt S n := hγ
  have h1 : blockX d n = rat (d.qX * (γ * d.e)) := by rw [blockX, ← hγ, rat_mul, rat_mul]; rfl
  have h2 : coefX d z n = ratV ((d.qX * (γ * d.i₀)) *ᵥ z) := by rw [coefX, ← hγ, ratV_mulVec, rat_mul, rat_mul]; rfl
  have h3 : incA D θ * simpleSum d z n ∈ (incA D).range := by
    rw [simpleSum, h1, h2]
    refine mul_mem ⟨θ, rfl⟩ (add_mem (sum_mem fun i _ => sum_mem fun j _ => ?_) (sum_mem fun i _ => mul_mem ?_ ⟨_, rfl⟩))
    · split_ifs
      · exact ⟨_, rfl⟩
      · exact zero_mem _
    · unfold ell
      split_ifs
      · exact one_mem _
      · exact zero_mem _
  obtain ⟨x, hx⟩ := h3
  rw [psiBes, ← hx]
  exact hψ x
end GlobalTheory.CompanionTheory.Chain
