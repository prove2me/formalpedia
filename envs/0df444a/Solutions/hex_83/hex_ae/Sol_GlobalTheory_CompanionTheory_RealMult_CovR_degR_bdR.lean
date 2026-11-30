-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.CovR.degR_bdR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:20:13.769341+00:00
-- url     : https://prove2.me/submissions/4219a377-95ac-4afd-82d9-835578899757

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_8d.hex_9f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_GeneralizedVermaModulePolynomial
import Definitions.hex_12.hex_a6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreAnnApply
import Definitions.hex_4d.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MemFiltOfWords
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_b7.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverByAcyclicPair
import Theorems.hex_74.hex_45.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_annR_ne
import Theorems.hex_03.hex_35.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_creR_ne
import Theorems.hex_06.hex_84.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_bdR_apply
import Theorems.hex_52.hex_b6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_euler_filt
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_CompanionTheory_DSICKoszul_homotopy_ring
import Theorems.hex_0d.hex_c6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_mem_filt_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.CovR
open GlobalTheory.CompanionTheory.RealMult
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.DSICKoszul (homotopy_ring filt mem_filt_succ euler_filt)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RealMult.CovR
theorem _root_.solution (E1 E2 : Fin n → Fin n → Module.End ℂ V) {j : ℕ} {y : Cr n V} (hy : DegR (j + 1) y) :
    DegR j (bdR E1 E2 y) := by
  intro A hA
  by_contra hc
  apply hA
  rw [bdR_apply, Finset.sum_eq_zero, Finset.sum_eq_zero, smul_zero, add_zero]
  · refine fun i _ => Finset.sum_eq_zero fun j' _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases h : creR k (annR j' (annR i y)) A = 0
    · rw [h, smul_zero]
    · exfalso
      obtain ⟨h1, h2⟩ := creR_ne h
      obtain ⟨h3, h4⟩ := annR_ne h2
      obtain ⟨h5, h6⟩ := annR_ne h4
      have e1 := hy _ h6
      rw [card_insert_of_notMem h5, card_insert_of_notMem h3] at e1
      have e2 := card_erase_add_one h1
      omega
  · intro i _
    by_cases h : annR i y A = 0
    · rw [h, map_zero]
    · exfalso
      obtain ⟨h1, h2⟩ := annR_ne h
      have e1 := hy _ h2
      rw [card_insert_of_notMem h1] at e1
      omega
end GlobalTheory.CompanionTheory.RealMult.CovR
