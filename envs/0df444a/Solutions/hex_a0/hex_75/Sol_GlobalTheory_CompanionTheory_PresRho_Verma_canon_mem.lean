-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PresRho.Verma.canon_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:12:14.761155+00:00
-- url     : https://prove2.me/submissions/213f0e88-bed4-4bdd-bef6-f7209761eccc

import Mathlib
import Definitions.hex_59.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActEqZeroOfMem
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorMemLowSpanSupVerma
import Theorems.hex_19.hex_14.Thm_GlobalTheory_CompanionTheory_PresRho_Verma_lowExp_lowPart
import Theorems.hex_a8.hex_f9.Thm_GlobalTheory_CompanionTheory_PresRho_Verma_canon_lowPart
import Theorems.hex_51.hex_c8.Thm_GlobalTheory_CompanionTheory_PresRho_Verma_wt_lowPart
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_5f.hex_fa.Thm_GroundTheory_Automorphic_HarishChandra_blockW_eq_nil
import Theorems.hex_b8.hex_d7.Thm_GroundTheory_Automorphic_HarishChandra_canon_eq_triangular
import Theorems.hex_58.hex_13.Thm_GroundTheory_Automorphic_HarishChandra_canon_mem_nPlusU
import Theorems.hex_d0.hex_6a.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_sub_eval_mem_vermaIdeal
import Theorems.hex_bc.hex_60.Thm_GroundTheory_Automorphic_HarishChandra_mem_upL
import Theorems.hex_45.hex_a3.Thm_GroundTheory_Automorphic_HarishChandra_mul_mem_vermaIdeal
import Theorems.hex_e4.hex_cd.Thm_GroundTheory_Automorphic_HarishChandra_nPlusU_le_vermaIdeal
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory.Automorphic.HarishChandra
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PresRho
variable {n : ℕ}
open GlobalTheory.CompanionTheory.PresRho.Verma
namespace GlobalTheory.CompanionTheory.PresRho.Verma
theorem _root_.solution {μ : Fin n → ℤ} {m : Fin n × Fin n →₀ ℕ} (hw : wt m = μ) :
    canon m ∈ lowSpanW μ ⊔ vermaIdeal (rhoVec n) := by
  by_cases hu : HasUpper m
  · exact Submodule.mem_sup_right (nPlusU_le_vermaIdeal _ (canon_mem_nPlusU hu))
  · have hnil : blockW (upL n) m = [] := blockW_eq_nil fun a ha => by
      by_contra h
      exact hu ⟨a, mem_upL.1 ha, h⟩
    set p : MvPolynomial (Fin n) ℂ := MvPolynomial.monomial (diagExp m) 1
    set ev : ℂ := MvPolynomial.eval (rhoVec n) p
    have hdec : canon m = ev • canon (lowPart m) +
        word (blockW (lowL n) m) * (hcEmb p - algebraMap ℂ (U n) ev) := by
      rw [canon_eq_triangular, hnil, canon_lowPart, mul_sub, word_nil, mul_one,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      abel
    rw [hdec]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨lowPart m, lowExp_lowPart m, (wt_lowPart hu).trans hw, rfl⟩)) ?_
    exact mul_mem_vermaIdeal _ _ (hcEmb_sub_eval_mem_vermaIdeal _ p)
end GlobalTheory.CompanionTheory.PresRho.Verma
