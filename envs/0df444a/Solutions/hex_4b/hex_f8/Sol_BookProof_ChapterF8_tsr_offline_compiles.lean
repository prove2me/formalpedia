-- Prove2me | solution 1 for BookProof.ChapterF8.tsr_offline_compiles
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T07:11:23.722674+00:00
-- url     : https://prove2.me/submissions/911e7764-c2c6-43ee-af51-ebfe2cb8eb0e

-- Generated from ChapterF8.lean — solution of BookProof.ChapterF8.tsr_offline_compiles
import Mathlib
import Definitions.hex_8c.hex_54.Def_ChapterF8
import Theorems.hex_41.hex_26.Thm_BookProof_ChapterF8_twoLevelHash_total
import Theorems.hex_f3.hex_7a.Thm_BookProof_ChapterF8_twoLevelHash_decodes
import Theorems.hex_c3.hex_77.Thm_BookProof_ChapterF8_offline_operatorBasis
import Theorems.hex_ca.hex_a5.Thm_BookProof_ChapterF8_online_cost_independent_of_M
open BookProof.ChapterF8



noncomputable section

open scoped BigOperators

set_option maxHeartbeats 1000000 in
theorem solution {d k K₂ m : ℕ} (h : Fin d → Fin k) (g : Fin k → Fin K₂)
    (hg : Function.Injective g) :
    (∀ x : Fin d → ℝ, twoLevelHash h g x ∈ singleExcitation K₂) ∧
    (∀ (x : Fin d → ℝ) (j : Fin k),
      twoLevelHash h g x (Finsupp.single (g j) 1) = ((featureHash h x j : ℝ) : ℂ)) ∧
    Submodule.span ℂ (operatorBasis m) = ⊤ ∧
    (∀ M M' : ℕ, totalCost M d m K₂ k + offlineCost M' d k
      = totalCost M' d m K₂ k + offlineCost M d k) :=
  ⟨fun x => twoLevelHash_total h g x,
     fun x j => twoLevelHash_decodes h g hg x j,
     offline_operatorBasis m,
     fun M M' => online_cost_independent_of_M M M' d m K₂ k⟩
