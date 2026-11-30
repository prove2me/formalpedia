-- Prove2me | solution 1 for GlobalTheory.JacStagesProof.blk_refine_lt_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:08:43.13772+00:00
-- url     : https://prove2.me/submissions/25164351-b621-4ab5-8427-57f2a236dfd3

import Mathlib
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_a8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStagesStatement
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Theorems.hex_cf.hex_61.Thm_GlobalTheory_JacStagesProof_blk_eq_fst
import Theorems.hex_52.hex_9d.Thm_GlobalTheory_JacStagesProof_blk_refine_lt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacStages
open GlobalTheory GlobalTheory.JacStagesProof
open Matrix
variable {R : Type} [CommRing R]
variable {s n : ℕ} {d : Fin s → ℕ} {t : Fin s → ℕ} {d' : ∀ a, Fin (t a) → ℕ}
namespace GlobalTheory.JacStagesProof
theorem _root_.solution (e : (Σ a, Fin (d a)) ≃ Fin n) (e' : ∀ a, (Σ b, Fin (d' a b)) ≃ Fin (d a))
    {x y : Fin n} (h : blk e x < blk e y) : blk (refinePlace e e') x < blk (refinePlace e e') y := by
  rw [blk_refine_lt_iff]
  rw [blk_eq_fst e e', blk_eq_fst e e' y] at h
  exact Sigma.Lex.lt_def.2 (Or.inl h)
end GlobalTheory.JacStagesProof
