-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LevChainRel.triple_sum_reindex_matrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:56:35.808123+00:00
-- url     : https://prove2.me/submissions/ca7bc8fc-0ad9-4273-83f0-306f011e43eb

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
variable {L R : Type*} [Fintype L] [DecidableEq L] [Ring R] [Algebra ℂ R]
namespace GlobalTheory.CompanionTheory.LevChainRel
theorem _root_.solution (u : L → L → R) (M N : L → L → ℂ) :
    ∑ l, ∑ k, ∑ l', (M l k * N l' l) • u k l' = ∑ l', ∑ k, ∑ j, (N l' j * M j k) • u k l' := by
  calc ∑ l, ∑ k, ∑ l', (M l k * N l' l) • u k l'
        = ∑ l, ∑ l', ∑ k, (M l k * N l' l) • u k l' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l', ∑ l, ∑ k, (M l k * N l' l) • u k l' := Finset.sum_comm
    _ = ∑ l', ∑ k, ∑ l, (M l k * N l' l) • u k l' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ l', ∑ k, ∑ j, (N l' j * M j k) • u k l' :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
end GlobalTheory.CompanionTheory.LevChainRel
