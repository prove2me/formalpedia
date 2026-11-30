-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.ptMat_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:45:24.031271+00:00
-- url     : https://prove2.me/submissions/1fcb4e73-bafd-4b75-b089-878a1379065b

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_LoopV_Cell_ptEntry_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution (p : Point K N) :
    ∃ (σ : Equiv.Perm (Fin N)) (d : Fin N → K), (∀ i, d i ≠ 0) ∧
      ∀ i j, ptMat p i j = if j = σ i then d i else 0 := by
  obtain ⟨f, hf⟩ := ptEntry_inv p.1 p.2.1
  have hf' : ∀ i : Fin N, f i < N ∧ f (f i) = i ∧ ptEntry p.1 i (f i) ≠ 0 ∧
      ∀ j, j ≠ f i → ptEntry p.1 i j = 0 := by
    intro i
    have := hf i (by rw [p.2.2]; exact i.2)
    rw [p.2.2] at this
    exact this
  let σ : Equiv.Perm (Fin N) :=
    { toFun := fun i => ⟨f i, (hf' i).1⟩
      invFun := fun i => ⟨f i, (hf' i).1⟩
      left_inv := fun i => Fin.ext (hf' i).2.1
      right_inv := fun i => Fin.ext (hf' i).2.1 }
  refine ⟨σ, fun i => ptEntry p.1 i (f i), fun i => (hf' i).2.2.1, fun i j => ?_⟩
  show ptEntry p.1 i j = _
  split_ifs with hj
  · subst hj; rfl
  · exact (hf' i).2.2.2 j (fun h' => hj (Fin.ext h'))
end GlobalTheory.LoopV.Cell
