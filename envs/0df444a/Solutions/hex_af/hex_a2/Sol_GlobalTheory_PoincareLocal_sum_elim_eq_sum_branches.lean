-- Prove2me | solution 1 for GlobalTheory.PoincareLocal.sum_elim_eq_sum_branches
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:24:21.414716+00:00
-- url     : https://prove2.me/submissions/8cbc7c95-bbba-4b27-9600-46445ee5bdd0

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_ef.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalSectionSmoothPolydiscStatement
import Definitions.hex_43.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialComparableTsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.PoincareLocal
open scoped Classical
namespace GlobalTheory.PoincareLocal
theorem _root_.solution {e m : ℕ} (σ : Fin m → Option (Fin e))
    (inj : ∀ i i' k, σ i = some k → σ i' = some k → i = i') (t : Fin e → ℝ) :
    (∑ i, Option.elim (σ i) 0 t) = ∑ k, if ∃ i, σ i = some k then t k else 0 := by
  have h1 : ∀ i, Option.elim (σ i) 0 t = ∑ k, if σ i = some k then t k else 0 := by
    intro i
    cases h : σ i with
    | none => simp
    | some k0 => simp [Finset.sum_ite_eq]
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  split_ifs with hk
  · obtain ⟨i0, hi0⟩ := hk
    rw [Finset.sum_eq_single i0]
    · simp [hi0]
    · intro b _ hb
      rw [if_neg]
      intro hbk
      exact hb (inj _ _ _ hbk hi0)
    · simp
  · apply Finset.sum_eq_zero
    intro i _
    rw [if_neg]
    intro h
    exact hk ⟨i, h⟩
end GlobalTheory.PoincareLocal
