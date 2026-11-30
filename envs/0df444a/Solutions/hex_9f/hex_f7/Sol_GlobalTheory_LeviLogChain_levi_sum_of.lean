-- Prove2me | solution 1 for GlobalTheory.LeviLogChain.levi_sum_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:33:44.61504+00:00
-- url     : https://prove2.me/submissions/306586b3-d89a-4183-a1ca-3cc4c2da960e

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Theorems.hex_0d.hex_97.Thm_GlobalTheory_LeviLogChain_levi_add_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.LeviLogChain
variable {e : ℕ}
namespace GlobalTheory.LeviLogChain
theorem _root_.solution {m : ℕ} (f : Fin m → (Fin e → ℂ) → ℝ) {z : Fin e → ℂ}
    (hf : ∀ i, ContDiffAt ℝ 2 (f i) z) (w : Fin e → ℂ) (s : Finset (Fin m)) :
    ContDiffAt ℝ 2 (fun x => ∑ i ∈ s, f i x) z ∧
      levi (fun x => ∑ i ∈ s, f i x) z w = ∑ i ∈ s, levi (f i) z w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [levi]; exact contDiffAt_const
  | insert b s hb ih =>
    have he : (fun x => ∑ i ∈ insert b s, f i x) = fun x => f b x + ∑ i ∈ s, f i x := by
      funext x; rw [Finset.sum_insert hb]
    rw [he, Finset.sum_insert hb]
    exact ⟨(hf b).add ih.1, by rw [levi_add_of (hf b) ih.1 w, ih.2]⟩
end GlobalTheory.LeviLogChain
