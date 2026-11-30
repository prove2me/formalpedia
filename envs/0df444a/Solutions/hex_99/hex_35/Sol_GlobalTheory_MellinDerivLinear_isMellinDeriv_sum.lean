-- Prove2me | solution 1 for GlobalTheory.MellinDerivLinear.isMellinDeriv_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:19:45.061198+00:00
-- url     : https://prove2.me/submissions/c7ccc25f-ec8a-4744-bd55-1325bf9861bb

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_56.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MellinDerivativeLinearComb
import Theorems.hex_b4.hex_7a.Thm_GlobalTheory_MellinDerivLinear_isMellinDeriv_zero
import Theorems.hex_18.hex_57.Thm_GlobalTheory_MellinDerivLinear_isMellinDeriv_add
import Theorems.hex_1c.hex_d5.Thm_GlobalTheory_MellinDerivLinear_isMellinDeriv_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
open GlobalTheory GlobalTheory.MellinDerivLinear
namespace GlobalTheory.MellinDerivLinear
theorem _root_.solution {ι : Type} (s : Finset ι) (c : ι → ℂ) (F : ι → ℝ → ℂ) (T : ι → ℂ)
    (h : ∀ i ∈ s, IsMellinDeriv (F i) (T i)) :
    IsMellinDeriv (fun u => ∑ i ∈ s, c i * F i u) (∑ i ∈ s, c i * T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isMellinDeriv_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact isMellinDeriv_add (isMellinDeriv_const_mul (c a) (h a (Finset.mem_insert_self a s)))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
end GlobalTheory.MellinDerivLinear
