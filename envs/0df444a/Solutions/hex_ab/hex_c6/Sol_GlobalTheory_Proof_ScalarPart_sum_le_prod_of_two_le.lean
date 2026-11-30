-- Prove2me | solution 1 for GlobalTheory.Proof.ScalarPart.sum_le_prod_of_two_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:33.179444+00:00
-- url     : https://prove2.me/submissions/0d22f437-8fe4-4903-9abc-382c7a78f8a0

import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_53.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarBoundsOfNormLeOne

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
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.ScalarPart
namespace GlobalTheory.Proof.ScalarPart
theorem _root_.solution {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 2 ≤ x i) : ∑ i ∈ s, x i ≤ ∏ i ∈ s, x i := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    rw [Finset.sum_cons, Finset.prod_cons]
    have hxa : 2 ≤ x a := hx a (Finset.mem_cons_self a t)
    have ht' : ∀ i ∈ t, 2 ≤ x i := fun i hi => hx i (Finset.mem_cons_of_mem hi)
    have h1 := ih ht'
    obtain ⟨j, hj⟩ := ht
    have h2 : x j ≤ ∑ i ∈ t, x i :=
      Finset.single_le_sum (fun i hi => by linarith [ht' i hi]) hj
    have h3 : 2 ≤ ∏ i ∈ t, x i := by linarith [ht' j hj]
    nlinarith
end GlobalTheory.Proof.ScalarPart
