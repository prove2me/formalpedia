-- Prove2me | solution 1 for GlobalTheory.HarmRowDegree.sum_pad_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:37:21.90716+00:00
-- url     : https://prove2.me/submissions/ec4e0d9e-eb51-4e1d-b917-53358505fadd

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_f5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumRowDegreeEqOfHarmonicHighestCasimir
import Theorems.hex_47.hex_e8.Thm_GlobalTheory_HarmRowDegree_sum_pad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.HarmRowDegree
open GlobalTheory.Harm GlobalTheory.Harm.HighestUnique
namespace GlobalTheory.HarmRowDegree
theorem _root_.solution {n q : ℕ} (f : Fin q → ℤ) (hf : ∀ i : Fin q, n ≤ i → f i = 0) :
    ∑ k : Fin n, (if h : n - 1 - (k : ℕ) < q then f ⟨n - 1 - k, h⟩ else 0) = ∑ k, f k := by
  calc ∑ k : Fin n, (if h : n - 1 - (k : ℕ) < q then f ⟨n - 1 - k, h⟩ else 0)
      = ∑ j ∈ Finset.range n, (fun j => if h : j < q then f ⟨j, h⟩ else 0) (n - 1 - j) :=
        Fin.sum_univ_eq_sum_range (fun j => (fun j => if h : j < q then f ⟨j, h⟩ else 0) (n - 1 - j)) n
    _ = ∑ j ∈ Finset.range n, (fun j => if h : j < q then f ⟨j, h⟩ else 0) j :=
        Finset.sum_range_reflect (fun j => if h : j < q then f ⟨j, h⟩ else 0) n
    _ = ∑ k : Fin n, (if h : (k : ℕ) < q then f ⟨k, h⟩ else 0) :=
        (Fin.sum_univ_eq_sum_range (fun j => if h : j < q then f ⟨j, h⟩ else 0) n).symm
    _ = ∑ k, f k := sum_pad f hf
end GlobalTheory.HarmRowDegree
