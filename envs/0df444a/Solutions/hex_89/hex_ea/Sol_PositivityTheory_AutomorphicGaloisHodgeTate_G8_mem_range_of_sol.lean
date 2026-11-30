-- Prove2me | solution 1 for PositivityTheory.AutomorphicGaloisHodgeTate.G8.mem_range_of_sol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:40:59.973341+00:00
-- url     : https://prove2.me/submissions/85a6e89c-f20b-41cf-8ecb-e7faf329de72

import Mathlib
import Definitions.hex_cb.hex_17.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_MemRangeOfSol

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open PositivityTheory PositivityTheory.AutomorphicGaloisHodgeTate PositivityTheory.AutomorphicGaloisHodgeTate.G8
variable {k C : Type*} [Field k] [Field C] [Algebra k C]
namespace PositivityTheory.AutomorphicGaloisHodgeTate.G8
theorem _root_.solution {m d J : Type*} [Fintype m] [Fintype d] (M : J → Matrix m m k) (B : Matrix m d k)
    (hB : ∀ v : m → k, (∀ j, M j *ᵥ v = 0) → ∃ w, B *ᵥ w = v) (x : m → C)
    (hx : ∀ j, (M j).map (algebraMap k C) *ᵥ x = 0) : ∃ z : d → C, B.map (algebraMap k C) *ᵥ z = x := by
  classical
  let e := Module.Basis.ofVectorSpace k C
  have h1 : ∀ α j, M j *ᵥ (fun p => e.repr (x p) α) = 0 := fun α j => funext fun p => by
    have := congrArg (fun t => e.repr t α) (congrFun (hx j) p)
    simpa [mulVec, dotProduct, ← Algebra.smul_def, map_sum, Finsupp.finset_sum_apply] using this
  choose w hw using fun α => hB _ (h1 α)
  let S := Finset.univ.biUnion fun p => (e.repr (x p)).support
  refine ⟨fun q => ∑ α ∈ S, w α q • e α, funext fun p => ?_⟩
  have h2 : ∑ α ∈ S, e.repr (x p) α • e α = x p := by
    conv_rhs => rw [← e.linearCombination_repr (x p), Finsupp.linearCombination_apply]
    exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun p => (e.repr (x p)).support) (Finset.mem_univ p))
      (fun α c => c • e α) fun α _ => zero_smul _ _).symm
  rw [← h2]
  simp only [mulVec, dotProduct, map_apply, ← Algebra.smul_def, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_smul]
  exact congrArg (· • e α) (congrFun (hw α) p)
end PositivityTheory.AutomorphicGaloisHodgeTate.G8
