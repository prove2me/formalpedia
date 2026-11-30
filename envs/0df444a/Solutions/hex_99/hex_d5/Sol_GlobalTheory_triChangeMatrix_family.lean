-- Prove2me | solution 1 for GlobalTheory.triChangeMatrix_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:35.502327+00:00
-- url     : https://prove2.me/submissions/0ce9f241-fb00-4c0a-988e-1852486e73b8

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
open GlobalTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory
theorem _root_.solution {i : ℕ} (e : Fin (i + 1) → V) (d : Fin i → K) (c : Fin (i + 1) → K) :
    (Fin.snoc (α := fun _ => V) (fun j => d j • e j.castSucc) (∑ k, c k • e k)) =
      fun j => ∑ k, triChangeMatrix d c k j • e k := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [triChangeMatrix]
  | cast j =>
    simp only [triChangeMatrix, Matrix.of_apply, Fin.snoc_castSucc, ite_smul, zero_smul]
    rw [Finset.sum_ite_eq']
    simp
end GlobalTheory
