-- Prove2me | solution 1 for IsingLTL.FreeEntropy.theorem_3_2_ghs
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-12T15:28:39.002863+00:00
-- url     : https://prove2.me/submissions/237c011b-e8ac-40f8-9139-6ecbaa91813c

import Mathlib
import Definitions.hex_81.hex_cb.Def_IsingLTL_FreeEntropy_IsingModel
import Theorems.hex_99.hex_49.Thm_IsingLTL_BeliefProp_theorem_3_2_ghs

/-!
Transport of the proved twin `IsingLTL.BeliefProp.theorem_3_2_ghs` to the
`IsingLTL.FreeEntropy` namespace.  The two families of definitions (`spin`, `spinOf`,
`isingWeight`, `isingOn`, `magOn`, `corrOn`, `marginalOn`, `localMag`, `partialDeriv`)
are textually identical, so the statements are definitionally equal and the proof
is a direct application.
-/

open IsingLTL.FreeEntropy

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β : ℝ) (hβ : 0 ≤ β)
    (B : V → ℝ) (hB : ∀ i, 0 ≤ B i) (j k l : V) :
    partialDeriv l (partialDeriv k (localMag G β j)) B ≤ 0 := by
  exact IsingLTL.BeliefProp.theorem_3_2_ghs (V := V) G β hβ B hB j k l
