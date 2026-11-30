-- Prove2me | solution 1 for SumsDifferences.NonShannon.HS_submod_lit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:24.7589+00:00
-- url     : https://prove2.me/submissions/55d347b1-68f8-4cc8-b0e2-b3b6213215c8

module
public import Mathlib
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Definitions.hex_3c.hex_f3.Def_SumDifference_MatusInequality
public import Theorems.hex_68.hex_4c.Thm_SumsDifferences_NonShannon_HS_submod

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι G : Type*} [DecidableEq G] [Zero G]
namespace SumsDifferences.NonShannon
theorem _root_.solution {n : ℕ} {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hsum : ∑ i ∈ s, p i = 1) (v : Fin n → ι → G) {S T U V : Finset (Fin n)}
    (hU : S ∪ T = U) (hV : S ∩ T = V) : HS s p v U + HS s p v V ≤ HS s p v S + HS s p v T := by
  rw [← hU, ← hV]; exact HS_submod hp hsum v S T
end SumsDifferences.NonShannon
