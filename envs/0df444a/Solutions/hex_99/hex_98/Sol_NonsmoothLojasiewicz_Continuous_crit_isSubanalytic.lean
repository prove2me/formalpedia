-- Prove2me | solution 1 for NonsmoothLojasiewicz.Continuous.crit_isSubanalytic
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T07:52:32.133608+00:00
-- url     : https://prove2.me/submissions/779b0824-b554-4e33-a103-65d15df4dc1c

import Mathlib
import Definitions.hex_9f.hex_48.Def_NonsmoothLojasiewicz_Continuous_IsSubanalytic
import Definitions.hex_dd.hex_b5.Def_NonsmoothLojasiewicz_Continuous_slope
import Theorems.hex_9e.hex_b6.Thm_NonsmoothLojasiewicz_Convex_prop213_crit_isSubanalytic

open Filter Topology
open scoped ENNReal
namespace NonsmoothLojasiewicz.Continuous

/-- Proposition 2.13(ii) (p. 1211), the clause on `crit f`: if `f` is subanalytic and
relatively bounded on its domain (Proposition 2.7, p. 1210: `{f(x) : x ∈ dom f ∩ B}` is bounded
for every bounded `B ⊆ ℝⁿ`), then `crit f` is a subanalytic set. -/
theorem _root_.solution {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EReal) (hf : ∀ x, f x ≠ ⊥)
    (hsub : IsSubanalyticFn f)
    (hrb : ∀ B : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded B →
      ∃ M : ℝ, ∀ x ∈ B, f x ≠ ⊤ → |(f x).toReal| ≤ M) :
    IsSubanalytic (crit f) := by
  first
  | exact (NonsmoothLojasiewicz.Convex.prop213_crit_isSubanalytic f (fun x => (hf x)) hsub (fun B => (fun hh1 => ((hrb B) hh1))))
  | (intros; exact (NonsmoothLojasiewicz.Convex.prop213_crit_isSubanalytic f (fun x => (hf x)) hsub (fun B => (fun hh1 => ((hrb B) hh1)))))
  | (apply NonsmoothLojasiewicz.Convex.prop213_crit_isSubanalytic <;> first | assumption | infer_instance)

end NonsmoothLojasiewicz.Continuous
