-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P17.reversed_transpositions
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T17:53:56.634958+00:00
-- url     : https://prove2.me/submissions/1f7eabad-c30c-4dc3-ad10-85a6ce4a6b76

import Definitions.hex_4d.hex_06.Def_QAlgorithms_Papers_Independent_Extend50_P17
import Mathlib.Tactic

noncomputable section

namespace QAlgorithms.Papers.Independent.Extend50.P17

open Filter MeasureTheory

open scoped BigOperators Matrix ComplexOrder Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable

/-- PDF p.10, Lemma 6, Eq.(37): reversed recursive transposition identity. -/
theorem _root_.solution (N k : ℕ) (hk : 1 ≤ k) (hNk : k ≤ N)
    (a b : MPBTPortSelection N k) (s : ℕ) (hs : 1 ≤ s) (hsk : s ≤ k) :
    accumulated b a s = (accumulated a b s)⁻¹  := by
  unfold accumulated
  have key : ∀ (l : List (Fin N × Fin N)) (p q : Equiv.Perm (Fin N)), q = p⁻¹ →
      (l.map Prod.swap).foldl (fun p ab => Equiv.swap ab.1 (p ab.2) * p) q =
      (l.foldl (fun p ab => Equiv.swap ab.1 (p ab.2) * p) p)⁻¹ := by
    intro l
    induction l with
    | nil => intro p q h; simpa using h
    | cons x l ih =>
      intro p q h
      simp only [List.map_cons, List.foldl_cons]
      apply ih
      subst h
      rw [mul_inv_rev, Equiv.swap_inv]
      have : p⁻¹ * Equiv.swap x.1 (p x.2) = Equiv.swap (p⁻¹ x.1) x.2 * p⁻¹ := by
        rw [Equiv.mul_swap_eq_swap_mul]; simp
      rw [this]
      simp [Prod.swap, Equiv.swap_comm]
  have h2 : (List.ofFn fun i : Fin k => (b i, a i)) =
      (List.ofFn fun i : Fin k => (a i, b i)).map Prod.swap := by
    rw [List.map_ofFn]; rfl
  rw [h2, ← List.map_take]
  exact key _ 1 1 (by simp)


end QAlgorithms.Papers.Independent.Extend50.P17

end

