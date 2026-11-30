-- Prove2me | solution 1 for FunctionAlgebras.pol_isClone_inv_isRelClone
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:38:59.046466+00:00
-- url     : https://prove2.me/submissions/3337cfee-385d-4587-9292-815454db18e8

import Definitions.hex_53.hex_6d.Def_FunctionAlgebras_defs

/-!
Informal proof.
* `Pol Q` contains the projection `x ↦ x i`: applied coordinatewise to rows `r₀,…,r_{n-1}` of `R`
  it returns the row `r_i ∈ R`.
* `Pol Q` is closed under composition: applying `f(g₀,…,g_{n-1})` to rows `r` of `R` equals
  applying `f` to the rows `g_j(r)`, each of which lies in `R` because `g_j` preserves `R`.
* `Inv F` is a relational clone: let `φ` be a pp-formula over `Inv F` and `f ∈ F n`. Given rows
  `x_r ∈ φ.toRel` with witnesses `y_r`, the coordinatewise image `f(x)` has witness `f(y)`.
  Every atom `rel j` evaluated at `(f(x), f(y))` is `f` applied coordinatewise to the atom's
  tuples for `(x_r, y_r)`, which lie in `rel j ∈ Inv F`; every equality atom holds because it
  holds for each `r`.
-/

section

universe u

open FunctionAlgebras

theorem elim_comp_aux {A : Type u} {n h k : ℕ} (f : (Fin n → A) → A)
    (x : Fin n → Fin h → A) (y : Fin n → Fin k → A) (v : Fin h ⊕ Fin k) :
    Sum.elim (fun i => f (fun r => x r i)) (fun b => f (fun r => y r b)) v =
      f (fun r => Sum.elim (x r) (y r) v) := by
  cases v <;> rfl

theorem solution {A : Type u} (Q : ∀ h : ℕ, Set (Set (Fin h → A)))
    (F : ∀ n : ℕ, Set ((Fin n → A) → A)) :
    IsClone (Pol Q) ∧ IsRelClone (Inv F) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n i h R _ rows hrows
    exact hrows i
  · intro n m f g hf hg h R hR rows hrows
    exact hf h R hR (fun j i => g j (fun r => rows r i)) (fun j => hg j h R hR rows hrows)
  · intro h φ n f hf rows hrows
    choose y hy using hrows
    refine ⟨fun b => f (fun r => y r b), ?_, ?_⟩
    · intro j
      have key := φ.rel_mem j n f hf (fun r i => Sum.elim (rows r) (y r) (φ.scope j i))
        (fun r => (hy r).1 j)
      simpa only [elim_comp_aux] using key
    · intro l
      rw [elim_comp_aux, elim_comp_aux]
      exact congrArg f (funext fun r => (hy r).2 l)

end
