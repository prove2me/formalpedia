-- Prove2me | solution 1 for FunctionAlgebras.pol_inv_eq
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:00:38.12914+00:00
-- url     : https://prove2.me/submissions/6f5b2d1a-c7bc-4699-9bd6-3e2dabe5e069

import Definitions.hex_53.hex_6d.Def_FunctionAlgebras_defs

/-!
Informal proof (Lau, Thm 2.9.1).
* `C n ⊆ Pol (Inv C) n`: a relation in `Inv C h` is preserved by every member of `C`, so in
  particular by `f ∈ C n`.
* `Pol (Inv C) n ⊆ C n`: `A` is finite, so index the finite set `Fin n → A` by
  `e : Fin h ≃ (Fin n → A)`. The `h`-ary relation `R = {g ∘ e : g ∈ C n}` lies in `Inv C h`:
  applying `p ∈ C m` coordinatewise to rows `g_j ∘ e` gives `p(g_0,…,g_{m-1}) ∘ e`, and the
  composition is in `C n`. The rows `r_j = (x ↦ x j) ∘ e`, `j < n`, lie in `R` (projections).
  If `f` preserves `R`, then `f ∘ e`, the coordinatewise image of these rows, lies in `R`, so
  `f ∘ e = g ∘ e` for some `g ∈ C n`; `e` is onto, hence `f = g ∈ C n`.
-/

section

universe u

open FunctionAlgebras

theorem solution {A : Type u} [Finite A] (C : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC : IsClone C) :
    Pol (Inv C) = C := by
  funext n
  ext f
  constructor
  · intro hf
    have : Fintype A := Fintype.ofFinite A
    classical
    let e : Fin (Fintype.card (Fin n → A)) ≃ (Fin n → A) := (Fintype.equivFin _).symm
    let R : Set (Fin (Fintype.card (Fin n → A)) → A) := {r | ∃ g ∈ C n, ∀ i, r i = g (e i)}
    have hR : R ∈ Inv C _ := by
      intro m p hp rows hrows
      choose g hgC hg using hrows
      refine ⟨fun x => p (fun j => g j x), hC.2 _ _ p g hp hgC, fun i => ?_⟩
      simp only [hg]
    obtain ⟨g, hgC, hg⟩ := hf _ R hR (fun j i => e i j)
      (fun j => ⟨fun x => x j, hC.1 n j, fun _ => rfl⟩)
    have hfg : f = g := by
      funext x
      have := hg (e.symm x)
      simpa using this
    exact hfg ▸ hgC
  · intro hf h R hR
    exact hR n f hf
end
