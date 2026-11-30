-- Prove2me | solution 1 for FunctionAlgebras.local_interpolation
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T12:42:00.713393+00:00
-- url     : https://prove2.me/submissions/c71bca18-00ef-4241-a209-03f92bb9ccb4

import Definitions.hex_53.hex_6d.Def_FunctionAlgebras_defs

/-!
Informal proof (Baker–Pixley 1975, Thm 2.1, (1) ⇒ (4)).
Take coordinates `ι = D`, the one-tuple relation `R = {f|_D}` and
`S = {p|_D : p ∈ C n} ⊆ A^D`. `S` is preserved by `m`: applying `m` coordinatewise to
`p₀|_D,…,p_d|_D` gives `q|_D` for the composition `q = m(p₀,…,p_d) ∈ C n`. The hypothesis says
every restriction of `f|_D` to at most `d` points of `D` agrees with some member of `S`.
The Baker–Pixley induction (`nu_extend`, as in `projections_determine`): for a set `J` of more
than `d` points pick `d+1` distinct `tᵢ ∈ J`, take `sᵢ ∈ S` agreeing with `f` on `J \ {tᵢ}`, and
combine them by `m`; the near-unanimity law makes the combination agree with `f` on `J`.
With `J = D` this gives `p ∈ C n` with `p = f` on `D`.
-/

section

universe u

open FunctionAlgebras

theorem nu_eq_of_forall_ne {A : Type u} {d : ℕ} {m : (Fin (d + 1) → A) → A}
    (hnu : IsNearUnanimity m) (v : Fin (d + 1) → A) (l : Fin (d + 1)) (a : A)
    (hv : ∀ i, i ≠ l → v i = a) : m v = a := by
  have : v = Function.update (fun _ => a) l (v l) := by
    funext i
    by_cases hi : i = l
    · subst hi; simp
    · rw [Function.update_of_ne hi]; exact hv i hi
  rw [this]; exact hnu l a (v l)

theorem nu_extend {A : Type u} {ι : Type*} {d : ℕ} (m : (Fin (d + 1) → A) → A)
    (hnu : IsNearUnanimity m) (R S : Set (ι → A)) (hS : Preserves m S)
    (hproj : ∀ J : Finset ι, J.card ≤ d → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j) :
    ∀ (k : ℕ) (J : Finset ι), J.card = k → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro J hJ x hx
  by_cases hk : k ≤ d
  · exact hproj J (hJ ▸ hk) x hx
  push Not at hk
  obtain ⟨T, hTJ, hTcard⟩ := Finset.exists_subset_card_eq (show d + 1 ≤ J.card by omega)
  let t : Fin (d + 1) → ι := fun i => ((T.equivFinOfCardEq hTcard).symm i : ι)
  have ht_inj : Function.Injective t := by
    intro a b hab
    exact (T.equivFinOfCardEq hTcard).symm.injective (Subtype.ext hab)
  have htJ : ∀ i, t i ∈ J := fun i => hTJ ((T.equivFinOfCardEq hTcard).symm i).2
  have hs : ∀ i, ∃ s ∈ S, ∀ j ∈ J.erase (t i), s j = x j := by
    intro i
    have hc : (J.erase (t i)).card = k - 1 := by
      rw [Finset.card_erase_of_mem (htJ i), hJ]
    exact ih (k - 1) (by omega) _ hc x hx
  choose s hsS hsx using hs
  refine ⟨fun j => m (fun i => s i j), hS s hsS, ?_⟩
  intro j hj
  by_cases hex : ∃ l, t l = j
  · obtain ⟨l, hl⟩ := hex
    apply nu_eq_of_forall_ne hnu _ l
    intro i hi
    apply hsx i j
    refine Finset.mem_erase.mpr ⟨?_, hj⟩
    intro h
    exact hi (ht_inj (h.symm.trans hl.symm))
  · push Not at hex
    apply nu_eq_of_forall_ne hnu _ 0
    intro i _
    exact hsx i j (Finset.mem_erase.mpr ⟨fun h => hex i h.symm, hj⟩)

theorem solution {A : Type u} (C : ∀ n : ℕ, Set ((Fin n → A) → A)) (hC : IsClone C) {d : ℕ}
    (hd : 2 ≤ d) (m : (Fin (d + 1) → A) → A) (hm : m ∈ C (d + 1)) (hnu : IsNearUnanimity m)
    {n : ℕ} (hn : 0 < n) (f : (Fin n → A) → A) (D : Finset (Fin n → A))
    (hloc : ∀ E ⊆ D, E.card ≤ d → Interpolates C f ↑E) :
    Interpolates C f ↑D := by
  classical
  let R : Set (D → A) := {fun x : D => f x}
  let S : Set (D → A) := {s | ∃ p ∈ C n, ∀ x : D, s x = p x}
  have hS : Preserves m S := by
    intro rows hrows
    choose p hpC hp using hrows
    refine ⟨fun y => m (fun j => p j y), hC.2 _ _ m p hm hpC, fun x => ?_⟩
    simp only [hp]
  have hproj : ∀ J : Finset D, J.card ≤ d → ∀ x ∈ R, ∃ s ∈ S, ∀ j ∈ J, s j = x j := by
    intro J hJ x hx
    obtain ⟨p, hpC, hp⟩ := hloc (J.map (Function.Embedding.subtype _))
      (fun y hy => by
        obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hy
        exact z.2)
      (by rw [Finset.card_map]; exact hJ)
    refine ⟨fun y => p y, ⟨p, hpC, fun _ => rfl⟩, fun j hj => ?_⟩
    have hx' : x = fun y : D => f y := hx
    rw [hx']
    exact hp j (Finset.mem_map_of_mem _ hj)
  obtain ⟨s, ⟨p, hpC, hp⟩, hse⟩ :=
    nu_extend m hnu R S hS hproj _ Finset.univ rfl (fun x : D => f x) rfl
  exact ⟨p, hpC, fun x hx => ((hp ⟨x, hx⟩).symm.trans (hse ⟨x, hx⟩ (Finset.mem_univ _)))⟩

end
