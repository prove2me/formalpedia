-- Prove2me | solution 1 for Cycbp.ShortAux.path_from
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:43:10.381645+00:00
-- url     : https://prove2.me/submissions/0574371c-70e1-461a-afe8-282e1d50fb3d

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Theorems.hex_a5.hex_8e.Thm_Cycbp_landing_of_walk
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- Monotonicity: a path in `G` is a path in any `H ≥ G`. -/
theorem IsPathFn.mono {H : SimpleGraph V} (hGH : G ≤ H) {k : ℕ} {f : ℕ → V} {x y : V}
    (h : IsPathFn G k f x y) : IsPathFn H k f x y :=
  ⟨h.pos, h.start, h.stop, fun i hi => hGH (h.adj i hi), h.inj⟩

end Cycbp

namespace Cycbp

open SimpleGraph

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

universe u

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {k : ℕ}

theorem mem_pset {n : ℕ} {f : ℕ → V} {z : V} : z ∈ pset n f ↔ ∃ i, i < n ∧ f i = z := by
  simp [pset]

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

theorem mod_inj {k n₁ n₂ : ℕ} (h : n₁ % k = n₂ % k) (h1 : n₁ ≤ n₂) (h2 : n₂ < n₁ + k) :
    n₁ = n₂ := by
  have hd : k ∣ n₂ - n₁ := (Nat.modEq_iff_dvd' h1).mp h
  have : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  omega

theorem cyc_adj {G : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) {f : ℕ → V} {a b : V}
    (hf : IsPathFn G k f a b) (hab : G.Adj a b) (n : ℕ) :
    G.Adj (f (n % k)) (f ((n + 1) % k)) := by
  have hi : n % k < k := Nat.mod_lt _ (by omega)
  rw [Nat.add_mod n 1 k, Nat.mod_eq_of_lt (show 1 < k by omega)]
  rcases (by omega : n % k + 1 < k ∨ n % k + 1 = k) with h | h
  · rw [Nat.mod_eq_of_lt h]; exact hf.adj _ h
  · rw [h, Nat.mod_self, hf.start, show n % k = k - 1 by omega, hf.stop]; exact hab.symm

end ShortAux

end Cycbp

namespace Cycbp.ShortAux
end Cycbp.ShortAux
open Cycbp Cycbp.ShortAux
open SimpleGraph
universe u
variable {V : Type u}

/-- Lemma 3.3 idea: from a `k`-cycle (`f` plus the edge `ab` of `G1 ≥ G`) and connectivity, every
vertex `x` is the start of a `k`-vertex path in `G1`. -/
theorem solution [Fintype V] {G G1 : SimpleGraph V} {k : ℕ} (hk : 2 ≤ k) (hconn : G.Connected)
    (hle : G ≤ G1) {f : ℕ → V} {a b : V} (hf : IsPathFn G k f a b) (hab : G1.Adj a b) (x : V) :
    ∃ g : ℕ → V, ∃ z, IsPathFn G1 k g x z := by
  classical
  obtain ⟨wa⟩ := hconn.preconnected x a
  obtain ⟨ℓ, p, u', hp, hu', hoff, -⟩ := landing_of_walk (G := G) Finset.univ (pset k f)
    (mem_pset.mpr ⟨0, hf.pos, hf.start⟩) wa (fun v _ => Finset.mem_univ v)
  rcases le_or_gt k (ℓ + 1) with hkl | hkl
  · exact ⟨p, p (k - 1), ⟨hf.pos, hp.start, rfl, fun t ht => hle (hp.adj t (by omega)),
      fun t₁ t₂ h₁ h₂ e => hp.inj t₁ t₂ (by omega) (by omega) e⟩⟩
  · obtain ⟨j, hj, rfl⟩ := mem_pset.mp hu'
    have hf1 : IsPathFn G1 k f a b := hf.mono hle
    have hpl : p ℓ = f j := by simpa using hp.stop
    let c : ℕ → V := fun n => f (n % k)
    have hcadj : ∀ n, G1.Adj (c n) (c (n + 1)) := cyc_adj hk hf1 hab
    have hcinj : ∀ n₁ n₂, n₁ ≤ n₂ → n₂ < n₁ + k → c n₁ = c n₂ → n₁ = n₂ := fun n₁ n₂ h1 h2 e =>
      mod_inj (hf.inj _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) e) h1 h2
    have hcC : ∀ n, c n ∈ pset k f := fun n => mem_pset.mpr ⟨n % k, Nat.mod_lt _ (by omega), rfl⟩
    let g : ℕ → V := fun t => if t ≤ ℓ then p t else c (j + t - ℓ)
    have hg1 : ∀ t, t ≤ ℓ → g t = p t := fun t ht => if_pos ht
    have hg2 : ∀ t, ℓ ≤ t → g t = c (j + t - ℓ) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht'
      · show (if ℓ ≤ ℓ then p ℓ else c (j + ℓ - ℓ)) = f ((j + ℓ - ℓ) % k)
        rw [if_pos le_rfl, Nat.add_sub_cancel, Nat.mod_eq_of_lt hj, hpl]
      · exact if_neg (by omega)
    have key : ∀ s₁ s₂, s₁ < k → s₂ < k → s₁ ≤ s₂ → g s₁ = g s₂ → s₁ = s₂ := by
      intro s₁ s₂ h₁ h₂ hle12 e
      by_cases hs2 : s₂ ≤ ℓ
      · rw [hg1 s₁ (by omega), hg1 s₂ hs2] at e
        exact hp.inj _ _ (by omega) (by omega) e
      by_cases hs1 : s₁ < ℓ
      · rw [hg1 s₁ hs1.le, hg2 s₂ (by omega)] at e
        exact absurd (e ▸ hcC _) (hoff s₁ hs1).2
      · rw [hg2 s₁ (by omega), hg2 s₂ (by omega)] at e
        have := hcinj _ _ (by omega) (by omega) e
        omega
    refine ⟨g, g (k - 1), ⟨by omega, (hg1 0 (Nat.zero_le _)).trans hp.start, rfl, ?_, ?_⟩⟩
    · intro t ht
      rcases lt_or_ge t ℓ with h | h
      · rw [hg1 t h.le, hg1 (t + 1) h]; exact hle (hp.adj t (by omega))
      · rw [hg2 t h, hg2 (t + 1) (by omega), show j + (t + 1) - ℓ = (j + t - ℓ) + 1 by omega]
        exact hcadj _
    · intro t₁ t₂ h₁ h₂ e
      rcases le_total t₁ t₂ with h | h
      · exact key t₁ t₂ h₁ h₂ h e
      · exact (key t₂ t₁ h₂ h₁ h e.symm).symm
