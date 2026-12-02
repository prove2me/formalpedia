-- Prove2me | solution 1 for GMCPBandit.Regret.banditStep_eq_of_accurate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:05:49.90816+00:00
-- url     : https://prove2.me/submissions/f1364505-6928-40f3-8e7c-bebab69c42e1

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d K : ℕ} (𝒳 : Set (Fin d → ℝ)) (ν : Measure ℝ)
    (g : ℝ → ℝ → ℝ) (β : Fin K → Fin d → ℝ) (sel : WLSelector d) (tb : ArgmaxRule K)
    (htb : IsArgmaxRule tb) (θ : AlgParams) (t : ℕ) (x : ℕ → Fin d → ℝ) (y v : ℕ → ℝ)
    (u past : ℕ → Fin K) (k : Fin K) (hexp : ¬ explore θ.t0 v t)
    (hU : x t ∈ optRegion 𝒳 ν g β θ.h k)
    (hacc : ∀ j, |meanFn ν g (x t ⬝ᵥ estOn sel (lam1 θ.lam10 d (t - 1)) θ.a
        (randomSet θ.t0 v u j (t - 1)) x y) - meanFn ν g (x t ⬝ᵥ β j)| ≤ θ.h / 4) :
    banditStep ν g sel tb θ t x y v u past = k := by
  classical
  haveI : Nonempty (Fin K) := ⟨k⟩
  set m : Fin K → ℝ := fun j => meanFn ν g (x t ⬝ᵥ β j) with hm
  set mh : Fin K → ℝ := fun j => meanFn ν g (x t ⬝ᵥ estOn sel (lam1 θ.lam10 d (t - 1)) θ.a
    (randomSet θ.t0 v u j (t - 1)) x y) with hmh
  have hgap : ∀ j, j ≠ k → m j + θ.h < m k := by
    intro j hj
    have h1 : m j ≤ maxOther ν g β (x t) k := by
      unfold maxOther
      exact le_ciSup (f := fun j : {j : Fin K // j ≠ k} => meanFn ν g (x t ⬝ᵥ β j))
        (Set.finite_range _).bddAbove ⟨j, hj⟩
    have h2 := hU.2
    simp only [hm]
    linarith
  have hh : 0 ≤ θ.h := by
    have := (abs_nonneg _).trans (hacc k); linarith
  have hacc' : ∀ j, |mh j - m j| ≤ θ.h / 4 := hacc
  have hlt : ∀ i, i ≠ k → mh i < mh k - θ.h / 2 := by
    intro i hi
    have h1 := (abs_le.mp (hacc' i)).2
    have h2 := (abs_le.mp (hacc' k)).1
    have h3 := hgap i hi
    linarith
  have hsup : (⨆ j, mh j) = mh k := by
    refine le_antisymm (ciSup_le fun j => ?_) (le_ciSup (Set.finite_range _).bddAbove k)
    by_cases hj : j = k
    · rw [hj]
    · have := hlt j hj; linarith
  have hshort : (Finset.univ.filter (fun i => (⨆ j, mh j) - θ.h / 2 ≤ mh i)) = {k} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hsup]
    constructor
    · intro hi
      by_contra hne
      have := hlt i hne
      linarith
    · rintro rfl; linarith
  unfold banditStep
  simp only [hexp, if_false]
  change tb (fun k => meanFn ν g (x t ⬝ᵥ estOn sel (lam2 θ.lam20 d (t - 1)) θ.a
      (wholeSet past k (t - 1)) x y)) (Finset.univ.filter (fun i => (⨆ j, mh j) - θ.h / 2 ≤ mh i)) = k
  rw [hshort]
  have := (htb.1 (fun k => meanFn ν g (x t ⬝ᵥ estOn sel (lam2 θ.lam20 d (t - 1)) θ.a
      (wholeSet past k (t - 1)) x y)) {k} (Finset.singleton_nonempty k)).1
  simpa using this

