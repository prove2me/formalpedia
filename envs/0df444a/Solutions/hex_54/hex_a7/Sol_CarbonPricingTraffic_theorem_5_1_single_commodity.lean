-- Prove2me | solution 1 for CarbonPricingTraffic.theorem_5_1_single_commodity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:28:15.78803+00:00
-- url     : https://prove2.me/submissions/154c08ef-abae-4440-a143-7983fc50d1a3

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine
import Definitions.hex_9b.hex_21.Def_CarbonPricingTraffic_SegmentQP
import Theorems.hex_a9.hex_b7.Thm_CarbonPricingTraffic_equilibrium_loads_curve
import Theorems.hex_41.hex_91.Thm_CarbonPricingTraffic_lemma_5_2_qp_solvable

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (h1 : N.nI = 1) :
    ∃ (x : ℝ → Fin N.nI × Fin N.nE → ℝ) (n : ℕ),
      (∀ s : ℝ, 0 ≤ s → ∃ y ∈ N.WEq hN s, N.ceFlow y = x s) ∧
      IsContPiecewiseAffine x n ∧
      (n : ℝ) ≤ 2 * 2 ^ (N.nI * N.nE) * ((N.K : ℝ) + 1) ^ N.nE := by
  classical
  have hex : ∀ s : ℝ, 0 ≤ s → ∃ y, y ∈ N.WEq hN s := fun s hs => by
    obtain ⟨z, -, -, hz⟩ := lemma_5_2_qp_solvable N hN s hs
    exact ⟨z.1, hz⟩
  choose! Y hY using hex
  set ℓ : ℝ → Fin N.nE → ℝ := fun s e => N.load (Y s) e with hℓdef
  have hℓ : ∀ s, 0 ≤ s → ∃ y ∈ N.WEq hN s, ∀ e, N.load y e = ℓ s e :=
    fun s hs => ⟨Y s, hY s hs, fun e => rfl⟩
  obtain ⟨n, ⟨hcont, t, ht0, htm, hseg, htail⟩, hn⟩ := equilibrium_loads_curve N hN ℓ hℓ
  have hsub : ∀ i i' : Fin N.nI, i' = i := fun i i' =>
    Fin.ext (by have := i.isLt; have := i'.isLt; omega)
  have hce : ∀ y : N.PFlow, ∀ ie : Fin N.nI × Fin N.nE, N.ceFlow y ie = N.load y ie.2 := by
    intro y ie
    simp only [PANetwork.ceFlow, PANetwork.load]
    rw [Fintype.sum_sigma, Finset.sum_eq_single ie.1]
    · intro i' _ hi'; exact absurd (hsub ie.1 i') hi'
    · intro h; exact absurd (Finset.mem_univ _) h
  have haff : ∀ S : Set ℝ, AffineOnSet ℓ S →
      AffineOnSet (fun s (ie : Fin N.nI × Fin N.nE) => ℓ s ie.2) S := by
    rintro S ⟨a, b, h⟩
    refine ⟨fun ie => a ie.2, fun ie => b ie.2, fun s hs => funext fun ie => ?_⟩
    have := congrFun (h s hs) ie.2
    simpa using this
  refine ⟨fun s ie => ℓ s ie.2, n, fun s hs => ⟨Y s, hY s hs, funext fun ie => hce _ ie⟩,
    ⟨?_, t, ht0, htm, fun k => haff _ (hseg k), haff _ htail⟩, hn⟩
  exact (continuous_pi fun ie : Fin N.nI × Fin N.nE => continuous_apply ie.2).comp_continuousOn hcont
