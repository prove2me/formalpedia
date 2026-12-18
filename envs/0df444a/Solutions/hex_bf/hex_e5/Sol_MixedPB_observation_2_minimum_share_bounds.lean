-- Prove2me | solution 1 for MixedPB.observation_2_minimum_share_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:46:31.107512+00:00
-- url     : https://prove2.me/submissions/a0dd6a7e-7b61-4d26-ac4c-e34113e98709

import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB in
theorem solution
    {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀ : Finset P) (B_MES α αM : ℝ)
    (π b : Fin n → ℝ)
    (hbudget : B_MES = costSet I P₀ + α * I.budget)
    (hBMES : B_MES ≤ I.budget)
    (hprofile : IsPreallocationProfile I P₀ α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αM) :
    α ≤ αM ∧ αM ≤ B_MES / I.budget := by
  obtain ⟨hα, ⟨hπ, hπsum⟩, ⟨hbp, L, hL, hopt⟩⟩ := hprofile
  obtain ⟨L2, hL2, hαM⟩ := hmin
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hB := I.budget_pos
  -- the two minima coincide
  have hLL2 : L2 = L := by
    obtain ⟨j, hj⟩ := hL.2
    obtain ⟨j2, hj2⟩ := hL2.2
    have h1 := hL.1 j2
    have h2 := hL2.1 j
    linarith
  subst hLL2
  constructor
  · -- compare with the constant profile αB/n
    set c := α * I.budget / n with hc
    have hcnn : 0 ≤ c := by positivity
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, I.n_pos⟩, Finset.mem_univ _⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ (fun i => π i + c) hne
    have hprof' : BudgetProfile I α (fun _ => c) := by
      refine ⟨fun _ => hcnn, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc]
      field_simp
    have hmin' : IsMinimumEndowment π (fun _ => c) (π j + c) :=
      ⟨fun i => hj i (Finset.mem_univ _), ⟨j, rfl⟩⟩
    have := hopt _ _ hprof' hmin'
    have hcL : c ≤ L2 := by linarith [hπ j]
    rw [hαM]
    rw [hc] at hcL
    rw [le_div_iff₀ hB]
    have : α * I.budget ≤ L2 * n := by
      rw [div_le_iff₀ hn] at hcL; linarith
    linarith
  · have hsum : (n : ℝ) * L2 ≤ ∑ i, (π i + b i) := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hL2.1 i)
      simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using this
    rw [Finset.sum_add_distrib, hbp.2] at hsum
    rw [hαM, div_le_div_iff_of_pos_right hB]
    linarith
