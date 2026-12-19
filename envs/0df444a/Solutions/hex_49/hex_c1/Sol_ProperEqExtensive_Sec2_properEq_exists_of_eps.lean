-- Prove2me | solution 1 for ProperEqExtensive.Sec2.properEq_exists_of_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:40:43.381005+00:00
-- url     : https://prove2.me/submissions/82a49c5a-e992-4f51-a36a-00762155d97f

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem properEq_exists_of_eps' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (h : ∀ ε : ℝ, 0 < ε → ∃ π, G.IsEpsProperEq ε π) :
    ∃ πs, G.IsProperEq πs := by
  have hpos : ∀ t : ℕ, (0 : ℝ) < 1 / ((t : ℝ) + 1) := fun t => by positivity
  choose π hπ using fun t : ℕ => h _ (hpos t)
  have hK : IsCompact (Set.univ.pi fun i => Set.univ.pi fun _ : S i => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun i => isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ t, π t ∈ Set.univ.pi fun i => Set.univ.pi fun _ : S i => Set.Icc (0 : ℝ) 1 := by
    intro t i _ a _
    obtain ⟨⟨hp, hs⟩, -⟩ := hπ t i
    refine ⟨(hp a).le, ?_⟩
    rw [← hs]
    exact Finset.single_le_sum (fun b _ => (hp b).le) (Finset.mem_univ a)
  obtain ⟨a, -, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨a, π ∘ φ, fun t => 1 / ((φ t : ℝ) + 1), fun t => hpos _, ?_, hlim, fun t => hπ (φ t)⟩
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop

end ProperEqExtensive.Sec2

open ProperEqExtensive in
theorem solution {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (h : ∀ ε : ℝ, 0 < ε → ∃ π, G.IsEpsProperEq ε π) :
    ∃ πs, G.IsProperEq πs :=
  ProperEqExtensive.Sec2.properEq_exists_of_eps' G h
