-- Prove2me | solution 1 for ProperEqExtensive.Sec2.perfectEq_exists_of_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:57:18.71732+00:00
-- url     : https://prove2.me/submissions/8134a686-082e-44e4-b6ca-bf336fa7ae3f

import Mathlib
import Definitions.hex_db.hex_8c.Def_ProperEqExtensive_Game

open Filter Topology

namespace ProperEqExtensive.Sec2

open ProperEqExtensive

theorem perfectEq_exists_of_eps' {ι : Type} [Fintype ι] {S : ι → Type} [∀ i, Fintype (S i)]
    (G : NFGame ι S) (h : ∀ ε : ℝ, 0 < ε → ∃ π, G.IsEpsPerfectEq ε π) :
    ∃ πs, G.IsPerfectEq πs := by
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
    (G : NFGame ι S) (h : ∀ ε : ℝ, 0 < ε → ∃ π, G.IsEpsPerfectEq ε π) :
    ∃ πs, G.IsPerfectEq πs :=
  ProperEqExtensive.Sec2.perfectEq_exists_of_eps' G h
