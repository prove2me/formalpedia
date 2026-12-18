-- Prove2me | solution 1 for KIIDEdgeMatch.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:12:20.456655+00:00
-- url     : https://prove2.me/submissions/7893975f-3bb0-4d5a-81d4-56d354e62049

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms
import Theorems.hex_06.hex_f8.Thm_KIIDEdgeMatch_theorem_3_12
import Theorems.hex_26.hex_a4.Thm_KIIDEdgeMatch_theorem_3_9

universe u

open Classical

namespace KIIDEdgeMatch
namespace Thm31

theorem exists_maxMatching {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) :
    ∃ M : Finset E, G.IsMaxMatching M := by
  have hne : ((Finset.univ : Finset (Finset E)).filter
      (EdmondsMatching65.Polyhedron.IsMatching G.toGraph)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by intro e he; simp at he⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image _ Finset.card hne
  refine ⟨M, (Finset.mem_filter.mp hM).2, fun M' hM' => ?_⟩
  have := hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)
  simpa using this

noncomputable def Mstar {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) : Finset E :=
  Classical.choose (exists_maxMatching G)

theorem Mstar_spec {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) :
    G.IsMaxMatching (Mstar G) :=
  Classical.choose_spec (exists_maxMatching G)

noncomputable def alg {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) : OnlineAlg E :=
  if G.HasPerfectMatching then G.bsmAlg (Mstar G) 0.01 0.95 else G.bsmAlg (Mstar G) 0.0034 0.98

theorem expOpt_nonneg {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) : 0 ≤ G.expOpt := by
  unfold TypeGraph.expOpt expect
  apply div_nonneg
  · exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  · positivity

end Thm31
end KIIDEdgeMatch

open KIIDEdgeMatch

theorem solution :
    ∃ A : ∀ {V E : Type u} [Fintype V] [Fintype E], TypeGraph V E → OnlineAlg E,
    ∃ N : ℕ, ∀ (V E : Type u) [Fintype V] [Fintype E] (G : TypeGraph V E), N ≤ G.nu →
      0.6342 * G.expOpt ≤ G.expAlg (A G) ∧
        (G.HasPerfectMatching → 0.6383 * G.expOpt ≤ G.expAlg (A G)) := by
  obtain ⟨N1, h1⟩ := theorem_3_12.{u}
  obtain ⟨N2, h2⟩ := theorem_3_9.{u}
  refine ⟨fun G => Thm31.alg G, max N1 N2, ?_⟩
  intro V E _ _ G hN
  have hN1 : N1 ≤ G.nu := (le_max_left _ _).trans hN
  have hN2 : N2 ≤ G.nu := (le_max_right _ _).trans hN
  by_cases hPM : G.HasPerfectMatching
  · have hA : Thm31.alg G = G.bsmAlg (Thm31.Mstar G) 0.01 0.95 := by
      unfold Thm31.alg; rw [if_pos hPM]
    have hb := h2 V E G hPM hN2 (Thm31.Mstar G) (Thm31.Mstar_spec G)
    have h0 := Thm31.expOpt_nonneg G
    refine ⟨?_, fun _ => ?_⟩
    · show 0.6342 * G.expOpt ≤ G.expAlg (Thm31.alg G)
      rw [hA]
      have : (0.6342 : ℝ) * G.expOpt ≤ 0.6383 * G.expOpt := by nlinarith
      exact this.trans hb
    · show 0.6383 * G.expOpt ≤ G.expAlg (Thm31.alg G)
      rw [hA]; exact hb
  · have hA : Thm31.alg G = G.bsmAlg (Thm31.Mstar G) 0.0034 0.98 := by
      unfold Thm31.alg; rw [if_neg hPM]
    refine ⟨?_, fun h => absurd h hPM⟩
    show 0.6342 * G.expOpt ≤ G.expAlg (Thm31.alg G)
    rw [hA]
    exact h1 V E G hN1 (Thm31.Mstar G) (Thm31.Mstar_spec G)
