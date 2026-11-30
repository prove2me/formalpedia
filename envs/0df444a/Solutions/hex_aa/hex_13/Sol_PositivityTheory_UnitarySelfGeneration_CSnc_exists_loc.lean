-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.CSnc.exists_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T13:44:12.161697+00:00
-- url     : https://prove2.me/submissions/3acbc7df-5a20-4b9c-b515-63e9ce3d952c

import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_e5.hex_55.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_GMonomial
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_b3.hex_a9.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_SmoothContinuousAt
import Theorems.hex_1d.hex_5c.Thm_PositivityTheory_UnitarySelfGeneration_CSnc_section_zero
import Theorems.hex_ed.hex_2b.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holoOn_of_compat
import Theorems.hex_83.hex_a4.Thm_PositivityTheory_UnitarySelfGeneration_HolomorphicMinorCharts_holo_compat
import Theorems.hex_c1.hex_0d.Thm_PositivityTheory_UnitarySelfGeneration_g_monomial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.CSnc
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P Filter Topology Set Asymptotics HolomorphicMinorCharts
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.UnitarySelfGeneration.CSnc
theorem _root_.solution {A : FinHolAtlas e X} {L₀ L : LocPot X} {s₀ s : X → X → ℂ} {n : ℕ} {m₀ : Fin n → ℕ}
    {W : Fin n → Set X} (h₀ : IsSNC A L₀ s₀ m₀ W) (hs : IsSection A L s) (hb : bdry s ⊆ {x | s₀ x x = 0})
    (hz : ∀ x x', ∀ y ∈ L₀.U x ∩ L₀.U x', (s₀ x y = 0 ↔ s₀ x' y = 0)) (x : X) :
    ∃ ψ σ mm, Loc A L s W x ψ σ mm := by
  classical
  obtain ⟨ψ, hψ, hx, hU, σ, hσ, hW, u₀, -, hu₀, hE⟩ := h₀ x
  set c := ψ x with hc
  have hO : ψ.target ∩ ψ.symm ⁻¹' L.U x ∩ {v | ∀ i, c i ≠ 0 → v i ≠ 0} ∈ 𝓝 c := by
    refine inter_mem ((ψ.isOpen_inter_preimage_symm (L.isOpen_U x)).mem_nhds
      ⟨ψ.map_source hx, by rw [Set.mem_preimage, hc, ψ.left_inv hx]; exact L.mem_U x⟩) ?_
    refine eventually_all.mpr fun i => ?_
    by_cases hi : c i = 0
    · exact Eventually.of_forall fun v h => absurd hi h
    · filter_upwards [(continuous_apply i).continuousAt.eventually_ne hi] with v hv _ using hv
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hO
  have hsh : ∀ z ∈ Metric.ball (0 : Fin e → ℂ) r, z + c ∈ Metric.ball c r := fun z hz => by
    simpa using hz
  obtain ⟨mm, u, hm, hu, hu0, hF⟩ := g_monomial e (Finset.univ.filter fun i => c i = 0 ∧ ∃ k, σ k = some i)
    (fun z => s x (ψ.symm (z + c))) r hr
    (fun z hz => AnalyticAt.comp (g := s x ∘ ψ.symm) (f := fun z => z + c)
      (holo_compat hψ (hs.1 x) (hball (hsh z hz)).1.1 (hball (hsh z hz)).1.2) (analyticAt_id.add analyticAt_const))
    (by
      intro z hzb hS h0
      obtain ⟨⟨h1, h2⟩, h3⟩ := hball (hsh z hzb)
      have h4 := ψ.map_target h1
      have h5 : s₀ x (ψ.symm (z + c)) = 0 :=
        (hz x _ _ ⟨hU h4, L₀.mem_U _⟩).mpr (hb (section_zero hs h2 (L.mem_U _) h0))
      rw [hE _ h4, mul_eq_zero, Finset.prod_eq_zero_iff] at h5
      obtain ⟨k, -, hk⟩ := h5.resolve_left (hu₀ _ h4)
      rcases h : σ k with _ | i
      · simp [h] at hk
      · simp only [h, ψ.right_inv h1] at hk
        have h6 := eq_zero_of_pow_eq_zero hk
        by_cases hi : c i = 0
        · exact hS i (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hi, k, h⟩)
            (by simpa [hi] using h6)
        · exact h3 i hi h6)
  have hop : IsOpen (ψ.source ∩ ψ ⁻¹' Metric.ball c r) := ψ.isOpen_inter_preimage Metric.isOpen_ball
  have hsub : ∀ y, ψ y ∈ Metric.ball c r → ψ y - c ∈ Metric.ball (0 : Fin e → ℂ) r := fun y hy => by
    simpa [dist_eq_norm] using hy
  have hm' : ∀ i, mm i ≠ 0 → c i = 0 ∧ ∃ k, σ k = some i := fun i hi => by
    by_contra h
    exact hi (hm i (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h))
  refine ⟨ψ.restrOpen _ hop, σ, mm, fun j => ⟨(hψ j).1.mono fun v hv => ⟨hv.1, hv.2.1⟩,
    (hψ j).2.mono fun v hv => ⟨hv.1.1, hv.2⟩⟩, ⟨hx, hx, Metric.mem_ball_self hr⟩, fun y hy => ?_, hσ, fun k => ?_, hm',
    fun y => u (ψ y - c), ?_, fun y hy => hu0 _ (hsub y hy.2.2), fun y hy => ?_⟩
  · have := (hball hy.2.2).1.2
    rwa [Set.mem_preimage, ψ.left_inv hy.1] at this
  · ext y
    constructor
    · rintro ⟨h1, h2⟩
      have : y ∈ W k ∩ ψ.source := ⟨h1, h2.1⟩
      rw [hW] at this
      exact ⟨h2, this.2⟩
    · rintro ⟨h1, h2⟩
      have : y ∈ W k ∩ ψ.source := by rw [hW]; exact ⟨h1.1, h2⟩
      exact ⟨this.1, h1⟩
  · exact holoOn_of_compat hψ (G := fun v => u (v - c)) (fun y hy => hy.1) fun y hy =>
      AnalyticAt.comp (g := u) (f := fun v => v - c) (hu _ (hsub y hy.2.2)) (analyticAt_id.sub analyticAt_const)
  · have := hF _ (hsub y hy.2.2)
    simp only [sub_add_cancel, ψ.left_inv hy.1] at this
    rw [this]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : mm i = 0
    · simp [hi]
    · rw [Pi.sub_apply, (hm' i hi).1, sub_zero]
      rfl
end PositivityTheory.UnitarySelfGeneration.CSnc
