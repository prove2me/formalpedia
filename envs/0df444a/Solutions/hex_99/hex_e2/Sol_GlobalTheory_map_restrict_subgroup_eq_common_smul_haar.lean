-- Prove2me | solution 1 for GlobalTheory.map_restrict_subgroup_eq_common_smul_haar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:34:29.898863+00:00
-- url     : https://prove2.me/submissions/33b29096-0641-4769-bd5b-3e40f25424aa

import Mathlib
import Definitions.hex_76.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MapRestrictSubgroupEqCommonSmulHaar
import Theorems.hex_3e.hex_26.Thm_GlobalTheory_map_restrict_subgroup_eq_smul_haar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped ENNReal
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] (H : Subgroup G), MeasurableSet (H : Set G) → μ H ≠ 0 → ∀ (ι : Type) (R : ι → Type) [∀ k, Group (R k)] [∀ k, TopologicalSpace (R k)] [∀ k, IsTopologicalGroup (R k)] [∀ k, T2Space (R k)] [∀ k, LocallyCompactSpace (R k)] [∀ k, SecondCountableTopology (R k)] [∀ k, MeasurableSpace (R k)] [∀ k, BorelSpace (R k)] (ν : ∀ k, Measure (R k)) [∀ k, (ν k).IsHaarMeasure] (ψ : ∀ k, G →* R k), (∀ k, Measurable (ψ k)) → (∀ k t, ∃ h ∈ H, ψ k h = t) → (∀ k t, ∃ W ∈ 𝓝 t, μ ((H : Set G) ∩ ψ k ⁻¹' W) ≠ ⊤) → (∀ k k', ∃ (e : R k ≃ᵐ R k') (α : R k → R k) (u : R k), MeasurePreserving e (ν k) (ν k') ∧ Measurable α ∧ (∀ g, ψ k' g = e (α (ψ k g))) ∧ ∀ t, α (α t) = u⁻¹ * t * u) → ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ ∀ k, (μ.restrict H).map (ψ k) = κ • ν k := by
  intro G _ _ _ μ _ _ H hH hμ ι R _ _ _ _ _ _ _ _ ν _ ψ hψ hs hf hc
  choose κ h0 htop hκ hR using fun k =>
    map_restrict_subgroup_eq_smul_haar G μ H hH hμ (R k) (ν k) (ψ k) (hψ k) (hs k) (hf k)
  have key : ∀ k k', κ k = κ k' := by
    intro k k'
    obtain ⟨e, α, u, he, hα, hψe, hαα⟩ := hc k k'
    have := hR k
    have h1 : κ k' • ν k' = (κ k • (ν k).map α).map e := by
      rw [← hκ k', ← Measure.map_smul, ← hκ k, Measure.map_map hα (hψ k),
        Measure.map_map e.measurable (hα.comp (hψ k))]
      congr 1
      funext g
      exact hψe g
    have h2 : κ k' • ν k = κ k • (ν k).map α := by
      have := congrArg (Measure.map e.symm) h1
      rw [Measure.map_smul, (he.symm e).map_eq, MeasurableEquiv.map_symm_map] at this
      exact this
    have h3 : ((ν k).map α).map α = ν k := by
      rw [Measure.map_map hα hα]
      have : α ∘ α = (fun t => t * u) ∘ (fun t => u⁻¹ * t) := funext hαα
      rw [this, ← Measure.map_map (measurable_mul_const u) (measurable_const_mul u⁻¹),
        map_mul_left_eq_self, map_mul_right_eq_self]
    have h4 : κ k' • (ν k).map α = κ k • ν k := by
      have := congrArg (Measure.map α) h2
      rw [Measure.map_smul, Measure.map_smul, h3] at this
      exact this
    have h5 : (κ k' * κ k') • ν k = (κ k * κ k) • ν k := by
      rw [mul_smul, h2, smul_comm, h4, mul_smul]
    obtain ⟨K⟩ : Nonempty (TopologicalSpace.PositiveCompacts (R k)) := inferInstance
    have hK0 : ν k K ≠ 0 :=
      (Measure.measure_pos_of_nonempty_interior (ν k) K.interior_nonempty).ne'
    have hKt : ν k K ≠ ⊤ := K.isCompact.measure_ne_top
    have h6 := congrArg (fun m : Measure (R k) => m K) h5
    simp only [Measure.smul_apply, smul_eq_mul] at h6
    have h7 : κ k' * κ k' = κ k * κ k := (ENNReal.mul_left_inj hK0 hKt).1 h6
    rcases lt_trichotomy (κ k) (κ k') with h | h | h
    · exact absurd h7 (ENNReal.mul_lt_mul h h).ne'
    · exact h
    · exact absurd h7 (ENNReal.mul_lt_mul h h).ne
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨k₀⟩⟩
  · exact ⟨1, one_ne_zero, ENNReal.one_ne_top, fun k => hι.elim k⟩
  · exact ⟨κ k₀, h0 k₀, htop k₀, fun k => by rw [hκ k, key k k₀]⟩
end GlobalTheory
