-- Prove2me | solution 1 for WitnessExpansion.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T12:00:28.383543+00:00
-- url     : https://prove2.me/submissions/f3e56171-21e1-4449-8e8f-2801769e0f71

import Mathlib
import Definitions.hex_c0.hex_7a.Def_WitnessExpansion_Framework

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section
namespace WitnessExpansion

theorem haarProb_prob' {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ)) :
    IsProbabilityMeasure (haarProb G) := by
  constructor
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ]
  have := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure))
  simpa using this

theorem wexp_cont {D : Type} [Fintype D] [DecidableEq D] (O ρ : Matrix D D ℂ) :
    Continuous fun U : unitaryGroup D ℂ => wexp O U ρ := by
  unfold wexp
  have hU : Continuous fun U : unitaryGroup D ℂ => (U : Matrix D D ℂ) := continuous_subtype_val
  have : Continuous fun U : unitaryGroup D ℂ =>
      (star (U : Matrix D D ℂ) * O * (U : Matrix D D ℂ) * ρ) :=
    (((continuous_star.comp hU).matrix_mul continuous_const).matrix_mul hU).matrix_mul continuous_const
  exact Complex.continuous_re.comp (this.matrix_trace)

theorem haar_ae_mem {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) : ∀ᵐ U ∂(haarProb G), U ∈ G := by
  unfold haarProb
  rw [ae_map_iff (p := fun U => U ∈ G) measurable_subtype_coe.aemeasurable hG.measurableSet]
  exact Filter.Eventually.of_forall fun x => by
    exact Subgroup.topologicalClosure_minimal G le_rfl hG x.2

theorem haar_open_pos {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (_hG : IsClosed (G : Set (unitaryGroup D ℂ))) (V : Set (unitaryGroup D ℂ)) (hV : IsOpen V)
    (U : unitaryGroup D ℂ) (hUG : U ∈ G) (hUV : U ∈ V) : 0 < haarProb G V := by
  unfold haarProb
  rw [Measure.map_apply measurable_subtype_coe hV.measurableSet]
  have hpos : (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)).IsOpenPosMeasure := inferInstance
  refine IsOpen.measure_pos (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G.topologicalClosure)) (hV.preimage continuous_subtype_val) ⟨⟨U, ?_⟩, hUV⟩
  exact Subgroup.le_topologicalClosure G hUG


theorem std_wexp {D : Type} [Fintype D] [DecidableEq D] (W : Matrix D D ℂ) (U : unitaryGroup D ℂ)
    (ρ : Matrix D D ℂ) (hρ : ρ.trace = 1) :
    wexp (standardize W) U ρ = 1 - (specNorm W)⁻¹ * wexp W U ρ := by
  have hU : star (U : Matrix D D ℂ) * (U : Matrix D D ℂ) = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  unfold wexp standardize
  have : star (U : Matrix D D ℂ) * (1 - ((specNorm W : ℝ) : ℂ)⁻¹ • W) * (U : Matrix D D ℂ) * ρ
      = ρ - ((specNorm W : ℝ) : ℂ)⁻¹ • (star (U : Matrix D D ℂ) * W * (U : Matrix D D ℂ) * ρ) := by
    rw [mul_sub, sub_mul, sub_mul, mul_one, hU, one_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  rw [this, Matrix.trace_sub, Matrix.trace_smul, hρ]
  simp

theorem wexp_free_nonneg {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (G : Subgroup (unitaryGroup D ℂ)) (hGF : IsFreeUnitaryGroup F G) (W : Matrix D D ℂ)
    (hW : ∀ σ ∈ F, 0 ≤ (W * σ).trace.re) (U : unitaryGroup D ℂ) (hU : U ∈ G) (σ : Matrix D D ℂ)
    (hσ : σ ∈ F) : 0 ≤ wexp W U σ := by
  have h := hW _ (hGF U hU σ hσ)
  unfold wexp
  have : (star (U : Matrix D D ℂ) * W * (U : Matrix D D ℂ) * σ).trace
      = (W * ((U : Matrix D D ℂ) * σ * star (U : Matrix D D ℂ))).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp only [Matrix.mul_assoc]
  rw [this]; exact h

theorem specNorm_pos {D : Type} [Fintype D] [DecidableEq D] (W : Matrix D D ℂ) (hW : W ≠ 0) :
    0 < specNorm W := by
  unfold specNorm
  rw [norm_pos_iff]
  intro h
  apply hW
  exact (Matrix.toEuclideanCLM (n := D) (𝕜 := ℂ)).injective (by simpa using h)

theorem essSup_le_of_ae {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (f : unitaryGroup D ℂ → ℝ) (hf : Continuous f) (c : ℝ) (h : ∀ᵐ U ∂(haarProb G), f U ≤ c) :
    essSup f (haarProb G) ≤ c := by
  have := haarProb_prob' G
  obtain ⟨m, hm⟩ := (isCompact_range hf).bddBelow
  unfold essSup
  refine limsup_le_of_le ?_ h
  exact isCoboundedUnder_le_of_le _ (fun U => hm ⟨U, rfl⟩)

theorem lt_essSup_of_pos {D : Type} [Fintype D] [DecidableEq D] (G : Subgroup (unitaryGroup D ℂ))
    (f : unitaryGroup D ℂ → ℝ) (hf : Continuous f) (c : ℝ)
    (h : 0 < haarProb G {U | c < f U}) : c ≤ essSup f (haarProb G) := by
  have := haarProb_prob' G
  obtain ⟨M, hM⟩ := (isCompact_range hf).bddAbove
  unfold essSup
  refine le_limsup_of_frequently_le ?_ ?_
  · rw [Filter.Frequently]
    intro hh
    have : haarProb G {U | c < f U} = 0 := by
      rw [ae_iff] at hh
      refine measure_mono_null ?_ hh
      intro U hU
      simp only [Set.mem_setOf_eq] at hU ⊢
      exact not_not.mpr hU.le
    exact absurd this h.ne'
  · exact isBoundedUnder_of_eventually_le (Filter.Eventually.of_forall fun U => hM ⟨U, rfl⟩)


theorem main {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ States D) (hFne : F.Nonempty) (hFc : Convex ℝ F) (G : Subgroup (unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (unitaryGroup D ℂ))) (hGF : IsFreeUnitaryGroup F G)
    (W : Matrix D D ℂ) (hW : IsResourceWitness F W) :
    let DU : unitaryGroup D ℂ → Set (Matrix D D ℂ) := fun U =>
      {ρ | IsState ρ ∧ (star (U : Matrix D D ℂ) * W * (U : Matrix D D ℂ) * ρ).trace.re < 0}
    let DInf : Set (Matrix D D ℂ) :=
      {ρ | IsState ρ ∧ weThresholdInf (standardize W) G F < weNormInf (standardize W) G ρ}
    (⋃ U ∈ G, DU U) ⊆ DInf ∧ (weThresholdInf (standardize W) G F = 1 → (⋃ U ∈ G, DU U) = DInf) := by
  intro DU DInf
  obtain ⟨_, hWF, ρ0, hρ0s, hρ0⟩ := hW
  have hW0 : W ≠ 0 := by
    rintro rfl
    simp at hρ0
  have hr : 0 < specNorm W := specNorm_pos W hW0
  have hrinv : 0 < (specNorm W)⁻¹ := inv_pos.mpr hr
  have hC : weThresholdInf (standardize W) G F ≤ 1 := by
    unfold weThresholdInf
    apply csSup_le (hFne.image _)
    rintro x ⟨σ, hσ, rfl⟩
    unfold weNormInf
    apply essSup_le_of_ae G _ (wexp_cont _ _) 1
    filter_upwards [haar_ae_mem G hG] with U hU
    rw [std_wexp W U σ (hF hσ).2]
    have := wexp_free_nonneg F G hGF W hWF U hU σ hσ
    nlinarith
  have key : ∀ ρ, IsState ρ → ∀ U : unitaryGroup D ℂ, U ∈ G →
      (star (U : Matrix D D ℂ) * W * (U : Matrix D D ℂ) * ρ).trace.re < 0 →
      weThresholdInf (standardize W) G F < weNormInf (standardize W) G ρ := by
    intro ρ hρ U hU hneg
    have hneg' : wexp W U ρ < 0 := hneg
    have hg : 1 < wexp (standardize W) U ρ := by
      rw [std_wexp W U ρ hρ.2]; nlinarith
    set c := (1 + wexp (standardize W) U ρ) / 2 with hc
    have hpos : 0 < haarProb G {V | c < wexp (standardize W) V ρ} :=
      haar_open_pos G hG _ (isOpen_lt continuous_const (wexp_cont _ _)) U hU (by simp only [Set.mem_setOf_eq]; linarith)
    have := lt_essSup_of_pos G _ (wexp_cont (standardize W) ρ) c hpos
    unfold weNormInf
    linarith
  refine ⟨?_, fun h1 => ?_⟩
  · intro ρ hρ
    simp only [Set.mem_iUnion] at hρ
    obtain ⟨U, hU, hρU, hneg⟩ := hρ
    exact ⟨hρU, key ρ hρU U hU hneg⟩
  · apply Set.Subset.antisymm
    · intro ρ hρ
      simp only [Set.mem_iUnion] at hρ
      obtain ⟨U, hU, hρU, hneg⟩ := hρ
      exact ⟨hρU, key ρ hρU U hU hneg⟩
    · rintro ρ ⟨hρ, hlt⟩
      simp only [Set.mem_iUnion]
      by_contra hcon
      push_neg at hcon
      rw [h1] at hlt
      have : weNormInf (standardize W) G ρ ≤ 1 := by
        unfold weNormInf
        apply essSup_le_of_ae G _ (wexp_cont _ _) 1
        filter_upwards [haar_ae_mem G hG] with U hU
        rw [std_wexp W U ρ hρ.2]
        have h2 : 0 ≤ wexp W U ρ := by
          by_contra hlt2
          exact hcon U hU ⟨hρ, lt_of_not_ge hlt2⟩
        nlinarith
      linarith

end WitnessExpansion

theorem solution {D : Type} [Fintype D] [DecidableEq D] (F : Set (Matrix D D ℂ))
    (hF : F ⊆ WitnessExpansion.States D) (hFne : F.Nonempty) (hFc : Convex ℝ F)
    (G : Subgroup (Matrix.unitaryGroup D ℂ))
    (hG : IsClosed (G : Set (Matrix.unitaryGroup D ℂ))) (hGF : WitnessExpansion.IsFreeUnitaryGroup F G)
    (W : Matrix D D ℂ) (hW : WitnessExpansion.IsResourceWitness F W) :
    let DU : Matrix.unitaryGroup D ℂ → Set (Matrix D D ℂ) := fun U =>
      {ρ | WitnessExpansion.IsState ρ ∧ (star (U : Matrix D D ℂ) * W * (U : Matrix D D ℂ) * ρ).trace.re < 0}
    let DInf : Set (Matrix D D ℂ) :=
      {ρ | WitnessExpansion.IsState ρ ∧ WitnessExpansion.weThresholdInf (WitnessExpansion.standardize W) G F < WitnessExpansion.weNormInf (WitnessExpansion.standardize W) G ρ}
    (⋃ U ∈ G, DU U) ⊆ DInf ∧ (WitnessExpansion.weThresholdInf (WitnessExpansion.standardize W) G F = 1 → (⋃ U ∈ G, DU U) = DInf) :=
  WitnessExpansion.main F hF hFne hFc G hG hGF W hW
