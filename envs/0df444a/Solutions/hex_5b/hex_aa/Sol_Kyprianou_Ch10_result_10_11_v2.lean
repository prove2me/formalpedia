-- Prove2me | solution 1 for Kyprianou.Ch10.result_10_11_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:47:43.754726+00:00
-- url     : https://prove2.me/submissions/87af3e99-edbc-47a4-87d2-90b979c9415f

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_8f.hex_25.Thm_Kyprianou_Ch10_Bridges_conditionedAliveDensityMeasurable
import Theorems.hex_0d.hex_16.Thm_Kyprianou_Ch10_Bridges_zero_exponent_gives_constant_paths
import Theorems.hex_43.hex_96.Thm_Kyprianou_Ch10_Bridges_growing_driver_conditioning_limit
import Theorems.hex_1e.hex_1f.Thm_Kyprianou_Ch10_Bridges_alive_mass_gap_from_early_clock
import Theorems.hex_21.hex_f1.Thm_Kyprianou_Ch10_Grey_non_supercritical_mechanism_zero_or_grows
import Theorems.hex_2a.hex_ff.Thm_Kyprianou_Ch10_Grey_nonnegative_right_slope_is_finite

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Bridges
open Kyprianou.Ch10.StageDConditioning (lemma10_11_source_typeV2 levyAliveLawAt levyDensity)

theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
      ∀ (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters),
        lemma10_11_source_typeV2 X T := by
  intro Ω m
  letI : MeasurableSpace Ω := m
  intro X T hX hL hk hSlope x t hx ht
  obtain ⟨r,hr,hr0⟩ := hSlope
  obtain ⟨ρ,hρ0,hρr,hρ⟩ := Kyprianou.Ch10.Grey.nonnegative_right_slope_is_finite T hk r hr hr0
  have hUnique (s : EReal) (hs : HasRightSlope (Mechanism.psi T) s) : s = r :=
    tendsto_nhds_unique hs hr
  have hn : ¬ SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨s,hs,hs0⟩
    rw [hUnique s hs] at hs0
    exact hs0.not_ge hr0
  have hCrit : CriticalMechanism (Mechanism.psi T) ↔ ρ = 0 := by
    constructor
    · rintro ⟨s,hs,h0⟩
      rw [hUnique s hs] at h0
      exact_mod_cast (hρr.trans h0)
    · intro h0
      refine ⟨r,hr,?_⟩
      rw [← hρr,h0,EReal.coe_zero]
  have hSub (h : SubcriticalMechanism (Mechanism.psi T)) : 0 < ρ := by
    obtain ⟨s,hs,hs'⟩ := h
    rw [hUnique s hs,← hρr] at hs'
    exact_mod_cast hs'
  have H := Kyprianou.Ch10.Grey.non_supercritical_mechanism_zero_or_grows T hk hn
  rcases H with h0 | hg
  · have hc := zero_exponent_gives_constant_paths X T hX hL h0 (x : ℝ)
    let P := X.law (x : ℝ)
    letI : IsProbabilityMeasure P := X.probability _
    have hD : ∀ᵐ w ∂P, levyDensity X x t w = 1 := by
      filter_upwards [hc] with w hw
      have he : {s : Mass | s ≠ ⊤ ∧ X.path s.toNNReal w < 0} = ∅ := by
        ext s
        simp [hw _,(show (0 : ℝ) ≤ (x : ℝ) from x.coe_nonneg).not_gt]
      have ht' : Levy.firstStrictNegative X.path w = ⊤ := by simp [Levy.firstStrictNegative,he]
      have hx' : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
      simp [levyDensity,ht',hw,hx']
    have hmass : levyAliveLawAt X x t univ = 1 := by
      rw [(conditionedAliveDensityMeasurable X hX x t).2 univ MeasurableSet.univ,Measure.restrict_univ,
        lintegral_congr_ae hD]
      change (∫⁻ _ : Ω, (1 : Mass) ∂P) = 1
      simp
    have hρz : ρ = 0 := by
      have hf : Tendsto (fun θ : Time => Mechanism.psi T θ / (θ : ℝ))
          (nhdsWithin (0 : Time) (Ioi 0)) (nhds (0 : ℝ)) := by
        simp [h0,tendsto_const_nhds]
      exact tendsto_nhds_unique hρ hf
    exact ⟨⟨fun _ => hCrit.mpr hρz,fun _ => hmass⟩,
      fun h => ((hSub h).ne' hρz).elim⟩
  · have hl := growing_driver_conditioning_limit X T hX hL hk hg hn x t hx ht univ MeasurableSet.univ
    obtain ⟨hle,hgap⟩ := alive_mass_gap_from_early_clock X T hX hL hk hg hn x t hx ht ρ hρ0 hρ _ hl
    exact ⟨hgap.trans hCrit.symm,fun h => lt_of_le_of_ne hle (fun he => (hSub h).ne' (hgap.mp he))⟩
