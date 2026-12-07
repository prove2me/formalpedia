-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.measurable_reverse_extension_from_per_start_couplings
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:17:19.291911+00:00
-- url     : https://prove2.me/submissions/628baf56-1d2c-4ddb-9d72-a72c5c31677e

import Theorems.hex_43.hex_9b.Thm_Kyprianou_Ch10_LampertiRepair_assemble_original_restored_driver_across_starts
import Theorems.hex_10.hex_5c.Thm_Kyprianou_Ch10_LampertiRepair_full_driver_law_transport
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {D Ω J : Type} [MeasurableSpace D] [MeasurableSpace Ω] [MeasurableSpace J]
    (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (R : Levy.PositiveJumpPaths J) (κ : J → Mass) (hκ : Measurable κ)
    (hR : Levy.HasLevyLaw R) (hInd : IndependentKilling R κ)
    (hExp : HasKilledLaplaceExponent R κ T)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (R.law (x : ℝ)) κ T.killing)
    (P : ℝ → Measure D) (hP : ∀ x, IsProbabilityMeasure (P x))
    (V : ℝ → Time → D → ℝ) (K : ℝ → D → Mass) (π : ℝ → D → Ω)
    (hV : ∀ x t, Measurable (V x t)) (hK : ∀ x, Measurable (K x)) (hπ : ∀ x, Measurable (π x))
    (hRaw : ∀ x : ℝ, (P x).map (fun w => (K x w,fun t => V x t w)) =
      (R.law x).map (fun w => (κ w,fun t => R.path t w)))
    (hCadlag : ∀ x, ∀ᵐ w ∂P x,
      (∀ t, ContinuousWithinAt (fun s => V x s w) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => V x s w) (𝓝[<] t) (𝓝 l) ∧ l ≤ V x t w)
    (hLift : ∀ x : Time, 0 < x → (P (x : ℝ)).map (π (x : ℝ)) = Y.law x)
    (hCopy : ∀ x : Time, 0 < x → ∀ᵐ w ∂P (x : ℝ), ∀ t : Time,
      Killing.atLifetime (V (x : ℝ))
        (Killing.firstLifetime (Levy.firstStrictNegative (V (x : ℝ))) (K (x : ℝ))) t w =
        lampertiReverse Y (π (x : ℝ) w) t) :
    ∃ (Ω' : Type) (m' : MeasurableSpace Ω'),
      letI : MeasurableSpace Ω' := m'
      ∃ (lift : Ω' → Ω) (X : Levy.PositiveJumpPaths Ω') (ζ : Ω' → Mass),
        Measurable lift ∧ Measurable ζ ∧ Levy.HasLevyLaw X ∧ IndependentKilling X ζ ∧ HasKilledLaplaceExponent X ζ T ∧
        (∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) ζ T.killing) ∧
        (∀ x : Time, 0 < x → (X.law (x : ℝ)).map lift = Y.law x) ∧
        ∀ x : Time, 0 < x → ∀ᵐ w ∂X.law (x : ℝ), ∀ t : Time,
          Killing.atLifetime X.path (Killing.firstLifetime (Levy.firstStrictNegative X.path) ζ) t w =
            lampertiReverse Y (lift w) t := by
  have hInit (x : ℝ) : ∀ᵐ w ∂P x, V x 0 w = x := by
    letI := hP x
    let B : Set (Mass × (Time → ℝ)) := {p | p.2 0 = x}
    have hBm : Measurable (fun p : Mass × (Time → ℝ) => p.2 0) := (measurable_pi_apply (0 : Time)).comp measurable_snd
    have hB : MeasurableSet B := hBm (measurableSet_singleton x)
    have H := congrArg (fun m : Measure (Mass × (Time → ℝ)) => m B) (hRaw x)
    rw [Measure.map_apply ((hK x).prodMk (measurable_pi_lambda _ (hV x))) hB,
      Measure.map_apply (hκ.prodMk (measurable_pi_lambda _ R.coordinate_measurable)) hB] at H
    exact (mem_ae_iff_prob_eq_one ((hV x 0) (measurableSet_singleton x))).mpr (H.trans (R.initial x))
  obtain ⟨X,ζ,lift,hRight,hζ,hLiftm,hLaw,hProj,hMatched⟩ :=
    Kyprianou.Ch10.LampertiRepair.assemble_original_restored_driver_across_starts P hP V K π hV hK hπ hInit hCadlag
      (fun w t => lampertiReverse Y w t) hCopy
  let S := Sigma (fun _ : ℝ => D)
  have hSame (x : ℝ) : (X.law x).map (fun w => (ζ w,fun t => X.path t w)) =
      (R.law x).map (fun w => (κ w,fun t => R.path t w)) := (hLaw x).trans (hRaw x)
  obtain ⟨hX,hXI,hXL,hXC⟩ := Kyprianou.Ch10.LampertiRepair.full_driver_law_transport X R ζ κ T hζ hκ hR hInd hExp hE hRight hSame
  exact ⟨S,inferInstance,lift,X,ζ,hLiftm,hζ,hX,hXI,hXL,hXC,fun x hx => (hProj (x : ℝ)).trans (hLift x hx),hMatched⟩
