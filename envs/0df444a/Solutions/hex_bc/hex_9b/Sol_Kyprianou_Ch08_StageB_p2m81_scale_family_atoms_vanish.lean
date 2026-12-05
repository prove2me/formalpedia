-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m81_scale_family_atoms_vanish
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:13:50.312866+00:00
-- url     : https://prove2.me/submissions/c6c7b829-ab2b-4334-8bff-5e7edbb434b1

import Theorems.hex_15.hex_63.Thm_Kyprianou_Ch08_StageB_p2m81_tail_kernel_laplace_gap
import Theorems.hex_16.hex_83.Thm_Kyprianou_Ch08_StageB_p2m81_geometric_renewal_from_gap
import Theorems.hex_3b.hex_26.Thm_Kyprianou_Ch08_StageB_p2m81_potential_atom_agreement
import Theorems.hex_b4.hex_a8.Thm_Kyprianou_Ch08_StageB_p2m81_drawdown_bound_and_vanishing
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (f : ℝ → ℝ) (hpos : ∀ s : ℝ, 0 < s → 0 < f s)
    (hdraw : ∀ d : ℝ, 0 < d → ∃ ρ : Measure ℝ,
      IsProbabilityMeasure ρ ∧ ρ (Iio (0 : ℝ)) = 0 ∧
      ∀ s : ℝ, 0 < s →
        (f d - f s) * (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂ρ).toReal =
          f d * (1 - s / d)) :
    ∃ (ρd νd : ℝ → Measure ℝ),
      (∀ d : ℝ, 0 < d →
        IsProbabilityMeasure (ρd d) ∧ (ρd d) (Iio (0 : ℝ)) = 0 ∧
        ∀ s : ℝ, 0 < s →
          (f d - f s) * (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂(ρd d)).toReal =
            f d * (1 - s / d)) ∧
      (∀ d : ℝ, 0 < d →
        (νd d) (Iio (0 : ℝ)) = 0 ∧
        (∀ x : ℝ, 0 ≤ x → (νd d) (Iic x) < ⊤) ∧
        (∀ s : ℝ, 0 < s →
          (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂(νd d)) =
            ENNReal.ofReal (s / f s)) ∧
        (∀ x : ℝ, 0 < x →
          (νd d) {x} = ENNReal.ofReal (d / f d) * (ρd d) {x})) ∧
      (∀ x : ℝ, 0 < x → ∀ d1 d2 : ℝ, 0 < d1 → 0 < d2 →
        (νd d1) {x} = (νd d2) {x}) ∧
      (∀ d : ℝ, 1 ≤ d → d / f d ≤ 1 / f 1) ∧
      (∀ x : ℝ, 0 < x →
        Tendsto (fun d : ℝ => (ρd d) {x}) atTop (nhds (0 : ℝ≥0∞))) := by
  classical
  let ρd : ℝ → Measure ℝ := fun d => if hd : 0 < d then Classical.choose (hdraw d hd) else 0
  have hρd (d : ℝ) (hd : 0 < d) :
      IsProbabilityMeasure (ρd d) ∧ (ρd d) (Iio (0 : ℝ)) = 0 ∧
      ∀ s : ℝ, 0 < s →
        (f d - f s) * (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂(ρd d)).toReal =
          f d * (1 - s / d) := by
    simpa [ρd, hd] using Classical.choose_spec (hdraw d hd)
  have build (d : ℝ) (hd : 0 < d) :
      ∃ ν : Measure ℝ, ν (Iio (0 : ℝ)) = 0 ∧
        (∀ x : ℝ, 0 ≤ x → ν (Iic x) < ⊤) ∧
        (∀ s : ℝ, 0 < s →
          (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂ν) = ENNReal.ofReal (s / f s)) ∧
        (∀ x : ℝ, 0 < x → ν {x} = ENNReal.ofReal (d / f d) * (ρd d) {x}) := by
    obtain ⟨hp, hs, he⟩ := hρd d hd
    obtain ⟨κ, hkf, hks, hka, hkg, hkq, s0, hs0, hl⟩ :=
      p2m81_tail_kernel_laplace_gap f hpos d hd (ρd d) hp hs he
    letI : SFinite κ := hkf
    exact p2m81_geometric_renewal_from_gap f hpos d hd (ρd d) hp hs he
      κ hks hka hkg hkq (fun s => ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂κ)
      (fun _ _ => rfl) s0 hs0 hl
  let νd : ℝ → Measure ℝ := fun d => if hd : 0 < d then Classical.choose (build d hd) else 0
  have hν (d : ℝ) (hd : 0 < d) := Classical.choose_spec (build d hd)
  have hνd (d : ℝ) (hd : 0 < d) :
      (νd d) (Iio (0 : ℝ)) = 0 ∧
      (∀ x : ℝ, 0 ≤ x → (νd d) (Iic x) < ⊤) ∧
      (∀ s : ℝ, 0 < s →
        (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-s * y)) ∂(νd d)) = ENNReal.ofReal (s / f s)) ∧
      (∀ x : ℝ, 0 < x → (νd d) {x} = ENNReal.ofReal (d / f d) * (ρd d) {x}) := by
    simpa [νd, hd] using hν d hd
  obtain ⟨hb, hv⟩ := p2m81_drawdown_bound_and_vanishing f hpos hdraw ρd hρd
  refine ⟨ρd, νd, hρd, hνd, ?_, hb, hv⟩
  intro x hx d1 d2 hd1 hd2
  obtain ⟨hs1, _, hl1, _⟩ := hνd d1 hd1
  obtain ⟨hs2, _, hl2, _⟩ := hνd d2 hd2
  exact p2m81_potential_atom_agreement f hpos (νd d1) (νd d2) hs1 hs2 hl1 hl2 x hx
