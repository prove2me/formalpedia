-- Prove2me | solution 1 for id_law_h04a_levy_measure
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T07:27:12.518317+00:00
-- url     : https://prove2.me/submissions/4dd48617-4ffd-4633-96fe-9a4e7bbde0be

import Theorems.hex_63.hex_e9.Thm_id_law_h04a_output_top_zero
import Theorems.hex_63.hex_7b.Thm_Kyprianou_Ch10_Grey_reweight_compact_measure_to_levy_measure
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_15.hex_a5.Def_LeanLevy_Levy_InfiniteDivisible
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Real

open MeasureTheory MeasureTheory.Measure ENNReal
open Filter Topology Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

/-- H-R2: apply C-10 to the lemma's M. This is the C-10 conclusion VERBATIM
(a genuine Levy measure pi on Time with the reweight identity against M).
DEVIATION RECORDED: the preferred form also wanted pi's Laplace identity
`∫ (1 - e^{-qz}) ∂π = v(q) - d*q`. That does NOT follow from C-10's
conclusion: C-10 gives only the WEAK Levy condition `∫ min 1 z^2 ∂π < ⊤`,
under which `∫ (1 - e^{-qz}) ∂π` can be infinite (falsify_hr2.py H4:
`ν = z^{-2}dz` on (0,1) has weak integral 1 but truncated Laplace
integrals `1.05 → 2.19 → 3.34`, diverging like `q*log(1/ε)`). The Laplace
identity needs two extra near-0 lemmas — `W = ∫ (1-e^{-z})^{-1} ∂M < ∞`
and `M{0} = 0`, both derivable from the kernel identity by `q → ∞`
one-sided bounds — plus the drift `d = v(1) - W`, which is H-R3's content
(~150–300 lines, unpriced). H-R4 as scoped (via H-08) is therefore gated
on that Laplace-identity lemma, not on this node: H-08 takes FINITE
measures on `ℝ`, so H-R4 must apply it to `(1-e^{-z})π` vs `(1-e^{-z})ν`,
whose Laplace transforms agree exactly when the Laplace identity holds. -/
theorem solution
    (μ : Measure ℝ≥0) [IsProbabilityMeasure μ]
    (μₙ : ℕ → Measure ℝ≥0) (hμ : ∀ n, IsProbabilityMeasure (μₙ n))
    (hroot : ∀ n, 0 < n → μ = (μₙ n).iteratedConv n)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    ∃ (M : FiniteMeasure Mass) (ψ : Time → ℝ) (π : Measure Time),
      ψ = (fun q : Time => Real.log (∫⁻ z : ℝ≥0, ENNReal.ofReal (Real.exp (-(q : ℝ) * (z : ℝ))) ∂μ).toReal) ∧
      (∀ q : Time, 0 < q →
        (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
          (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
            (1-Real.exp (-z.toReal))^2) ∂(M : Measure Mass)) =
          ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1)) ∧
      (M : Measure Mass) {⊤} = 0 ∧
      π {0} = 0 ∧
      (∫⁻ z : Time, min (1 : Mass) ((z : Mass) ^ 2) ∂π) < ⊤ ∧
      ∀ (g : Time → ℝ), Measurable g →
        (∫ z, g z ∂π) =
        ∫ z in Set.Ioo (0 : Mass) ⊤, ((1 - Real.exp (-z.toReal)) ^ 2)⁻¹ * g z.toNNReal ∂(M : Measure Mass) := by
  obtain ⟨M, ψ, hψ, hid, htop⟩ := id_law_h04a_output_top_zero μ μₙ hμ hroot φ hφ
  obtain ⟨π, hπ0, hπlevy, hπid⟩ :=
    Kyprianou.Ch10.Grey.reweight_compact_measure_to_levy_measure (M : Measure Mass)
  exact ⟨M, ψ, π, hψ, hid, htop, hπ0, hπlevy, hπid⟩
