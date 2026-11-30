-- Prove2me | solution 1 for PI.VolStabS.HasDens.le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:48:10.409434+00:00
-- url     : https://prove2.me/submissions/9761c9de-b7c7-4ae9-8eda-3abe4c9e6f5a

import Mathlib
import Definitions.hex_0d.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibFour
import Definitions.hex_3c.hex_3e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensVGen
import Theorems.hex_e3.hex_a3.Thm_PI_VolStabS_HasDens_sub
import Theorems.hex_bd.hex_7c.Thm_PI_VolStabS_nonneg_of_setIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.VolStabS
open MeasureTheory Topology Set Filter
open scoped Pointwise
variable {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V]
  [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
  {μ : Measure V} {f : V → Y} {ι : X → Y} {ν : Measure X}
namespace PI.VolStabS
namespace HasDens
theorem _root_.solution [LocallyCompactSpace X] [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]
    {φ₁ φ₂ : V → ℝ} {g₁ g₂ : X → ℝ}
    (h₁ : HasDens μ f ι ν φ₁ g₁) (h₂ : HasDens μ f ι ν φ₂ g₂) (hle : ∀ v, φ₁ v ≤ φ₂ v) (b : X) :
    g₁ b ≤ g₂ b := by
  have h := h₂.sub h₁
  have := nonneg_of_setIntegral (ν := ν) _ h.2.1 (fun S hS => by
    rw [← h.2.2 S hS]
    exact integral_nonneg fun v => sub_nonneg.2 (hle v)) b
  linarith
end HasDens
end PI.VolStabS
