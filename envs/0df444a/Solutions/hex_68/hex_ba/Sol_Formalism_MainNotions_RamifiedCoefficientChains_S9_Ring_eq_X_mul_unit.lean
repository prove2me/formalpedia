-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring.eq_X_mul_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:16:38.77609+00:00
-- url     : https://prove2.me/submissions/45a78d6e-c3e4-45a9-b3a8-0831b524efc7

import Mathlib
import Definitions.hex_51.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_EqZeroOfPowDvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
open Polynomial
variable {K : Type} [Field K]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
theorem _root_.solution (s : PowerSeries K) (h0 : PowerSeries.constantCoeff s = 0)
    (h1 : PowerSeries.coeff 1 s ≠ 0) : ∃ u : PowerSeries K, IsUnit u ∧ s = PowerSeries.X * u := by
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr h0
  refine ⟨u, ?_, hu⟩
  have hc : PowerSeries.coeff 1 s = PowerSeries.constantCoeff u := by
    rw [hu]
    first
    | simp [PowerSeries.coeff_succ_X_mul]
    | exact PowerSeries.coeff_succ_X_mul 0 u
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [hc] at h1
  exact isUnit_iff_ne_zero.mpr h1
end Formalism.MainNotions.RamifiedCoefficientChains.S9.Ring
