-- Prove2me | solution 1 for GlobalTheory.Mem.An.ShortWindow.ev_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T14:37:14.879129+00:00
-- url     : https://prove2.me/submissions/eb7fd84f-8027-4a56-b513-266723998b7b

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_a7.hex_8a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__QuadraticHeckeZeroEstimates_ea9382cec28607a3
import Definitions.hex_dc.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPrimesShortIntervalLowerStatement
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeNormOneShortInterval
import Theorems.hex_4f.hex_09.Thm_GlobalTheory_Mem_RayNo_Rel_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.An GlobalTheory.Mem.An.ShortWindow
namespace GlobalTheory.Mem.An.ShortWindow
theorem _root_.solution {a k : ℝ} (ha : 0 < a) (hk : 0 < k) (A D : ℝ) (hD : 0 < D) :
    ∀ᶠ x : ℝ in atTop, A + D * Real.log x ≤ k * x ^ a := by
  have h1 := (isLittleO_log_rpow_atTop ha).bound (c := k / 2 / D) (by positivity)
  have h2 := (tendsto_rpow_atTop ha).eventually_ge_atTop (A / (k / 2))
  filter_upwards [h1, h2, eventually_ge_atTop (0 : ℝ)] with x h1 h2 hx
  have hp : 0 ≤ x ^ a := Real.rpow_nonneg hx a
  rw [Real.norm_of_nonneg hp] at h1
  have h3 : Real.log x ≤ k / 2 / D * x ^ a := (le_abs_self _).trans h1
  have h4 : D * Real.log x ≤ k / 2 * x ^ a := by
    calc D * Real.log x ≤ D * (k / 2 / D * x ^ a) := by gcongr
      _ = k / 2 * x ^ a := by field_simp
  have h5 : A ≤ k / 2 * x ^ a := by
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  linarith
end GlobalTheory.Mem.An.ShortWindow
