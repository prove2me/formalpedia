-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BottomRowCoordinates.point_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:45.962692+00:00
-- url     : https://prove2.me/submissions/771de443-dc13-444f-b83b-07f9c72dcd06

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_8d.hex_9e.Def_GroundTheory_AutomorphicForms_GL2_IdeleModuleDetOfMemMaxCompact
import Definitions.hex_73.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergUnfolding
import Theorems.hex_04.hex_71.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_md_pos
import Theorems.hex_0e.hex_4b.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_Dt_pt
import Theorems.hex_75.hex_ba.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_pt_eq
import Theorems.hex_29.hex_f8.Thm_GlobalTheory_CompanionTheory_BottomRowCoordinates_real_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BottomRowCoordinates
namespace GlobalTheory.CompanionTheory.BottomRowCoordinates
theorem _root_.solution {H : G2 → ℂ} (hH : Aut H) {M : ℕ} {Cd : ℝ}
    (hCd : ∀ x (a : Jd) (κ : KA), ‖H (uni2 x * dg2 a 1 * κ.1)‖ ≤ Cd * min 1 (md a)⁻¹ ^ M)
    (σ : ℝ) (x : 𝔸[ℚ]) (a z : Jd) (κ : KA) (P : ℝ≥0∞) :
    (‖H (pt x a z κ.1)‖ₑ * ENNReal.ofReal (Dt (pt x a z κ.1) ^ σ)) * P * ENNReal.ofReal (md a)⁻¹ ≤
      (ENNReal.ofReal Cd * ENNReal.ofReal (min 1 (md a)⁻¹ ^ M * md a ^ (σ - 1))) *
        (P * ENNReal.ofReal (md z ^ (2 * σ))) := by
  have hu := md_pos a
  have hw := md_pos z
  have hm : 0 ≤ min 1 (md a)⁻¹ ^ M := by positivity
  have hE : ‖H (pt x a z κ.1)‖ₑ ≤ ENNReal.ofReal Cd * ENNReal.ofReal (min 1 (md a)⁻¹ ^ M) := by
    rw [pt_eq, hH.cen, ← ENNReal.ofReal_mul' hm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hCd x a κ)
  have e1 : ENNReal.ofReal (Dt (pt x a z κ.1) ^ σ) * ENNReal.ofReal (md a)⁻¹ =
      ENNReal.ofReal (md a ^ (σ - 1)) * ENNReal.ofReal (md z ^ (2 * σ)) := by
    rw [Dt_pt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), real_id hu hw]
  have e2 : ENNReal.ofReal (min 1 (md a)⁻¹ ^ M * md a ^ (σ - 1)) =
      ENNReal.ofReal (min 1 (md a)⁻¹ ^ M) * ENNReal.ofReal (md a ^ (σ - 1)) :=
    ENNReal.ofReal_mul hm
  calc (‖H (pt x a z κ.1)‖ₑ * ENNReal.ofReal (Dt (pt x a z κ.1) ^ σ)) * P * ENNReal.ofReal (md a)⁻¹
      = ‖H (pt x a z κ.1)‖ₑ * (ENNReal.ofReal (Dt (pt x a z κ.1) ^ σ) * ENNReal.ofReal (md a)⁻¹) * P := by ring
    _ ≤ (ENNReal.ofReal Cd * ENNReal.ofReal (min 1 (md a)⁻¹ ^ M)) *
          (ENNReal.ofReal (md a ^ (σ - 1)) * ENNReal.ofReal (md z ^ (2 * σ))) * P := by
        rw [e1]; gcongr
    _ = _ := by rw [e2]; ring
end GlobalTheory.CompanionTheory.BottomRowCoordinates
