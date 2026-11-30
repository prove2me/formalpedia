-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.IsRootMeas_trD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:02:10.877291+00:00
-- url     : https://prove2.me/submissions/5ee9255e-d1f7-4053-ae01-e8ecb14ea81c

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
import Theorems.hex_75.hex_a5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isRootMeas_congr_pat
import Theorems.hex_b0.hex_db.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isRootMeas_map_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FrameBoundFromBesselTorus
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.MainNotions.OnePlaceEstimates
variable {k r : ℕ} {κ τ : ℝ}
namespace Formalism.MainNotions.FrameBoundFromBesselTorus
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (L : LocBessel k r) (κN₁ : ENNReal)
    (hz : inWb k r ((τ : ℂ) • L.z) ∧ 0 < Tz k r ((τ : ℂ) • L.z))
    (hz' : inWb k r ((τ : ℂ) • L.z') ∧ 0 < Tz k r ((τ : ℂ) • L.z'))
    (hπ : IsHCTypeW k r ((τ : ℂ) • L.z) L.u (fun x => L.π (cjI k r κ τ x)))
    (hπ' : IsHCTypeW k r ((τ : ℂ) • L.z') L.u' (fun x => L.π' (cjI k r κ τ x)))
    (hμW : IsHaarOn (UWset k r ((τ : ℂ) • L.z)) (L.μW.map (cjT k r κ τ)) ∧ L.μW.map (cjT k r κ τ) Set.univ = 1)
    (hμW' : IsHaarOn (UWset k r ((τ : ℂ) • L.z')) (L.μW'.map (cjT k r κ τ)) ∧
      L.μW'.map (cjT k r κ τ) Set.univ = 1)
    {γ₁ γ : Point ℂ (r + 1)} (hγ : rootPat γ₁ = rootPat γ) (g : Mx k r) (μR : Measure (Mt k r)) :
    IsRootMeas (trD L κ τ κN₁ hz hz' hπ hπ' hμW hμW') γ₁ (cj k r κ τ g)
        (ENNReal.ofReal (alphaPt κ τ γ) • μR.map (cjT k r κ τ)) ↔ IsRootMeas L γ g μR := by
  rw [isRootMeas_congr_pat _ hγ]
  exact isRootMeas_map_iff hκ hτ L _ rfl rfl γ g μR
end Formalism.MainNotions.FrameBoundFromBesselTorus
