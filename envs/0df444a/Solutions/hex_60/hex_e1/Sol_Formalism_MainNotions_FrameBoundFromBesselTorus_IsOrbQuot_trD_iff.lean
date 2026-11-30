-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.IsOrbQuot_trD_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:55:30.348953+00:00
-- url     : https://prove2.me/submissions/81475c1b-d809-4003-b58f-62d27a27cef1

import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Definitions.hex_43.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ContinuousRootCoords
import Theorems.hex_76.hex_b5.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_isOrbQuot_map_iff
import Theorems.hex_a0.hex_bc.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_pairMeas_trD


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
theorem _root_.solution (hκ : 0 < κ) (hτ : 0 < τ) (L : LocBessel k r)
    (hz : inWb k r ((τ : ℂ) • L.z) ∧ 0 < Tz k r ((τ : ℂ) • L.z))
    (hz' : inWb k r ((τ : ℂ) • L.z') ∧ 0 < Tz k r ((τ : ℂ) • L.z'))
    (hπ : IsHCTypeW k r ((τ : ℂ) • L.z) L.u (fun x => L.π (cjI k r κ τ x)))
    (hπ' : IsHCTypeW k r ((τ : ℂ) • L.z') L.u' (fun x => L.π' (cjI k r κ τ x)))
    (hμW : IsHaarOn (UWset k r ((τ : ℂ) • L.z)) (L.μW.map (cjT k r κ τ)) ∧ L.μW.map (cjT k r κ τ) Set.univ = 1)
    (hμW' : IsHaarOn (UWset k r ((τ : ℂ) • L.z')) (L.μW'.map (cjT k r κ τ)) ∧
      L.μW'.map (cjT k r κ τ) Set.univ = 1)
    (g : Mx k r) (μR : Measure (Mt k r)) (ν : Measure (PairSp k r)) {α : ℝ} (hα : 0 < α) :
    IsOrbQuot (trD L κ τ (L.κN * ENNReal.ofReal (deltaN k r κ τ)) hz hz' hπ hπ' hμW hμW') (cj k r κ τ g)
        (ENNReal.ofReal α • μR.map (cjT k r κ τ)) ((ENNReal.ofReal α)⁻¹ • ν.map (phiP k r κ τ)) ↔
      IsOrbQuot L g μR ν :=
  isOrbQuot_map_iff hκ hτ L _ (pairMeas_trD hκ hτ L hz hz' hπ hπ' hμW hμW') g μR ν hα
end Formalism.MainNotions.FrameBoundFromBesselTorus
