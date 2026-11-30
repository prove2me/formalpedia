-- Prove2me | solution 1 for Formalism.MainNotions.FrameBoundFromBesselTorus.J_trD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:39.297972+00:00
-- url     : https://prove2.me/submissions/9618991b-c0c6-408c-83ec-0e5089ba56eb

import Definitions.hex_62.hex_12.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StarVecMulDM
import Definitions.hex_ee.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SpanMemOfImage
import Theorems.hex_3b.hex_69.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_phiE_coe
import Theorems.hex_20.hex_12.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_besselIntg_trD
import Theorems.hex_a0.hex_bc.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_pairMeas_trD
import Theorems.hex_80.hex_a2.Thm_Formalism_MainNotions_FrameBoundFromBesselTorus_J_eq_integral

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
set_option linter.unusedVariables false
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
    (F : Mx k r → (L.Wq →L[ℂ] L.Wp)) (g : Mx k r) :
    (trD L κ τ (L.κN * ENNReal.ofReal (deltaN k r κ τ)) hz hz' hπ hπ' hμW hμW').J F (cj k r κ τ g) =
      L.J (fun x => F (cj k r κ τ x)) g := by
  refine (J_eq_integral (trD L κ τ (L.κN * ENNReal.ofReal (deltaN k r κ τ)) hz hz' hπ hπ' hμW hμW') F
    (cj k r κ τ g)).trans ?_
  rw [J_eq_integral, pairMeas_trD hκ hτ, ← phiE_coe hκ hτ, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  exact besselIntg_trD hκ hτ L _ hz hz' hπ hπ' hμW hμW' F g p
end Formalism.MainNotions.FrameBoundFromBesselTorus
