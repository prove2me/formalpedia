-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBC.eventually_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:07:27.817806+00:00
-- url     : https://prove2.me/submissions/c8939231-98dd-4168-a104-26c339b8d29c

import Definitions.hex_42.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCMean
import Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
import Theorems.hex_a4.hex_da.Thm_Formalism_FourierDecayAlt_P_PBC_eventually_norm_gt
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
namespace Formalism.FourierDecayAlt.P.PBC
theorem _root_.solution (σ : crystallineComparison.V f) : ∀ᶠ x in crystallineComparison.atInfAll f, Good x ∧ Good (x + σ) := by
  have h1 : ∀ v, ∀ᶠ x in crystallineComparison.atInfAll f, x v ≠ 0 ∧ x v + σ v ≠ 0 := by
    intro v
    filter_upwards [eventually_norm_gt v ‖σ v‖] with x hx
    constructor
    · intro h
      rw [h, norm_zero] at hx
      exact absurd hx (not_lt.mpr (norm_nonneg _))
    · intro h
      have e : x v = -σ v := eq_neg_of_add_eq_zero_left h
      rw [e, norm_neg] at hx
      exact lt_irrefl _ hx
  filter_upwards [Filter.eventually_all.mpr h1] with x hx
  exact ⟨fun v => (hx v).1, fun v => (hx v).2⟩
end Formalism.FourierDecayAlt.P.PBC
