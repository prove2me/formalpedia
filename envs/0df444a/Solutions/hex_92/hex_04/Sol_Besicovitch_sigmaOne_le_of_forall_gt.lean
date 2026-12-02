-- Prove2me | solution 1 for Besicovitch.sigmaOne_le_of_forall_gt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:23:23.708725+00:00
-- url     : https://prove2.me/submissions/58343728-f8f3-46b3-81f4-74b1e64da56d

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_c2.hex_ad.Def_Besicovitch_Sigma_Basic
public import Theorems.hex_ab.hex_61.Thm_Besicovitch_sigmaOne_le_of_forces

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
open Besicovitch
variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
namespace Besicovitch
theorem _root_.solution {b : ℝ} (hb : 0 ≤ b)
    (hforce : ∀ c : ℝ, b < c → ForcesOneRectifiability X (ENNReal.ofReal c)) :
    sigmaOne X ≤ b := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply sigmaOne_le_of_forces X (add_nonneg hb hε.le)
  exact hforce (b + ε) (lt_add_of_pos_right b hε)
end Besicovitch
