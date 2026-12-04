-- Prove2me | solution 1 for GlobalTheory.Mean4O.dim_le_one_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:57:13.649939+00:00
-- url     : https://prove2.me/submissions/e54f2574-ccee-451d-98da-3c2f3a28fa50

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfSpecializesOfFinite
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.ArInt GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
attribute [instance] ArMod.ring ArMod.int
variable {X Y : Scheme.{0}}
namespace GlobalTheory.Mean4O
theorem _root_.solution (T : Type) [TopologicalSpace T] [T0Space T] [QuasiSober T] :
    topologicalKrullDim T ≤ 1 ↔ ∀ a : T, (∀ b, a ⤳ b → b ⤳ a) ∨ ∀ b, b ⤳ a → a ⤳ b := by
  let := specializationOrder T
  have e : topologicalKrullDim T = Order.krullDim T :=
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T))
  rw [e, Order.krullDim_le_one_iff]
  rfl
end GlobalTheory.Mean4O
