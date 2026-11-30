-- Prove2me | solution 1 for GlobalTheory.RunDepth.Model.numOf_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:18:13.489133+00:00
-- url     : https://prove2.me/submissions/a62339ee-f173-490f-9274-e84969e613f6

import Mathlib
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_f9.hex_69.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GaugeUniqC
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RunDepth GlobalTheory.RunDepth.Model
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
namespace GlobalTheory.RunDepth.Model
theorem _root_.solution (L : SizeData₂ D) {j : ℕ} (hj : InR D j) (z : RPl D.R) : (numOf D L).w j z = wj D j (plOf D z) := by
  have h1 : j - 1 < D.R.m := by have := hj.1; have := hj.2; omega
  unfold NumDatum.w NumDatum.eQ wj
  rw [dif_pos (show 1 ≤ j ∧ j ≤ (numOf D L).R.m from hj), dif_pos h1]
  rfl
end GlobalTheory.RunDepth.Model
