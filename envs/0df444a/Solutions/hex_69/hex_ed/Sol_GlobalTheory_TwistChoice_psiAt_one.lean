-- Prove2me | solution 1 for GlobalTheory.TwistChoice.psiAt_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:39:05.671485+00:00
-- url     : https://prove2.me/submissions/f71427d9-c311-403f-813a-87b2363abfa0

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistChoice
variable {D : D7}
theorem solution {Γ A : Type} [Group Γ] [CommGroup A] (b : Bool) (x : Γ) : BlochKatoReduction.Gen.psiAt b (1 : Γ →* A) x = 1 := by
  cases b <;> simp [BlochKatoReduction.Gen.psiAt]
