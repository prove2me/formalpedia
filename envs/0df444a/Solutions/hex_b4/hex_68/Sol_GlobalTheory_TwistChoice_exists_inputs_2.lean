-- Prove2me | solution 2 for GlobalTheory.TwistChoice.exists_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:26:11.69531+00:00
-- url     : https://prove2.me/submissions/66d9ef06-68ff-4121-91c2-213e128f4a4f

import Mathlib
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_9f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeSame
import Definitions.hex_aa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiedChoiceOfReads
import Theorems.hex_b3.hex_09.Thm_GlobalTheory_TwistChoice_exists_basisOf
import Theorems.hex_ac.hex_5d.Thm_GlobalTheory_TwistChoice_th_fg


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
namespace GlobalTheory.TwistChoice
theorem _root_.solution (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ) (hR : FullRank D E) (hT : IntegralHeckeForms.adm7 D E) :
    ∃ S, ∀ i, D.ntw.NonzeroIndexPlace i → TwIn.Ok ⟨E, N0, S⟩ i := by
  have h : ∀ i j b, ∃ S : Finset (D.nexp.Dat i j b), D.ntw.NonzeroIndexPlace i → j ∈ Finset.Icc 1 D.R.m →
      IntegralHeckeForms.BasisOf D.nexp i j b (IntegralHeckeForms.SgJ D.nexp E i j b) S := fun i j b => by
    by_cases h : D.ntw.NonzeroIndexPlace i ∧ j ∈ Finset.Icc 1 D.R.m
    · obtain ⟨S, hS⟩ := exists_basisOf D.nexp i j b _ (th_fg D.nexp E hT i h.1 j h.2 b)
      exact ⟨S, fun _ _ => hS⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose S hS using h
  exact ⟨S, fun i hi => ⟨hR i hi, fun j hj b => hS i j b hi hj⟩⟩
end GlobalTheory.TwistChoice
