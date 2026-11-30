-- Prove2me | solution 1 for Formalism.MainNotions.ThetaNormsAndLinks.span_Mj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:31:48.357736+00:00
-- url     : https://prove2.me/submissions/14b473f6-abf8-4a9d-8b54-b0b58041fa82

import Mathlib
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_51.hex_44.Def_Formalism_SharpRestriction_Divisibility_ThetaNormsAndLinks
import Theorems.hex_b6.hex_cc.Thm_Formalism_MainNotions_ThetaNormsAndLinks_hermFramePairNormalForm_frameSpan_le_of_generators
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ThetaNormsAndLinks
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped TensorProduct
attribute [instance] QPack.rA QPack.aT QPack.mT QPack.aM QPack.mM
namespace Formalism.MainNotions.ThetaNormsAndLinks
theorem _root_.solution (D : D7) (i : D.ntw.Tw) (j : ℕ) (b : Bool)
    (hS : Submodule.span (FractionRing (D.ntw.O i)) (IntegralHeckeForms.Mall D.nexp i j b : Set (D.nexp.Fm i j b)) =
      IntegralHeckeForms.Fm0 D.nexp i j b) : LiftErrorLocal.spK (LiftErrorLocal.Mj D i j b) = IntegralHeckeForms.V0 D.nexp i j b := by
  apply le_antisymm
  · exact Submodule.span_le.2 fun x hx => hx.2
  · intro x hx
    have h1 : x ∈ Submodule.span (FractionRing (D.ntw.O i)) (IntegralHeckeForms.Mall D.nexp i j b : Set (D.nexp.Fm i j b)) := by
      rw [hS]; exact hermFramePairNormalForm_frameSpan_le_of_generators D i j b hx
    obtain ⟨y, hy, z, rfl⟩ := (IsLocalization.mem_span_iff (nonZeroDivisors (D.ntw.O i))).1 h1
    rw [Submodule.span_eq] at hy
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨hy, ?_⟩)
    have := Submodule.smul_mem (IntegralHeckeForms.V0 D.nexp i j b) (algebraMap (D.ntw.O i) (FractionRing (D.ntw.O i)) z) hx
    rwa [smul_smul, IsLocalization.mk'_spec', map_one, one_smul] at this
end Formalism.MainNotions.ThetaNormsAndLinks
