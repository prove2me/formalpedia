-- Prove2me | solution 1 for UpperTheory.Gal.UnramifiedFromSplittingCriterion.Good.top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:01.699594+00:00
-- url     : https://prove2.me/submissions/918cfb47-b730-4892-84dc-7d7c48002f17

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion
namespace UpperTheory.Gal.UnramifiedFromSplittingCriterion
namespace Good
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] : Good (⊤ : Subgroup (G F Ω)) :=
  ⟨isOpen_univ, le_top, fun _ _ _ => trivial⟩
end Good
end UpperTheory.Gal.UnramifiedFromSplittingCriterion
