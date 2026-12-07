-- Prove2me | solution 1 for UpperTheory.Gal.UnramifiedFromSplittingCriterion.Good.inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:07:19.911483+00:00
-- url     : https://prove2.me/submissions/e10159ed-d893-4e94-8c9e-824f1a14c515

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm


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
theorem _root_.solution {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {H H' : Subgroup (G F Ω)} (h : Good H) (h' : Good H') :
    Good (H ⊓ H') :=
  ⟨h.isOpen.inter h'.isOpen, le_inf h.comm h'.comm, fun j c hc => ⟨h.real j c hc, h'.real j c hc⟩⟩
end Good
end UpperTheory.Gal.UnramifiedFromSplittingCriterion
