-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Glob.oneCochainFun_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:43:15.834131+00:00
-- url     : https://prove2.me/submissions/0841f26b-f08e-45c8-8a8d-20513fbde41f

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHoms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Glob
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
namespace GlobalTheory.CompanionTheory.Glob
theorem _root_.solution {k G : Type} [CommRing k] [Group G] [TopologicalSpace G]
    (A : Rep.{0} k G) : Function.Injective (oneCochainFun A) := by
  intro c c' h
  apply Subtype.ext
  funext x
  have hx : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i 0)
  rw [hx]
  exact congrFun h (x 0)
end GlobalTheory.CompanionTheory.Glob
