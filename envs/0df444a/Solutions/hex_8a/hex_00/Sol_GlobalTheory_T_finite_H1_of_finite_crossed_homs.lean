-- Prove2me | solution 1 for GlobalTheory.T.finite_H1_of_finite_crossed_homs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:50:01.316664+00:00
-- url     : https://prove2.me/submissions/b05701d3-42fa-484a-8ddf-0934f59ed930

import Mathlib
import Definitions.hex_4c.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHoms
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_a7.hex_08.Def_GroundTheory_ProfiniteCohomology_ContinuousCochains
import Definitions.hex_73.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteH1OfFiniteCrossedHomsStatement
import Theorems.hex_28.hex_ed.Thm_GlobalTheory_CompanionTheory_Glob_finite_cohomology_one_of_finite_cocycles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory GroundTheory.ProfCoh ReciprocityTheory.Gal Formalism.ConjugateSelfDual
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k G : Type) [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{0} k G) [IsDiscreteRep A], {f : G → A.V | IsLocallyConstant f ∧ ∀ g h : G, f (g * h) = f g + A.ρ g (f h)}.Finite → Finite (cohomology A 1) := by
  first | exact @GlobalTheory.CompanionTheory.Glob.finite_cohomology_one_of_finite_cocycles | exact GlobalTheory.CompanionTheory.Glob.finite_cohomology_one_of_finite_cocycles | (intros; apply GlobalTheory.CompanionTheory.Glob.finite_cohomology_one_of_finite_cocycles <;> assumption)
end _root_.GlobalTheory.T
