-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.C.Sf.mem_fixU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:36:17.155082+00:00
-- url     : https://prove2.me/submissions/15e783c0-4acf-4ca1-84f3-705c1e7100ce

import Mathlib
import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
import Definitions.hex_1b.hex_88.Def_GroundTheory_AutomorphicForms_SmoothRep
import Definitions.hex_5b.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SfDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic
open scoped InnerProductSpace
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.C.Sf
variable {G : Type} [Group G] [TopologicalSpace G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {S : Type} [AddCommGroup S] [Module ℂ S]
namespace UpperTheory.ConvolutionTheory.C.Sf
theorem _root_.solution {π : UnitaryRep G H} {U : Subgroup G} {v : H} : v ∈ fixU π U ↔ ∀ u ∈ U, π u v = v := Iff.rfl
end UpperTheory.ConvolutionTheory.C.Sf
