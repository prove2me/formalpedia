-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.source_integrality_of_substitution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T15:13:13.244191+00:00
-- url     : https://prove2.me/submissions/ec62bf88-e351-42c7-9b53-2ee2a886316c

import Definitions.hex_86.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_RestrictedWeightFirstTwoEq
import Definitions.hex_be.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Imports
import Definitions.hex_65.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_TheoremIIClosedOfTestBound
import Theorems.hex_77.hex_27.Thm_Formalism_MainNotions_TestSideCounting_primStep_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 MvPolynomial
open Formalism.L2.G.Model (Nv)
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hTr : TransStep) (hSub : SubstPol) (C₀ : ℝ) (hC0 : 0 < C₀) (hSP : ∀ C, C₀ ≤ C → SPStep C)
    (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : SourcePrimitiveIntegrality D CLa Ck Crk Cdeg :=
  fun _ => ⟨C₀, hC0, fun C hC => primStep_of hTr hSub C CLa (hSP C hC)⟩
end Formalism.MainNotions.TestSideCounting
