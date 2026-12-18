-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.eq_sv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-17T23:21:31.330679+00:00
-- url     : https://prove2.me/submissions/210d9a09-5673-4801-8ddd-ab4346740e2e

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_2d.hex_35.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_FiniteProjectionSingleSame
import Theorems.hex_11.hex_64.Thm_UpperTheory_ConvolutionTheory_R2_a_ext
import Theorems.hex_e3.hex_7c.Thm_UpperTheory_ConvolutionTheory_R2_pv_sv_of_ne
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open scoped Classical
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.R2
variable {F : Type} [Field F] [NumberField F]
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} {b : A F} (h1 : b.1 = 0) (h2 : ∀ w ≠ v, b.2 w = 0) : b = sv v (b.2 v) :=
  a_ext h1 fun w => by
    by_cases h : w = v
    · subst h; exact (pv_sv _ _).symm
    · rw [pv_sv_of_ne h]; exact h2 w h
end UpperTheory.ConvolutionTheory.R2
