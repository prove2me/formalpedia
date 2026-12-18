-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Dat.actG_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:15:38.125424+00:00
-- url     : https://prove2.me/submissions/9a5af6c8-a6a6-4a44-b400-237e276670f2

import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm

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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (D : Dat F E)
open UpperTheory.ConvolutionTheory.R2.Dat
namespace UpperTheory.ConvolutionTheory.R2.Dat
theorem _root_.solution (h : GL (Fin 2) (A E)) : (D.actG h).val = D.actM h := rfl
end UpperTheory.ConvolutionTheory.R2.Dat
