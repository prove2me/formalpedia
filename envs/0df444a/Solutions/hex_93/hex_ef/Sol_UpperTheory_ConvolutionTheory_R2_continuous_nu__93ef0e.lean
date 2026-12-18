-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.continuous_nu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T00:15:55.58964+00:00
-- url     : https://prove2.me/submissions/48ba9405-3870-45f5-97ee-8e869b54896d

import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Definitions.hex_31.hex_c3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousQuaternaryQuadraticForm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_e7.hex_84.Thm_GroundTheory_Global_continuous_ideleNorm
import Theorems.hex_83.hex_ba.Thm_UpperTheory_ConvolutionTheory_R2_continuous_adelicGL2_det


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
namespace UpperTheory.ConvolutionTheory.R2
theorem _root_.solution : Continuous (nu F : GL (Fin 2) (A E) → (A F)ˣ) := continuous_ideleNorm.comp continuous_adelicGL2_det
end UpperTheory.ConvolutionTheory.R2
