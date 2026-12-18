-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.R2.Dat.bar_rt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T22:51:10.241844+00:00
-- url     : https://prove2.me/submissions/5d7bf513-4a3e-4fdd-accf-914414355fa6

import Definitions.hex_03.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_ContinuousAdelicGL2OfContinuousEntries
import Definitions.hex_21.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnitaryActions_EqAmOfBarEq
import Theorems.hex_43.hex_25.Thm_Reformulated_AutPerF_Acris_smul_algebraMap
import Theorems.hex_c0.hex_77.Thm_Reformulated_AutPerF_AinfInv_smul_algebraMap
import Theorems.hex_20.hex_2b.Thm_Reformulated_AutPerF_BcrisPlus_smul_algebraMap
import Theorems.hex_d3.hex_fd.Thm_Reformulated_AutPerF_Bcris_smul_algebraMap
import Theorems.hex_de.hex_c4.Thm_Reformulated_AutPerF_BdRPlus_smul_algebraMap
import Theorems.hex_47.hex_b9.Thm_Reformulated_AutPerF_BdR_smul_algebraMap
import Theorems.hex_a1.hex_70.Thm_Reformulated_AutPerF_Bst_smul_algebraMap
import Theorems.hex_34.hex_49.Thm_Reformulated_AutPerF_CK_smul_algebraMap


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
theorem _root_.solution (z : E) : D.bar (rt z) = rt (D.σ z) := AdeleBaseChange.smul_algebraMap D.σ z
end UpperTheory.ConvolutionTheory.R2.Dat
