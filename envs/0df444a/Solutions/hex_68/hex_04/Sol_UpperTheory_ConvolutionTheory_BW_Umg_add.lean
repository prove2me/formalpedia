-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Umg.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T01:39:39.27348+00:00
-- url     : https://prove2.me/submissions/77cf2f3c-efef-46e9-b1d7-d73b2a82914c

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Theorems.hex_82.hex_52.Thm_UpperTheory_ConvolutionTheory_BW_umgOps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {S : Set (Pl E)} {n r s : ℕ}
namespace UpperTheory.ConvolutionTheory.BW
namespace Umg
theorem _root_.solution {φ ψ : Sm E n} (h : Umg φ) (h' : Umg ψ) : Umg (φ + ψ) := ((umgOps E n).2 φ h).2.1 ψ h'
end Umg
end UpperTheory.ConvolutionTheory.BW
