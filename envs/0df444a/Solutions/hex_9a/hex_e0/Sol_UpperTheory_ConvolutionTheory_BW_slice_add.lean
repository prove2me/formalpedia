-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.slice_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T01:45:19.081219+00:00
-- url     : https://prove2.me/submissions/b12341b0-e753-4da5-8ff7-f51e1fcd5e7c

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Theorems.hex_3b.hex_d0.Thm_UpperTheory_ConvolutionTheory_BW_slice_lin
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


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
variable {b : Blo S r}
namespace UpperTheory.ConvolutionTheory.BW
theorem _root_.solution (b : Blo S r) (t : ℝ) {φ ψ : Sm E (r + s)} (h : Umg φ) (h' : Umg ψ) :
    slice b.f.1 t (φ + ψ).1 = slice b.f.1 t φ.1 + slice b.f.1 t ψ.1 := by
  have := slice_lin b t 1 h h'
  rwa [one_smul, one_smul] at this
end UpperTheory.ConvolutionTheory.BW
