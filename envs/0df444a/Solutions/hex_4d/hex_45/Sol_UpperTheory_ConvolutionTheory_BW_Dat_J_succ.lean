-- Prove2me | solution 1 for UpperTheory.ConvolutionTheory.BW.Dat.J_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T02:23:58.319305+00:00
-- url     : https://prove2.me/submissions/93e3a088-e059-4230-b56f-df2d05102bea

import Definitions.hex_a7.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_SliceShift
import Definitions.hex_2f.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_UmgOps
import Definitions.hex_47.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceBound
import Definitions.hex_48.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceUmg
import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Theorems.hex_07.hex_f7.Thm_UpperTheory_ConvolutionTheory_BW_Dat_sum_succ
import Theorems.hex_64.hex_5a.Thm_UpperTheory_ConvolutionTheory_BW_Dat_size_succ
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open UpperTheory.ConvolutionTheory.BW.Dat
variable (b : Blo S r) (d : Dat S s)
namespace UpperTheory.ConvolutionTheory.BW.Dat
theorem _root_.solution (j : Fin d.len) : (cons b d).J (sc b d j) =
    ((d.size j * Module.finrank ℚ E : ℕ) : ℂ)⁻¹ • ∑ τ : E →+* ℂ, ∑ i ∈ Finset.univ.filter fun i => d.idx i = j,
      Eop τ (Fin.natAdd r i) (Fin.natAdd r i) := by
  rw [J, size_succ]
  exact congrArg _ (Finset.sum_congr rfl fun τ _ => sum_succ b d _ j)
end UpperTheory.ConvolutionTheory.BW.Dat
