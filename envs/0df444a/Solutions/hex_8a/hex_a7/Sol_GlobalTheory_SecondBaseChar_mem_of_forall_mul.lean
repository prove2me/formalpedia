-- Prove2me | solution 1 for GlobalTheory.SecondBaseChar.mem_of_forall_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:08:29.479579+00:00
-- url     : https://prove2.me/submissions/1b0adc5d-acba-4ac3-9f0a-4efb2a1c345f

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Definitions.hex_70.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationLeOneOfMem
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_9d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselSecondBasePointCharacterTrivialDepthLattic
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.SecondBaseChar
open GlobalTheory.StdFrames (cpt)
variable {D : D7}
namespace GlobalTheory.SecondBaseChar
theorem _root_.solution {I J : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E} (hI : I ≠ 0) {x : D.host.E}
    (h : ∀ β ∈ I, x * β ∈ J) : x ∈ J * I⁻¹ := by
  have hle : FractionalIdeal.spanSingleton (𝓞 D.host.E)⁰ x * I ≤ J := by
    rw [FractionalIdeal.mul_le]
    intro i hi j hj
    obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hi
    rw [smul_mul_assoc]
    exact J.val.smul_mem c (h j hj)
  have h2 := mul_le_mul_left hle I⁻¹
  rw [mul_assoc, mul_inv_cancel₀ hI, mul_one] at h2
  exact h2 (FractionalIdeal.mem_spanSingleton_self _ x)
end GlobalTheory.SecondBaseChar
