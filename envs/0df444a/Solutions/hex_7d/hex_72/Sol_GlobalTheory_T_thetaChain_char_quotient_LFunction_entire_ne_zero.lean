-- Prove2me | solution 1 for GlobalTheory.T.thetaChain_char_quotient_LFunction_entire_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:42:15.828816+00:00
-- url     : https://prove2.me/submissions/ff2cebb0-ad6f-4b1e-b320-c9c1336e9b18

import Mathlib
import Definitions.hex_ce.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCharQuotientLFunctionEntireNeZero
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_eb.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainCharQuotientLFunctionEntireNeZeroStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_60.hex_18.Thm_GlobalTheory_ChainOnto_QuotL_quotL_entire_ne_zero
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (c : Com D), c.Is → ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ D.R.m → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ (∀ z : ℂ, 1 < z.re → Λ z = GlobalTheory.LFun.eulerProd (GlobalTheory.LFun.above D.host.E (c.S : Set (HeightOneSpectrum (𝓞 D.host.F)))) (fun w => {GlobalTheory.LFun.val (F := D.host.F) (c.μ i * (c.μ j)⁻¹) w}) z) ∧ ∀ n : ℕ, 1 ≤ n → n ≤ D.R.t → Λ n ≠ 0 := by
  first | exact @GlobalTheory.ChainOnto.QuotL.quotL_entire_ne_zero | exact GlobalTheory.ChainOnto.QuotL.quotL_entire_ne_zero | (intros; apply GlobalTheory.ChainOnto.QuotL.quotL_entire_ne_zero <;> assumption)
end _root_.GlobalTheory.T
