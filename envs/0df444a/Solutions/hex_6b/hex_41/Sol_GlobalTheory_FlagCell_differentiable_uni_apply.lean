-- Prove2me | solution 1 for GlobalTheory.FlagCell.differentiable_uni_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:43:32.696508+00:00
-- url     : https://prove2.me/submissions/029e9d95-9db7-4c3a-8f26-fc80a9a72b04

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobianDensityHermitianMetrics
import Definitions.hex_3c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacobiDensityWeightedThetaIntegralZero
import Definitions.hex_ee.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeEqFormDegree
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeWeightedRootProductSum
import Definitions.hex_e5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentTriangularFactor
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_ab.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompositionDifferentiable
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e9.hex_f2.Thm_GlobalTheory_FlagCell_uniR_apply
import Theorems.hex_58.hex_2d.Thm_GlobalTheory_FlagCell_uniR_eq_uni


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory Matrix
open GlobalTheory GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (emb jacDens)
open GlobalTheory.FlagFibre (Low uni)
open GlobalTheory.FlagFormDeg (apolar)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open scoped ContDiff ComplexOrder Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCell
namespace GlobalTheory.FlagCell
theorem _root_.solution {m : ℕ} (k c : Fin m) :
    Differentiable ℂ fun x : Low m → ℂ => uni x k c := by
  by_cases h : c < k
  · have : (fun y : Low m → ℂ => uni y k c) = fun y => y ⟨(k, c), h⟩ := by
      funext y; rw [← uniR_eq_uni, uniR_apply, dif_pos h]
    rw [this]; fun_prop
  · have : (fun y : Low m → ℂ => uni y k c) = fun _ => if k = c then (1 : ℂ) else 0 := by
      funext y; rw [← uniR_eq_uni, uniR_apply, dif_neg h]
    rw [this]; exact differentiable_const _
end GlobalTheory.FlagCell
