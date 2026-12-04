-- Prove2me | solution 1 for GlobalTheory.GJReg.differentiable_chiS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:22:30.948875+00:00
-- url     : https://prove2.me/submissions/768beb25-0e9d-4887-bc1a-2586a633a54e

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_a5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIdentityAnalyticContinuation
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
noncomputable section
open GlobalTheory GlobalTheory.GJReg
namespace GlobalTheory.GJReg
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} (ν : kˣ →* ℂˣ) (g : GL (Fin n) k) :
    Differentiable ℂ fun s : ℂ => chiS ν s g := by
  intro s
  unfold chiS apow
  have h0 : (((nabs k (gdet g) : ℝ)) : ℂ) ≠ 0 := by
    have : 0 < nabs k (gdet g) := NNReal.coe_pos.mpr distribHaarChar_pos
    exact_mod_cast this.ne'
  exact (differentiableAt_id.const_cpow (Or.inl h0)).const_mul _
end GlobalTheory.GJReg
