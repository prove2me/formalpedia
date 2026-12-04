-- Prove2me | solution 1 for Formalism.L2.DIV.rowXE_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:53:51.75207+00:00
-- url     : https://prove2.me/submissions/fd936025-8a2a-4af7-ae76-d2066761ba3f

import Mathlib
import Definitions.hex_ee.hex_78.Def_Formalism_LocalToGlobal_Divisibility_RowLat
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_14.hex_05.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondStepGluing
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_47.hex_f2.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_LocBasis
import Definitions.hex_c0.hex_97.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjTransposeEqOfPosDef
import Definitions.hex_8c.hex_29.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ReductionLemmaFirst
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Theorems.hex_74.hex_0b.Thm_Formalism_L2_DIV_BlockDat_XQ_quot
import Theorems.hex_ae.hex_3a.Thm_Formalism_L2_DIV_sum_partPr
import Theorems.hex_82.hex_e4.Thm_Formalism_L2_DIV_majAt_congr_frame
import Theorems.hex_be.hex_82.Thm_Formalism_L2_DIV_spliceFrameSpec
import Theorems.hex_f4.hex_7c.Thm_Formalism_L2_DIV_weightFrameSpec
import Theorems.hex_1f.hex_89.Thm_P2M_Formalism_L2_DIV_map_one__d0eedca16a10


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.DIV
theorem _root_.solution (hW : Df.WF) (Y : Matrix (Fin (Df.dQ Bs.μ0)) (Fin (Df.dQ Bs.μ0)) ℂ) (hY : IsUnit Y.det)
    (κ : InfinitePlace K → ℝ) (hκ : ∀ v, 0 < κ v) (lam : Bs.J → Bs.Ix → InfinitePlace K → ℝ)
    (hlam : ∀ j p v, 0 < lam j p v) :
    (∀ v, IsUnit (rowXE Df Y κ lam v).det) ∧ rowXE Df Y κ lam Bs.v0 = Y ∧
    ∀ v, v ≠ Bs.v0 → ∀ x y : Fin (Df.dQ Bs.μ0) → K,
      Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin (Df.dQ Bs.μ0))) (rowXE Df Y κ lam) v x y =
        ∑ p, ((κ v * ∏ j, lam j p v : ℝ) : ℂ) *
          Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin (Df.dQ Bs.μ0))) (Df.XQ Bs.μ0) v
            ((partPr Df Bs.μ0 p).mulVec x) ((partPr Df Bs.μ0 p).mulVec y) := by
  have hsum : ∑ p, partPr Df Bs.μ0 p = 1 := sum_partPr Bs.μ0 hW.Qp_indep hW.Qp_top
  have hX : ∀ v, IsUnit (Df.XQ Bs.μ0 v).det := fun v => (hW.XQ_quot Bs.μ0 v).1
  have ht : ∀ (p : Bs.Ix) (v : InfinitePlace K), 0 < κ v * ∏ j, lam j p v :=
    fun p v => mul_pos (hκ v) (Finset.prod_pos fun j _ => hlam j p v)
  have hwf := weightFrameSpec K _ Bs.Ix (partPr Df Bs.μ0) (fun p v => κ v * ∏ j, lam j p v)
    (Df.XQ Bs.μ0) hX ht hsum
  have hS := spliceFrameSpec K _ Bs.v0 Y
    (pushFrame 1 (weightFrame (partPr Df Bs.μ0) (fun p v => κ v * ∏ j, lam j p v) (Df.XQ Bs.μ0)))
  have hpush : ∀ v, pushFrame (1 : Matrix (Fin (Df.dQ Bs.μ0)) (Fin (Df.dQ Bs.μ0)) K)
      (weightFrame (partPr Df Bs.μ0) (fun p v => κ v * ∏ j, lam j p v) (Df.XQ Bs.μ0)) v =
      weightFrame (partPr Df Bs.μ0) (fun p v => κ v * ∏ j, lam j p v) (Df.XQ Bs.μ0) v := by
    intro v
    rw [pushFrame, map_one', Matrix.one_mul]
  refine ⟨fun v => ?_, hS.1, fun v hv x y => ?_⟩
  · by_cases hv : v = Bs.v0
    · subst hv
      rw [rowXE, rowFrame, hS.1]; exact hY
    · rw [rowXE, rowFrame, hS.2 v hv, hpush]
      exact (hwf v).1
  · rw [majAt_congr_frame (rowXE Df Y κ lam) _ v ((hS.2 v hv).trans (hpush v))]
    exact (hwf v).2.2 x y
end Formalism.L2.DIV
