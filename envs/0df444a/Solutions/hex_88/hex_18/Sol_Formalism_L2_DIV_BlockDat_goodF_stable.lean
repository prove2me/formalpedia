-- Prove2me | solution 1 for Formalism.L2.DIV.BlockDat.goodF_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:07:27.779304+00:00
-- url     : https://prove2.me/submissions/d8222955-eddf-455b-821a-65d12998c718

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
import Theorems.hex_e2.hex_81.Thm_Formalism_L2_DIV_CSD_gaMat_mulVec_equivFun
import Theorems.hex_4d.hex_83.Thm_Formalism_L2_DIV_BlockDat_equivFun_act
import Theorems.hex_56.hex_82.Thm_Formalism_L2_DIV_BlockDat_gaMat_single
import Theorems.hex_1f.hex_f2.Thm_Formalism_L2_DIV_BlockDat_mem_goodF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_d2.hex_b9.Thm_Formalism_L2_DIV_group_action_matrix_hom
import Theorems.hex_45.hex_3c.Thm_Formalism_L2_DIV_idemOf_central
import Theorems.hex_d0.hex_ec.Thm_Formalism_L2_DIV_level_idempotent_bot
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.BlockDat
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
namespace Formalism.L2.DIV.BlockDat
theorem _root_.solution {v0 : InfinitePlace K} (hv0 : IsConjAt v0) {s : ℕ} (h : B.Ok s) {X : Finset (G → K)}
    (hX : ∀ χ ∈ X, IsAbsIrrChar χ) : B.ZStable (B.goodF X) := by
  set a := goodAt X (⊥ : Subgroup G) 1 with ha
  have hcomm : ∀ k, Commute (B.op k) (B.S.gaOp B.r a) := by
    intro k
    unfold CSD.gaOp
    exact Commute.sum_right _ _ _ fun t _ => (h.opG k t).smul_right _
  refine ⟨fun i φ hφ => ?_, fun g φ hφ => ?_⟩
  · rw [Submodule.mem_comap, B.mem_goodF hv0 hX] at *
    have := congrArg (fun f : Module.End K B.S.Forms => f φ) (hcomm i).eq
    simp only [Module.End.mul_apply] at this
    rw [← this, hφ]
  · rw [Submodule.mem_comap, B.mem_goodF hv0 hX] at *
    have hc : MonoidAlgebra.single g (1 : K) * a = a * MonoidAlgebra.single g 1 := by
      rw [ha, goodAt, level_idempotent_bot K G 1]
      simp only [mul_one]
      exact idemOf_central X hX _
    apply B.S.basis.equivFun.injective
    rw [← CSD.gaMat_mulVec_equivFun, equivFun_act, Matrix.mulVec_mulVec, ← gaMat_single,
      ← (group_action_matrix_hom K B.S G B.r).2, ← hc, (group_action_matrix_hom K B.S G B.r).2, gaMat_single,
      ← Matrix.mulVec_mulVec, CSD.gaMat_mulVec_equivFun, hφ]
end Formalism.L2.DIV.BlockDat
