-- Prove2me | solution 1 for GlobalTheory.CokerL.aeval_mem_of_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:19:47.361021+00:00
-- url     : https://prove2.me/submissions/d2841c0c-9308-4c87-b8d1-9f26bc40d0ba

import Mathlib
import Definitions.hex_cd.hex_4a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImageStableDegreeBounds
import Definitions.hex_8c.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationBounds
import Definitions.hex_f2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiagScaleApply
import Definitions.hex_aa.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VPowLatticeLeImageAddLPowOfFiniteCokernelStatement
import Definitions.hex_12.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyReductionModuloHighDegreeStatement
import Definitions.hex_ca.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicMonodromyPolynomialsRaiseDegreeStatement
import Definitions.hex_1e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LagrangePrimePowMemIsotypicDegreePolySpanStatement
import Definitions.hex_1e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxFrobeniusOrbitLengthDiffBoundsZmodStatement
import Definitions.hex_0a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumericalConditionsTheoremTLargePrimeStatement
import Definitions.hex_e1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimePowKillsFiniteLengthIntegralPowerSeriStatement
import Definitions.hex_7f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemIsotypicPartExplicitStatement
import Definitions.hex_24.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumIsotypicProjectorsEqIdStatement
import Definitions.hex_65.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotypicProjectorMemBreuilKisinLatticeStatement
import Definitions.hex_06.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemPrimePowLatticeOfXPowSmulMemStatement
import Definitions.hex_9c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EulerDerivationPreservesBreuilKisinSumSubmoduleStatement
import Definitions.hex_56.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPowKillsLatticeCokernel
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_67.hex_0e.Thm_GlobalTheory_CokerL_diagScale_apply
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.CokerL.diagScale_apply
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CokerL
open PowerSeries GlobalTheory.BK
namespace GlobalTheory.CokerL
theorem _root_.solution {O K V : Type} [CommRing O] [NormedField K] [Algebra O K] [IsUnitBall O K]
    [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V] (W : Submodule O V)
    (T : Module.End K V) (hT : ∀ x ∈ W, T x ∈ W) (p : Polynomial K) (hp : ∀ n, ‖p.coeff n‖ ≤ 1) :
    ∀ x ∈ W, Polynomial.aeval T p x ∈ W := by
  intro x hx
  have hpow : ∀ n : ℕ, (T ^ n) x ∈ W := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hT _ ih
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨c, hc⟩ := (IsUnitBall.mem_range_iff (O := O) (p.coeff i)).2 (hp i)
  rw [LinearMap.smul_apply, ← hc, algebraMap_smul]
  exact W.smul_mem c (hpow i)
end GlobalTheory.CokerL
