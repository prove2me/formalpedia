-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.FF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T16:57:24.491692+00:00
-- url     : https://prove2.me/submissions/9f247303-3d91-478e-8095-63bcedbcf717

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_ca.hex_6c.Thm_GlobalTheory_CompanionTheory_LogAlgPf_map_FF
import Theorems.hex_cc.hex_89.Thm_GlobalTheory_CompanionTheory_LogAlgPf_FF_sub
import Theorems.hex_68.hex_69.Thm_GlobalTheory_CompanionTheory_LogAlgPf_pow_dvd_FF
import Theorems.hex_d8.hex_3f.Thm_GlobalTheory_CompanionTheory_LogAlgPf_DP_CX
import Theorems.hex_03.hex_2f.Thm_GlobalTheory_CompanionTheory_LogAlgPf_natDegree_FF_le
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LogAlgPf
open Polynomial
variable {S : Type*} [CommRing S] [Algebra ℚ S]
namespace GlobalTheory.CompanionTheory.LogAlgPf
theorem _root_.solution {T : Subring S} {x y : S} (hx : DP T x) (hy : DP T y) (N : ℕ) :
    ∃ c ∈ T, FF N x y = (N.factorial : S) * c := by
  obtain ⟨c, hc, e⟩ := FF_sub (DP_CX hx) (DP_CX hy) (show N ≤ 2 * N by omega)
  have hd : (X : S[X]) ^ (2 * N + 1) ∣ FF (2 * N) (C x * X) (C y * X) :=
    pow_dvd_FF (dvd_mul_left _ _) (dvd_mul_left _ _) _
  have hdeg : (FF N (C x * X : S[X]) (C y * X)).natDegree < 2 * N + 1 :=
    Nat.lt_succ_of_le (natDegree_FF_le x y N)
  have hcoef : ∀ i ∈ Finset.range (2 * N + 1),
      (FF N (C x * X : S[X]) (C y * X)).coeff i * 1 ^ i = (N.factorial : S) * (-(c.coeff i)) := by
    intro i hi
    have h0 := X_pow_dvd_iff.1 hd i (Finset.mem_range.1 hi)
    have h1 := congrArg (fun p : S[X] => p.coeff i) e
    simp only [coeff_sub, coeff_natCast_mul, h0] at h1
    rw [one_pow, mul_one]
    linear_combination -h1
  refine ⟨∑ i ∈ Finset.range (2 * N + 1), -(c.coeff i),
    T.sum_mem fun i _ => T.neg_mem (hc i), ?_⟩
  have hev : FF N x y = eval 1 (FF N (C x * X : S[X]) (C y * X)) := by
    have := map_FF (evalRingHom (1 : S)) N (C x * X : S[X]) (C y * X)
    simpa using this.symm
  rw [hev, eval_eq_sum_range' hdeg, Finset.sum_congr rfl hcoef, Finset.mul_sum]
end GlobalTheory.CompanionTheory.LogAlgPf
