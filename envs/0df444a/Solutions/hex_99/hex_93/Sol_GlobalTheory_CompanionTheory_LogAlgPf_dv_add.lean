-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogAlgPf.dv_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:35:29.04789+00:00
-- url     : https://prove2.me/submissions/d0fcff56-aa44-40c4-997f-a90bbf482723

import Mathlib
import Definitions.hex_7d.hex_d8.Def_GroundTheory_PAdicHodge_LogMul
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_e6.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NatDegreeLgLe
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_PAdicHodge_IsAdicSum_congr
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
theorem _root_.solution (k : ℕ) (x y : S) :
    dv k (x + y) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, dv p.1 x * dv p.2 y := by
  unfold dv
  rw [(Commute.all x y).add_pow', Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  have hk : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  subst hk
  simp only
  rw [smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have h := Nat.add_choose_mul_factorial_mul_factorial i j
  have h' : (((i + j).choose i : ℕ) : ℚ) * (i.factorial : ℚ) * (j.factorial : ℚ) = ((i + j).factorial : ℚ) := by
    rw [Nat.choose_symm_add]; exact_mod_cast h
  have hi : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have hj : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hij : ((i + j).factorial : ℚ) ≠ 0 := by exact_mod_cast (i + j).factorial_ne_zero
  rw [← h']
  rw [← h'] at hij
  have hc : (((i + j).choose i : ℕ) : ℚ) ≠ 0 := fun h0 => hij (by rw [h0]; ring)
  field_simp
end GlobalTheory.CompanionTheory.LogAlgPf
