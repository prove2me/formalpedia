-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CrisLog.dpw_idem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T12:05:27.54215+00:00
-- url     : https://prove2.me/submissions/036ff1ea-a1e0-4679-9389-a9965f02f45b

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_14.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsLogUnique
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
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CrisLog
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.CrisLog
theorem _root_.solution {R : Type} [CommRing R] (k : ℕ) {e x x' : WittVector l R} (he : IsIdempotentElem e)
    (h : e * x = e * x') :
    algebraMap _ (WL l R) e * dpw (k + 1) x = algebraMap _ (WL l R) e * dpw (k + 1) x' := by
  have key : e * x ^ (k + 1) = e * x' ^ (k + 1) := by
    have hp : e ^ (k + 1) = e := he.pow_succ_eq k
    calc e * x ^ (k + 1) = (e * x) ^ (k + 1) := by rw [mul_pow, hp]
      _ = (e * x') ^ (k + 1) := by rw [h]
      _ = e * x' ^ (k + 1) := by rw [mul_pow, hp]
  have key' := congrArg (algebraMap _ (WL l R)) key
  rw [map_mul, map_mul, map_pow, map_pow] at key'
  simp only [dpw]
  rw [mul_left_comm, key', mul_left_comm]
end GlobalTheory.CompanionTheory.CrisLog
