-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.pow_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:30:56.457758+00:00
-- url     : https://prove2.me/submissions/efd97618-3945-4248-ad87-0e7ad0ee803c

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_e4.hex_8e.Thm_CrystallineSemistableComparison_Pb_G3_norm_le_one_integer
import Theorems.hex_e2.hex_59.Thm_CrystallineSemistableComparison_Pb_G3_norm_pow_sub_pow_le_bis
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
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
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.G3
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.Pb.G3
theorem _root_.solution (a b : OC l) (c : ℝ) (h : ‖((a - b : OC l) : ℂ_[l])‖ ≤ c) (m : ℕ) :
    ‖((a ^ l ^ m - b ^ l ^ m : OC l) : ℂ_[l])‖ ≤ max ‖(l : ℂ_[l])‖ (c ^ l ^ m) := by
  have hc : 0 ≤ c := (norm_nonneg _).trans h
  have hl0 : 0 ≤ ‖(l : ℂ_[l])‖ := norm_nonneg _
  have hl1 : ‖(l : ℂ_[l])‖ ≤ 1 := by
    have := norm_le_one_integer (l : OC l)
    simpa using this
  have lpos : 1 ≤ l := (Fact.out : l.Prime).one_lt.le
  induction m with
  | zero => simpa using le_max_of_le_right h
  | succ m ih =>
    have e1 : a ^ l ^ (m + 1) = (a ^ l ^ m) ^ l := by rw [pow_succ, pow_mul]
    have e2 : b ^ l ^ (m + 1) = (b ^ l ^ m) ^ l := by rw [pow_succ, pow_mul]
    rw [e1, e2]
    refine (norm_pow_sub_pow_le_bis _ _).trans (max_le ?_ (le_max_left _ _))
    have hd0 : 0 ≤ ‖((a ^ l ^ m - b ^ l ^ m : OC l) : ℂ_[l])‖ := norm_nonneg _
    calc ‖((a ^ l ^ m - b ^ l ^ m : OC l) : ℂ_[l])‖ ^ l ≤ (max ‖(l : ℂ_[l])‖ (c ^ l ^ m)) ^ l := by gcongr
      _ = max (‖(l : ℂ_[l])‖ ^ l) ((c ^ l ^ m) ^ l) := by
          rcases le_total ‖(l : ℂ_[l])‖ (c ^ l ^ m) with hh | hh
          · rw [max_eq_right hh, max_eq_right (pow_le_pow_left₀ hl0 hh l)]
          · rw [max_eq_left hh, max_eq_left (pow_le_pow_left₀ (pow_nonneg hc _) hh l)]
      _ ≤ max ‖(l : ℂ_[l])‖ (c ^ l ^ (m + 1)) := by
          rw [← pow_mul, ← pow_succ]
          exact max_le_max (pow_le_of_le_one hl0 hl1 (by omega)) le_rfl
end CrystallineSemistableComparison.Pb.G3
