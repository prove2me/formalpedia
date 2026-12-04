-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.G3.exists_teichmuller_close
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:53:24.219601+00:00
-- url     : https://prove2.me/submissions/dfff4dc5-8c99-47ca-b77b-adc50c8850c3

import Mathlib
import Definitions.hex_48.hex_e5.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_TeichmullerCongruence
import Definitions.hex_98.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_ResiduePadicIntegersToIntegers
import Theorems.hex_14.hex_64.Thm_CrystallineSemistableComparison_Pb_G3_res_frob
import Theorems.hex_23.hex_b8.Thm_CrystallineSemistableComparison_Pb_G3_disc
import Theorems.hex_92.hex_c1.Thm_CrystallineSemistableComparison_Pb_G3_pow_close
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
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] :
    ∃ c : ℝ, c < 1 ∧ ∀ x : OK l K, ‖((okToOC l K x - PreTilt.untilt (r.s (r.ρ x)) : OC l) : ℂ_[l])‖ ≤ c := by
  obtain ⟨f, hf, hfz⟩ := res_frob r
  obtain ⟨c, hc1, hc⟩ := disc r
  have hl1 : ‖(l : ℂ_[l])‖ < 1 := by
    have : ‖(l : ℂ_[l])‖ = ‖(l : ℚ_[l])‖ := by
      rw [← map_natCast (algebraMap ℚ_[l] ℂ_[l])]; exact norm_algebraMap' ℂ_[l] _
    rw [this]; exact Padic.norm_p_lt_one
  refine ⟨max c ‖(l : ℂ_[l])‖, max_lt hc1 hl1, fun x => ?_⟩
  set t : OC l := PreTilt.untilt (r.s (r.ρ x))
  set u : OC l := okToOC l K x - t
  have ht : t ^ l ^ f = t := by
    simp only [t]; rw [← map_pow, ← map_pow, hfz]
  have hker : r.ρ (x ^ l ^ f - x) = 0 := by rw [map_sub, map_pow, hfz, sub_self]
  have hq := hc _ hker
  by_contra hu
  push Not at hu
  have hu1 : ‖(u : ℂ_[l])‖ < 1 := by
    have := r.hs x
    simp only [u]
    push_cast at this ⊢
    rwa [norm_sub_rev] at this
  have hlu : ‖(l : ℂ_[l])‖ < ‖(u : ℂ_[l])‖ := (le_max_right _ _).trans_lt hu
  have hcu : c < ‖(u : ℂ_[l])‖ := (le_max_left _ _).trans_lt hu
  have hu0 : 0 < ‖(u : ℂ_[l])‖ := (norm_nonneg _).trans_lt hlu
  have hp := pow_close (okToOC l K x) t ‖(u : ℂ_[l])‖ le_rfl f
  rw [ht] at hp
  have hlf : 2 ≤ l ^ f := ((Fact.out : l.Prime).two_le).trans (Nat.le_self_pow hf.ne' l)
  have hpow : ‖(u : ℂ_[l])‖ ^ l ^ f < ‖(u : ℂ_[l])‖ := pow_lt_self_of_lt_one₀ hu0 hu1 (by omega)
  have hlt : ‖((okToOC l K x ^ l ^ f - t : OC l) : ℂ_[l])‖ < ‖(u : ℂ_[l])‖ := hp.trans_lt (max_lt hlu hpow)
  have e : ((okToOC l K (x ^ l ^ f - x) : OC l) : ℂ_[l]) = ((okToOC l K x ^ l ^ f - t : OC l) : ℂ_[l]) - (u : ℂ_[l]) := by
    simp only [u, map_sub, map_pow]; push_cast; ring
  rw [e] at hq
  have h3 := IsUltrametricDist.norm_add_le_max ((okToOC l K x ^ l ^ f - t : OC l) : ℂ_[l])
    (-(((okToOC l K x ^ l ^ f - t : OC l) : ℂ_[l]) - (u : ℂ_[l])))
  rw [← sub_eq_add_neg, sub_sub_cancel, norm_neg] at h3
  exact lt_irrefl _ (h3.trans_lt (max_lt hlt (hq.trans_lt hcu)))
end CrystallineSemistableComparison.Pb.G3
