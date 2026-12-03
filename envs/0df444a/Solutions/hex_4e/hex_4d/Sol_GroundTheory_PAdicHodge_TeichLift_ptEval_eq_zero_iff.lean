-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.ptEval_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:21.306958+00:00
-- url     : https://prove2.me/submissions/8311aa28-3637-48b5-9a5e-75ca0a560c27

import Mathlib
import Definitions.hex_68.hex_b4.Def_GroundTheory_PAdicHodge_ExtRobbaPointEval
import Definitions.hex_0f.hex_ff.Def_GroundTheory_PAdicHodge_ExtRobbaPointDiv
import Theorems.hex_07.hex_eb.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_teich_mul_int_le
import Theorems.hex_17.hex_d2.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_exists_bddB_eq___mul_add_6d3e9472df63
import Theorems.hex_68.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bdd_approx
import Theorems.hex_7f.hex_d3.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptRad_le_extNorm__Ext_b405096507fd
import Theorems.hex_35.hex_7c.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_6dd0330659de
import Theorems.hex_a1.hex_fb.Thm_GroundTheory_PAdicHodge_TeichLift_coe_teich_mul_mem_Econ
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_0d.hex_d7.Thm_GroundTheory_PAdicHodge_TeichLift_cauchySeq_of_extNorm
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_28.hex_97.Thm_GroundTheory_PAdicHodge_TeichLift_continuous_ptEval
import Theorems.hex_17.hex_ad.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_coe
import Theorems.hex_05.hex_57.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_of_extNorm
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ξ : T.int} (hξ : T.IsPrimOne ξ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
variable (hr : T.ptRad ξ ≤ ρ0)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (x : T.RobbaExt ρ0) :
    T.ptEval hξ hr x = 0 ↔ ∃ y, x = T.ξExt ξ ρ0 * y := by
  constructor
  swap
  · rintro ⟨y, hy⟩
    rw [hy, map_mul, T.ptEval_ξExt hξ hr, zero_mul]
  intro hx0
  have hr0 := T.ptRad_pos' hξ

  have key : ∀ j : ℕ, ∃ (N : ℕ) (U : Γ) (hU : T.IsBddElt U), ∀ ρ : Set.Ioc (0 : ℝ) ρ0,
      ((ρ0 : ℝ) / (j + 1)) ≤ ρ → T.extNorm ρ0 ρ
        (x - ((⟨T.bddB U N, T.bddB_mem_Econ hU N ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0)) < 1 / (j + 1) :=
    fun j => T.exists_bdd_approx x ⟨(ρ0 : ℝ) / (j + 1), by have := ρ0.2.1; positivity,
      div_le_self ρ0.2.1.le (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩ Nat.one_div_pos_of_nat
  choose N U hU hUx using key
  set b : ℕ → T.RobbaExt ρ0 := fun j =>
    ((⟨T.bddB (U j) (N j), T.bddB_mem_Econ (hU j) (N j) ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0) with hbdef
  have hbx : ∀ ρ : Set.Ioc (0 : ℝ) ρ0, Tendsto (fun j => T.extNorm ρ0 ρ (x - b j)) atTop (𝓝 0) := by
    intro ρ
    have hρ0 : 0 < (ρ : ℝ) := ρ.2.1
    obtain ⟨J, hJ⟩ := exists_nat_gt ((ρ0 : ℝ) / ρ)
    refine squeeze_zero' (Eventually.of_forall fun j => T.extNorm_nonneg ρ _) ?_
      tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [eventually_ge_atTop J] with j hj
    refine (hUx j ρ ?_).le
    rw [div_le_iff₀ (by positivity)]
    have : (ρ0 : ℝ) / ρ < j + 1 := hJ.trans_le (by exact_mod_cast Nat.le_succ_of_le hj)
    rw [div_lt_iff₀ hρ0] at this
    linarith
  have hbt : Tendsto b atTop (𝓝 x) := T.tendsto_of_extNorm hbx

  set v : ℕ → T.UntiltField hξ := fun j => T.ptEvalB hξ (T.bddB (U j) (N j)) with hvdef
  have hv : Tendsto v atTop (𝓝 0) := by
    have := ((T.continuous_ptEval hξ hr).tendsto x).comp hbt
    rw [hx0] at this
    refine this.congr fun j => ?_
    simp only [Function.comp, hbdef, ptEval_coe, hvdef]
  have hvn := tendsto_zero_iff_norm_tendsto_zero.1 hv
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 (hvn.eventually (ge_mem_nhds one_pos))

  have loc : ∀ j, ∃ (Y : Γ) (hY : T.IsBddElt Y) (e : T.Econ ρ0), J0 ≤ j →
      b j = T.ξExt ξ ρ0 * ((⟨T.bddB Y (N j), T.bddB_mem_Econ hY (N j) ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0)
        + (e : T.RobbaExt ρ0) ∧ ∀ ρ, T.extNorm ρ0 ρ (e : T.RobbaExt ρ0) ≤ ‖v j‖ := by
    intro j
    by_cases hj : J0 ≤ j
    · obtain ⟨Y, hY, z, hz, V, hV, hUY⟩ := T.exists_bddB_eq_ξ_mul_add hξ (hU j) (N j) (hJ0 j hj)
      have hz1 : ‖z‖ ≤ 1 := hz ▸ hJ0 j hj
      refine ⟨Y, hY, ⟨_, T.coe_teich_mul_mem_Econ hz1 hV⟩, fun _ => ⟨?_, fun ρ => ?_⟩⟩
      · simp only [hbdef, ξExt]
        rw [← Completion.coe_mul, ← Completion.coe_add]
        congr 1
        exact Subtype.ext hUY
      · rw [extNorm_coe]
        show gaussNorm (T.coeffB (algebraMap Γ T.B (T.teich z * V))) ρ ≤ ‖v j‖
        rw [coeffB_algebraMap, ← hz]
        exact T.gaussNorm_teich_mul_int_le hV ρ.2.1 (lt_of_le_of_lt ρ.2.2 ρ0.2.2)
    · exact ⟨0, ⟨1, one_ne_zero, by simp, by simp [T.int.zero_mem]⟩, 0, fun h => absurd h hj⟩
  choose Y hY e he using loc
  set y : ℕ → T.RobbaExt ρ0 := fun j =>
    ((⟨T.bddB (Y j) (N j), T.bddB_mem_Econ (hY j) (N j) ρ0⟩ : T.Econ ρ0) : T.RobbaExt ρ0) with hydef

  have hξy : ∀ ρ : Set.Ioc (0 : ℝ) ρ0,
      Tendsto (fun j => T.extNorm ρ0 ρ (x - T.ξExt ξ ρ0 * y j)) atTop (𝓝 0) := by
    intro ρ
    have hmax : Tendsto (fun j => max (T.extNorm ρ0 ρ (x - b j)) ‖v j‖) atTop (𝓝 0) := by
      simpa using (hbx ρ).max hvn
    refine squeeze_zero' (Eventually.of_forall fun j => T.extNorm_nonneg ρ _) ?_ hmax
    filter_upwards [eventually_ge_atTop J0] with j hj
    obtain ⟨hbj, hej⟩ := he j hj
    have : x - T.ξExt ξ ρ0 * y j = (x - b j) + (e j : T.RobbaExt ρ0) := by
      rw [hbj]; simp only [hydef]; ring
    rw [this]
    exact (T.extNorm_add_le _ _ _).trans (max_le_max le_rfl (hej ρ))

  have hcau : CauchySeq y := by
    refine T.cauchySeq_of_extNorm fun ρ ε hε => ?_
    have hεr : 0 < ε * T.ptRad ξ := mul_pos hε hr0
    obtain ⟨J, hJ⟩ := eventually_atTop.1 ((hξy ρ).eventually (gt_mem_nhds hεr))
    refine ⟨J, fun j hj k hk => ?_⟩
    have hjk : T.extNorm ρ0 ρ (T.ξExt ξ ρ0 * (y j - y k)) < ε * T.ptRad ξ := by
      have e2 : T.ξExt ξ ρ0 * (y j - y k) = -(x - T.ξExt ξ ρ0 * y j) + (x - T.ξExt ξ ρ0 * y k) := by ring
      rw [e2]
      refine (T.extNorm_add_le _ _ _).trans_lt (max_lt ?_ (hJ k hk))
      rw [extNorm_neg]; exact hJ j hj
    rw [extNorm_mul] at hjk
    have hξge := T.ptRad_le_extNorm_ξExt (ξ := ξ) ρ
    by_contra hcon
    push_neg at hcon
    have := mul_le_mul hξge hcon hε.le (T.extNorm_nonneg ρ _)
    linarith
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨y₀, tendsto_nhds_unique (T.tendsto_of_extNorm hξy) (hy₀.const_mul _)⟩
end GroundTheory.PAdicHodge.TeichLift
