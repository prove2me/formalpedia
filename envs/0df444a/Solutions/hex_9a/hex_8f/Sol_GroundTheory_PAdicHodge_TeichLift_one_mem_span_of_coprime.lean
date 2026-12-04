-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.one_mem_span_of_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:31.64044+00:00
-- url     : https://prove2.me/submissions/31e642d3-aa28-4c1e-b32f-f14361813f79

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone
import Theorems.hex_07.hex_e1.Thm_GroundTheory_PAdicHodge_TeichLift_exists_adjusted
import Theorems.hex_c6.hex_50.Thm_GroundTheory_PAdicHodge_TeichLift_exists_full_factor
import Theorems.hex_cd.hex_11.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_le_half
import Theorems.hex_f9.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_isUnit_ofRad_of_no_point
import Theorems.hex_25.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_bound_of_eventually_antitone
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_ec.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_part_zero
import Theorems.hex_4c.hex_a6.Thm_GroundTheory_PAdicHodge_TeichLift_InfProd_tendsto_part
import Theorems.hex_d5.hex_40.Thm_GroundTheory_PAdicHodge_TeichLift_annHi_nonneg
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_64.hex_0f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_bezout_list
import Theorems.hex_44.hex_a3.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_annHi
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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {x y : T.RobbaExt ρ0} (hx : x ≠ 0)
    (hcop : ∀ Q : T.Pt, ∀ hQ : T.ptRad Q.1 ≤ (ρ0 : ℝ) / 2,
      ¬ (T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) x = 0 ∧
        T.ptEval Q.2 (hQ.trans (half_le_self ρ0.2.1.le)) y = 0)) :
    (1 : T.RobbaTilde) ∈ Ideal.span {T.ofRad ρ0 x, T.ofRad ρ0 y} := by
  obtain ⟨ls, hl, w, hxw, hw0, hlx, hwnz⟩ := T.exists_full_factor hRE hx
  set D := InfProd.ofLists T ρ0 ls (annHi ρ0) annHi_nonneg tendsto_annHi hl
  have hDg : ∀ k, D.g k = T.normProd ρ0 (ls k) := fun k => rfl

  have hAB : ∀ k, ∃ a b : T.RobbaExt ρ0, a * D.g k + b * y = 1 := by
    intro k
    rw [hDg]
    refine T.exists_bezout_list y (ls k) fun P hP => ⟨(hl k P hP).trans
      ((annHi_le_half k).trans (half_le_self ρ0.2.1.le)), fun h0 => ?_⟩
    have hQ : T.ptRad P.1 ≤ (ρ0 : ℝ) / 2 := (hl k P hP).trans (annHi_le_half k)
    exact hcop P hQ ⟨hlx k P hP _, h0⟩
  have hσ : ∀ k : ℕ, 0 < 2 * annHi ρ0 k ∧ 2 * annHi ρ0 k ≤ ρ0 := fun k => by
    refine ⟨by have := annLo_pos (ρ0 := ρ0) k; have := annLo_le (ρ0 := ρ0) k; linarith, ?_⟩
    have := annHi_le_half (ρ0 := ρ0) k; linarith
  have hAdj : ∀ k, ∃ a' b' : T.RobbaExt ρ0, a' * D.g k + b' * y = 1 ∧
      ∀ ρ : Set.Ioc (0 : ℝ) ρ0, 2 * annHi ρ0 k ≤ ρ →
        T.extNorm ρ0 ρ b' ≤ (1 / 2) ^ k ∧ T.extNorm ρ0 ρ (b' * y) ≤ (1 / 2) ^ k ∧
          T.extNorm ρ0 ρ (a' - 1) ≤ max ((1 / 2) ^ k) (annHi ρ0 k / ρ) := by
    intro k
    obtain ⟨a, b, hab⟩ := hAB k
    rw [hDg] at hab ⊢
    exact T.exists_adjusted hab (annHi_nonneg k)
      (fun ρ hρ => (T.norm_normProd_of_le (annHi_nonneg k) (hl k) ρ hρ).1)
      (fun ρ hρ => (T.norm_normProd_of_le (annHi_nonneg k) (hl k) ρ hρ).2)
      ⟨2 * annHi ρ0 k, (hσ k).1, (hσ k).2⟩ le_rfl (by positivity)
  choose a' b' hab' hbnd using hAdj
  set A : ℕ → T.RobbaExt ρ0 := fun k => ∏ j ∈ Finset.range k, a' j
  set B : ℕ → T.RobbaExt ρ0 := fun k => ∑ j ∈ Finset.range k, A j * D.part j * b' j
  have hA : ∀ k, A (k + 1) = A k * a' k := fun k => Finset.prod_range_succ _ _
  have hB : ∀ k, B (k + 1) = B k + A k * D.part k * b' k := fun k => Finset.sum_range_succ _ _
  have hinv : ∀ k, A k * D.part k + B k * y = 1 := by
    intro k
    induction k with
    | zero => simp [A, B, InfProd.part_zero]
    | succ k ih =>
      rw [hA, hB, InfProd.part_succ]
      linear_combination ih + A k * D.part k * hab' k

  have hconv : ∀ ρ : Set.Ioc (0 : ℝ) ρ0,
      Tendsto (fun k => T.extNorm ρ0 ρ (A (k + 1) - A k)) atTop (𝓝 0) ∧
        Tendsto (fun k => T.extNorm ρ0 ρ (B (k + 1) - B k)) atTop (𝓝 0) := by
    intro ρ
    have hρ := rad_pos ρ0 ρ
    have hs : Tendsto (fun k => 2 * annHi ρ0 k) atTop (𝓝 0) := by
      simpa using (tendsto_annHi (ρ0 := ρ0)).const_mul 2
    have he : Tendsto (fun k : ℕ => ((1 : ℝ) / 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hsr : Tendsto (fun k => annHi ρ0 k / ρ) atTop (𝓝 0) := by
      simpa using (tendsto_annHi (ρ0 := ρ0)).div_const (ρ : ℝ)
    have hm : Tendsto (fun k => max ((1 / 2 : ℝ) ^ k) (annHi ρ0 k / ρ)) atTop (𝓝 0) := by
      simpa using he.max hsr
    obtain ⟨k0, hk0⟩ := eventually_atTop.1 (hs.eventually (ge_mem_nhds hρ))
    obtain ⟨k1, hk1⟩ := eventually_atTop.1 (hm.eventually (gt_mem_nhds one_pos))
    have ha1 : ∀ k ≥ max k0 k1, T.extNorm ρ0 ρ (a' k) ≤ 1 := by
      intro k hk
      have h1 := (hbnd k ρ (hk0 k (le_of_max_le_left hk))).2.2
      have h2 := hk1 k (le_of_max_le_right hk)
      have := T.extNorm_add_le ρ (a' k - 1) 1
      rw [sub_add_cancel, extNorm_one] at this
      exact this.trans (max_le (h1.trans h2.le) le_rfl)
    obtain ⟨M, hM⟩ := bound_of_eventually_antitone (c := fun k => T.extNorm ρ0 ρ (A k))
      (fun k => T.extNorm_nonneg _ _) (k1 := max k0 k1) fun k hk => by
        rw [hA, extNorm_mul]
        exact mul_le_of_le_one_right (T.extNorm_nonneg _ _) (ha1 k hk)
    obtain ⟨CP, hCP⟩ := D.exists_bound ρ
    have hM0 : 0 ≤ M := (T.extNorm_nonneg _ _).trans (hM 0)
    have hCP0 : 0 ≤ CP := (T.extNorm_nonneg _ _).trans (hCP 0)
    refine ⟨?_, ?_⟩
    · have hlim := hm.const_mul M
      rw [mul_zero] at hlim
      refine squeeze_zero' (Eventually.of_forall fun k => T.extNorm_nonneg _ _) ?_ hlim
      filter_upwards [eventually_ge_atTop k0] with k hk
      rw [hA, show A k * a' k - A k = A k * (a' k - 1) by ring, extNorm_mul]
      exact mul_le_mul (hM k) (hbnd k ρ (hk0 k hk)).2.2 (T.extNorm_nonneg _ _) hM0
    · have hlim := he.const_mul (M * CP)
      rw [mul_zero] at hlim
      refine squeeze_zero' (Eventually.of_forall fun k => T.extNorm_nonneg _ _) ?_ hlim
      filter_upwards [eventually_ge_atTop k0] with k hk
      rw [hB, add_sub_cancel_left, extNorm_mul, extNorm_mul]
      exact mul_le_mul (mul_le_mul (hM k) (hCP k) (T.extNorm_nonneg _ _) hM0)
        (hbnd k ρ (hk0 k hk)).1 (T.extNorm_nonneg _ _) (mul_nonneg hM0 hCP0)
  obtain ⟨Al, hAl⟩ := cauchySeq_tendsto_of_complete (T.cauchySeq_of_increments fun ρ => (hconv ρ).1)
  obtain ⟨Bl, hBl⟩ := cauchySeq_tendsto_of_complete (T.cauchySeq_of_increments fun ρ => (hconv ρ).2)
  have hlim : Tendsto (fun k => A k * D.part k + B k * y) atTop (𝓝 (Al * D.prod + Bl * y)) :=
    (hAl.mul D.tendsto_part).add (hBl.mul tendsto_const_nhds)
  have hconst : (fun k => A k * D.part k + B k * y) = fun _ => (1 : T.RobbaExt ρ0) := funext hinv
  rw [hconst] at hlim
  have hrel : Al * D.prod + Bl * y = 1 := (tendsto_nhds_unique tendsto_const_nhds hlim).symm

  obtain ⟨u, hu⟩ := (T.isUnit_ofRad_of_no_point hRE hw0 hwnz).exists_right_inv
  rw [Ideal.mem_span_pair]
  refine ⟨T.ofRad ρ0 Al * u, T.ofRad ρ0 Bl, ?_⟩
  have e := congrArg (T.ofRad ρ0) hrel
  rw [map_add, map_mul, map_mul, map_one] at e
  rw [hxw, map_mul, ← e]
  linear_combination T.ofRad ρ0 Al * T.ofRad ρ0 D.prod * hu
end GroundTheory.PAdicHodge.TeichLift
