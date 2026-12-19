-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_limit_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:11:42.011476+00:00
-- url     : https://prove2.me/submissions/77081e50-96e8-43b6-a6ee-e72caef79b06

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Theorems.hex_2b.hex_7e.Thm_GroundTheory_PAdicHodge_TeichLift_intEval_apply
import Theorems.hex_7a.hex_0b.Thm_GroundTheory_PAdicHodge_TeichLift_norm_intEval_le_one
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_40.hex_2f.Thm_GroundTheory_PAdicHodge_Laurent_UCauchy_tendsto
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_5c.hex_b5.Thm_GroundTheory_PAdicHodge_TeichLift_exists_limit_gaussNorm
import Theorems.hex_07.hex_eb.Thm_GroundTheory_PAdicHodge_TeichLift_gaussNorm_teich_mul_int_le
import Theorems.hex_d3.hex_da.Thm_GroundTheory_PAdicHodge_TeichLift_isPrimOne_sub_of_prefix
import Theorems.hex_40.hex_04.Thm_GroundTheory_PAdicHodge_TeichLift_mem_int_iff
import Theorems.hex_c7.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_of_weight
import Theorems.hex_13.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_tendsto_coeff_coeffLim
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_ae.hex_1d.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptE___c7280f445e1e
import Theorems.hex_b4.hex_89.Thm_P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.ExtRobba.gammaTeichFrob_a
attribute [local simp] GroundTheory.PAdicHodge.FrobeniusLift.coe_phiBounded
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_apply
attribute [local simp] GroundTheory.PAdicHodge.Laurent.rev_rev
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.coe_restrict_apply
attribute [local simp] GroundTheory.PAdicHodge.PhiModule.quot_mk
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRad
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.TeichFrob.coe_powRadRoot
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annIoc
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_annRadOf
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coreVal_coreOf
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
attribute [local simp] P2M_GroundTheory_PAdicHodge_WittTilt_teichLift___5f5b1ec71a65
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} {σ0 : Set.Ioc (0 : ℝ) ρ0} [CompleteSpace L] [IsAlgClosed L]
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {r : ℝ} (ξ : ℕ → T.int) (hξ : ∀ J, T.IsPrimOne (ξ J)) (hr : ∀ J, T.ptRad (ξ J) = r)
    (q : ℕ → T.int) (hq : ∀ J, IsUnit (q J)) (z : ℕ → L) (V : ℕ → Γ) (hV : ∀ J, V J ∈ T.int)
    (hstep : ∀ J, ((ξ (J + 1) : T.int) : Γ) = ξ J * q J + T.teich (z J) * V J)
    (B : ℕ → ℝ) (hBanti : Antitone B) (hBlim : Tendsto B atTop (𝓝 0)) (hzB : ∀ J, ‖z J‖ ≤ B J)
    (hBr : B 0 < r ^ 2) :
    ∃ (η : T.int) (hη : T.IsPrimOne η), T.ptRad η = r ∧
      Tendsto (fun J => ‖T.ptE hη ((ξ J : T.int) : Γ)‖) atTop (𝓝 0) := by
  have hr0 : 0 < r := hr 0 ▸ T.ptRad_pos' (hξ 0)
  have hr1 : r < 1 := hr 0 ▸ T.ptRad_lt_one' (hξ 0)
  have hB0 : ∀ J, 0 ≤ B J := fun J => (norm_nonneg _).trans (hzB J)

  set u : ℕ → (T.int)ˣ := fun J => ∏ i ∈ Finset.range J, (hq i).unit with hudef
  have hu0 : u 0 = 1 := by simp [hudef]
  have husucc : ∀ J, u (J + 1) = u J * (hq J).unit := fun J => by simp [hudef, Finset.prod_range_succ]
  set η : ℕ → Γ := fun J => (ξ J : Γ) * ((((u J)⁻¹ : (T.int)ˣ) : T.int) : Γ) with hηdef
  have hηint : ∀ J, η J ∈ T.int := fun J => T.int.mul_mem (ξ J).2 (((u J)⁻¹ : (T.int)ˣ) : T.int).2
  set W : ℕ → Γ := fun J => V J * ((((u (J + 1))⁻¹ : (T.int)ˣ) : T.int) : Γ) with hWdef
  have hWint : ∀ J, W J ∈ T.int := fun J => T.int.mul_mem (hV J) (((u (J + 1))⁻¹ : (T.int)ˣ) : T.int).2
  have hdiff : ∀ J, η (J + 1) - η J = T.teich (z J) * W J := by
    intro J
    have h1 : ((((u (J + 1))⁻¹ : (T.int)ˣ) : T.int) : Γ) =
        ((((u J)⁻¹ : (T.int)ˣ) : T.int) : Γ) * (((((hq J).unit)⁻¹ : (T.int)ˣ) : T.int) : Γ) := by
      rw [husucc, mul_inv_rev, Units.val_mul, Subring.coe_mul, mul_comm]
    have h2 : ((q J : T.int) : Γ) * (((((hq J).unit)⁻¹ : (T.int)ˣ) : T.int) : Γ) = 1 := by
      rw [← Subring.coe_mul]
      have : (q J : T.int) * ((((hq J).unit)⁻¹ : (T.int)ˣ) : T.int) = 1 := (hq J).mul_val_inv
      rw [this]; rfl
    simp only [hηdef, hWdef, hstep J, h1]
    linear_combination ((ξ J : Γ) * ((((u J)⁻¹ : (T.int)ˣ) : T.int) : Γ)) * h2
  have hconv : ∀ X : Γ, X ∈ T.int → ConvergesAt (T.zcoeff X) r := fun X hX =>
    T.convergesAt_of_mem_int hX hr0 hr1
  have hinc : ∀ J, gaussNorm (T.zcoeff (η (J + 1) - η J)) r ≤ B J := by
    intro J
    rw [hdiff J]
    exact (T.gaussNorm_teich_mul_int_le (hWint J) hr0 hr1).trans (hzB J)
  have hbound : ∀ J K, J ≤ K → gaussNorm (T.zcoeff (η K - η J)) r ≤ B J := by
    intro J K hJK
    induction K, hJK using Nat.le_induction with
    | base => rw [sub_self, (T.zcoeff_eq_zero_iff 0).2 rfl]; simpa [gaussNorm] using hB0 J
    | succ K hK ih =>
      have e : η (K + 1) - η J = (η (K + 1) - η K) + (η K - η J) := by ring
      rw [e]
      refine (T.gaussNorm_zcoeff_add_le hr0 hr1.le (hconv _ (sub_mem (hηint _) (hηint _)))
        (hconv _ (sub_mem (hηint _) (hηint _)))).trans (max_le ((hinc K).trans (hBanti hK)) ih)
  have hsymm : ∀ J K, gaussNorm (T.zcoeff (η K - η J)) r ≤ B (min J K) := by
    intro J K
    rcases le_total J K with h | h
    · rw [min_eq_left h]; exact hbound J K h
    · rw [min_eq_right h, ← neg_sub, T.gaussNorm_zcoeff_neg hr0 hr1 (hconv _ (sub_mem (hηint _) (hηint _)))]
      exact hbound K J h
  obtain ⟨hcoef, hLconv, hlim⟩ := T.exists_limit_gaussNorm hr0 hr1 (x := η) (fun k => hconv _ (hηint k))
    (fun ε hε => by
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hBlim.eventually (ge_mem_nhds hε))
      exact ⟨N, fun k hk l hl => by
        rw [← neg_sub, T.gaussNorm_zcoeff_neg hr0 hr1 (hconv _ (sub_mem (hηint _) (hηint _)))]
        exact (hsymm k l).trans (hN _ (le_min hk hl))⟩)
  set ηL := T.coeffLim η
  have hLint : ηL ∈ T.int := T.mem_int_iff.2 fun n =>
    le_of_tendsto ((continuous_norm.tendsto _).comp (T.tendsto_coeff_coeffLim hcoef n))
      (Eventually.of_forall fun k => T.mem_int_iff.1 (hηint k) n)
  set Y : Γ := η 0 - ηL
  have hYint : Y ∈ T.int := sub_mem (hηint 0) hLint
  have hYg : gaussNorm (T.zcoeff Y) r ≤ B 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := hlim ε hε
    have e : Y = (η 0 - η N) + (η N - ηL) := by simp only [Y]; ring
    rw [e]
    refine (T.gaussNorm_zcoeff_add_le hr0 hr1.le (hconv _ (sub_mem (hηint _) (hηint _)))
      (hconv _ (sub_mem (hηint _) hLint))).trans (max_le ?_ ?_)
    · rw [← neg_sub, T.gaussNorm_zcoeff_neg hr0 hr1 (hconv _ (sub_mem (hηint _) (hηint _)))]
      exact (hbound 0 N (Nat.zero_le _)).trans (le_add_of_nonneg_right hε.le)
    · exact (hN N le_rfl).trans (le_add_of_nonneg_left (hB0 0))
  have hweight : ∀ m : ℕ, ‖T.coeff Y m‖ * r ^ m ≤ B 0 := fun m => by
    have := (hconv Y hYint).le_gaussNorm m
    rw [zcoeff_natCast, zpow_natCast] at this
    exact this.trans hYg
  have hpre := T.prefixLe_of_weight hr0 hr1.le hweight 1
  rw [pow_one] at hpre
  have hδ0 : 0 ≤ B 0 / r := div_nonneg (hB0 0) hr0.le
  have hδ : B 0 / r < T.ptRad (ξ 0) := by
    rw [hr 0, div_lt_iff₀ hr0]; nlinarith
  have hη0 : η 0 = (ξ 0 : Γ) := by simp [hηdef, hu0]
  obtain ⟨hηL, hradL⟩ := T.isPrimOne_sub_of_prefix (hξ 0) (Y := ⟨Y, hYint⟩) hδ0 hδ hpre
  set ηp : T.int := ξ 0 - ⟨Y, hYint⟩
  have hηp : (ηp : Γ) = ηL := by
    show (ξ 0 : Γ) - Y = ηL
    simp only [Y, hη0]; ring
  refine ⟨ηp, hηL, hradL.trans (hr 0), ?_⟩

  have hval : ∀ J, ‖T.ptE hηL ((ξ J : T.int) : Γ)‖ ≤ gaussNorm (T.zcoeff (η J - ηL)) r := by
    intro J
    have hξJ : ξ J = ⟨η J, hηint J⟩ * ((u J : (T.int)ˣ) : T.int) := Subtype.ext (by
      simp only [hηdef, Subring.coe_mul]
      rw [mul_assoc, ← Subring.coe_mul, Units.inv_mul]; simp)
    have hη : (⟨η J, hηint J⟩ : T.int) = ηp + ⟨η J - ηL, sub_mem (hηint J) hLint⟩ :=
      Subtype.ext (by simp only [Subring.coe_add, hηp]; ring)
    rw [← intEval_apply, hξJ, map_mul, norm_mul, hη, map_add, intEval_apply, intEval_apply]
    rw [show ((ηp : T.int) : Γ) = ηp from rfl, T.ptE_ξ hηL, zero_add]
    refine (mul_le_of_le_one_right (norm_nonneg _) (T.norm_intEval_le_one hηL _)).trans ?_
    refine (T.norm_ptE_le hηL ?_).trans ?_
    · rw [hradL, hr 0]; exact hconv _ (sub_mem (hηint J) hLint)
    · rw [hradL, hr 0]
  refine squeeze_zero (fun J => norm_nonneg _) hval ?_
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
  refine ⟨N, fun J hJ => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (gaussNorm_nonneg hr0)]
  exact (hN J hJ).trans_lt (half_lt_self hε)
end GroundTheory.PAdicHodge.TeichLift
