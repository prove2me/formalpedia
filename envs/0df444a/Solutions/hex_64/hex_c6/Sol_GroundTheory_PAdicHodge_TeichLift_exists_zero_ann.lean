-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.exists_zero_ann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T00:21:57.432682+00:00
-- url     : https://prove2.me/submissions/a3610390-d03e-49b8-8271-3e5d35abc1d3

import Mathlib
import Definitions.hex_a9.hex_d7.Def_GroundTheory_PAdicHodge_IsUnitAnnResOfMultEqZero
import Definitions.hex_32.hex_a4.Def_GroundTheory_PAdicHodge_ExtRobbaBezout
import Definitions.hex_49.hex_4a.Def_GroundTheory_PAdicHodge_PtEvalPtProdEqZeroOfMem
import Theorems.hex_6d.hex_2c.Thm_GroundTheory_PAdicHodge_TeichLift_mult_ptProd
import Theorems.hex_ae.hex_72.Thm_GroundTheory_PAdicHodge_TeichLift_extNorm_ptProd
import Theorems.hex_01.hex_69.Thm_GroundTheory_PAdicHodge_TeichLift_exists_step_pt
import Theorems.hex_a3.hex_c4.Thm_GroundTheory_PAdicHodge_TeichLift_exists_limit_pt
import Theorems.hex_56.hex_8e.Thm_GroundTheory_PAdicHodge_TeichLift_mult_eq_of_approx_ann
import Theorems.hex_e8.hex_b0.Thm_GroundTheory_PAdicHodge_TeichLift_exists_lt_of_prod_lt
import Theorems.hex_3e.hex_a0.Thm_GroundTheory_PAdicHodge_TeichLift_ptEval_ptProd_eq_zero_of_mem
import Theorems.hex_94.hex_28.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_ptEval__Ext_eq_ptE_67d2c007f064
import Theorems.hex_aa.hex_ea.Thm_GroundTheory_PAdicHodge_ACris_IsACrisFraction_pow
import Theorems.hex_af.hex_b0.Thm_GroundTheory_PAdicHodge_ExtRobba_gammaTeichFrob_a
import Theorems.hex_90.hex_33.Thm_GroundTheory_PAdicHodge_FrobeniusLift_coe_phiBounded
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_db.hex_e2.Thm_GroundTheory_PAdicHodge_Laurent_rev_apply
import Theorems.hex_b9.hex_3e.Thm_GroundTheory_PAdicHodge_Laurent_rev_rev
import Theorems.hex_92.hex_d1.Thm_GroundTheory_PAdicHodge_PhiModule_coe_restrict_apply
import Theorems.hex_ac.hex_48.Thm_GroundTheory_PAdicHodge_PhiModule_quot_mk
import Theorems.hex_d3.hex_89.Thm_GroundTheory_PAdicHodge_Robba_IsGaussScaling_pow
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_83.hex_4f.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRad
import Theorems.hex_f2.hex_17.Thm_GroundTheory_PAdicHodge_TeichLift_TeichFrob_coe_powRadRoot
import Theorems.hex_4d.hex_9d.Thm_GroundTheory_PAdicHodge_TeichLift_annEval_toAnn
import Theorems.hex_00.hex_e9.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_eq_of_sub_lt
import Theorems.hex_8e.hex_0a.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_sub_le
import Theorems.hex_23.hex_a5.Thm_GroundTheory_PAdicHodge_TeichLift_annNorm_toAnn
import Theorems.hex_a2.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annIoc
import Theorems.hex_77.hex_9c.Thm_GroundTheory_PAdicHodge_TeichLift_coe_annRadOf
import Theorems.hex_98.hex_59.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ne_zero_of_annNorm_sub_lt
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b1.hex_f7.Thm_GroundTheory_PAdicHodge_TeichLift_coreVal_coreOf
import Theorems.hex_b4.hex_6f.Thm_GroundTheory_PAdicHodge_TeichLift_exists_coeAnn_near
import Theorems.hex_5f.hex_27.Thm_GroundTheory_PAdicHodge_TeichLift_exists_factor_annulus
import Theorems.hex_e3.hex_3d.Thm_GroundTheory_PAdicHodge_TeichLift_exists_pos_le_annNorm
import Theorems.hex_42.hex_74.Thm_GroundTheory_PAdicHodge_TeichLift_mult_mul
import Theorems.hex_9e.hex_f1.Thm_GroundTheory_PAdicHodge_TeichLift_norm_annEval_le
import Theorems.hex_06.hex_ca.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_le
import Theorems.hex_0f.hex_e6.Thm_GroundTheory_PAdicHodge_TeichLift_norm_ptEval_of_mult_eq_zero
import Theorems.hex_97.hex_4e.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_ne_zero
import Theorems.hex_70.hex_76.Thm_GroundTheory_PAdicHodge_TeichLift_rootExists
import Theorems.hex_6f.hex_32.Thm_GroundTheory_PAdicHodge_TeichLift_toAnn_coe
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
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
set_option maxHeartbeats 1600000
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (v : T.Ann ρ0 σ0) (hv : ∀ s, 0 < T.annNorm ρ0 σ0 s v) (r : AnnRad ρ0 σ0)
    (hr0 : (σ0 : ℝ) < r) (hr1 : (r : ℝ) < ρ0) (c0 : T.Econ ρ0)
    (hc0 : ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn c0) < T.annNorm ρ0 σ0 s v)
    (hm : 1 ≤ T.mult (c0 : T.RobbaExt ρ0) r) :
    ∃ (ξ : T.int) (hξ : T.IsPrimOne ξ) (hrad : T.ptRad ξ = r),
      T.annEval hξ (by rw [hrad]; exact r.2) v = 0 := by
  classical
  set m : ℕ := (T.mult (c0 : T.RobbaExt ρ0) r).toNat with hmdef
  have hm' : (m : ℤ) = T.mult (c0 : T.RobbaExt ρ0) r := Int.toNat_of_nonneg (by omega)
  have hm1 : 1 ≤ m := by omega
  set R : ℝ := (r : ℝ) with hRdef
  have hR0 : 0 < R := σ0.2.1.trans hr0
  have hR1 : R < 1 := hr1.trans ρ0.2.2
  set Nr := T.annNorm ρ0 σ0 r v with hNrdef
  have hNr : 0 < Nr := hv r
  obtain ⟨μ, hμ, hμle⟩ := T.exists_pos_le_annNorm v hv

  set t : ℕ → ℝ := fun J => R ^ 2 / 2 * (1 / 2) ^ J with htdef
  have ht0 : ∀ J, 0 < t J := fun J => by simp only [htdef]; positivity
  have htR : ∀ J, t J < R := by
    intro J
    have h1 : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc t J ≤ R ^ 2 / 2 * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < R := by nlinarith
  have htanti : Antitone t := fun J K hJK => by
    simp only [htdef]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hJK) (by positivity)
  have htlim : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (R ^ 2 / 2)
    rwa [mul_zero] at this
  set ε : ℕ → ℝ := fun J => Nr * (t J / R) ^ m with hεdef
  have hε0 : ∀ J, 0 < ε J := fun J => mul_pos hNr (pow_pos (div_pos (ht0 J) hR0) m)
  have hεanti : Antitone ε := fun J K hJK => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (ht0 K).le hR0.le) (div_le_div_of_nonneg_right (htanti hJK) hR0.le) m)
    hNr.le
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun J => t J / R) atTop (𝓝 0) := by simpa using htlim.div_const R
    have h2 := (h1.pow m).const_mul Nr
    rwa [zero_pow (by omega), mul_zero] at h2
  have hεt : ∀ J, ε J * R ^ m / Nr = t J ^ m := fun J => by
    simp only [hεdef]; field_simp; rw [div_pow]; field_simp

  have happ : ∀ J, ∃ c : T.Econ ρ0, ∀ s, T.annNorm ρ0 σ0 s (v - T.coeAnn c) < min (ε J) (μ / 2) :=
    fun J => T.exists_coeAnn_near v (lt_min (hε0 J) (half_pos hμ))
  choose c hc using happ
  have hgood : ∀ J s, T.annNorm ρ0 σ0 s (v - T.coeAnn (c J)) < T.annNorm ρ0 σ0 s v := fun J s =>
    (hc J s).trans_le ((min_le_right _ _).trans ((half_le_self hμ.le).trans (hμle s)))
  have hcε : ∀ J s, T.annNorm ρ0 σ0 s (v - T.coeAnn (c J)) < ε J := fun J s =>
    (hc J s).trans_le (min_le_left _ _)
  have hc0' : ∀ J, (c J : T.RobbaExt ρ0) ≠ 0 := fun J =>
    T.coe_ne_zero_of_annNorm_sub_lt (annIn ρ0 σ0) (hgood J _)
  have hmJ : ∀ J, T.mult (c J : T.RobbaExt ρ0) R = m := fun J => by
    rw [hm']; exact (T.mult_eq_of_approx_ann hc0 (hgood J) hr0 hr1).symm

  have hfac : ∀ J, ∃ (l : List T.Pt) (y : T.RobbaExt ρ0),
      (∀ P ∈ l, R ≤ T.ptRad P.1 ∧ T.ptRad P.1 ≤ R) ∧ (c J : T.RobbaExt ρ0) = T.ptProd ρ0 l * y ∧ y ≠ 0 ∧
        ∀ σ, R ≤ σ → σ ≤ R → T.mult y σ = 0 := fun J =>
    T.exists_factor_annulus T.rootExists hR0 le_rfl hr1 (hc0' J)
  choose l y hl hcy hy0 hym using hfac
  have hlrad : ∀ J, ∀ P ∈ l J, T.ptRad P.1 = R := fun J P hP => le_antisymm (hl J P hP).2 (hl J P hP).1
  have hlen : ∀ J, (l J).length = m := by
    intro J
    have h := hmJ J
    rw [hcy J, T.mult_mul (T.ptProd_ne_zero _) (hy0 J) ⟨hR0, hr1⟩, T.mult_ptProd _ ⟨hR0, hr1⟩ (hlrad J),
      hym J R le_rfl le_rfl, add_zero] at h
    exact_mod_cast h

  have hrIoc : ∀ {ξ : T.int} (hξ : T.IsPrimOne ξ) (hrad : T.ptRad ξ = R),
      T.ptRadIoc hξ (hrad.trans_le hr1.le) = annIoc r := fun hξ hrad => Subtype.ext hrad
  have hnc : ∀ J, T.extNorm ρ0 (annIoc r) (c J : T.RobbaExt ρ0) = Nr := by
    intro J
    rw [← annNorm_toAnn, toAnn_coe]
    exact T.annNorm_eq_of_sub_lt (hgood J r)
  have hny : ∀ J, T.extNorm ρ0 (annIoc r) (y J) = Nr / R ^ m := by
    intro J
    have h := hnc J
    rw [hcy J, extNorm_mul, T.extNorm_ptProd _ _ fun P hP => (hlrad J P hP).le, hlen J] at h
    have hRm : 0 < R ^ m := pow_pos hR0 m
    have hc : ((annIoc r : Set.Ioc (0 : ℝ) ρ0) : ℝ) = R := rfl
    rw [hc] at h
    rw [← h]; field_simp
  have hvaly : ∀ J (P : T.Pt) (hP : T.ptRad P.1 = R),
      ‖T.ptEval P.2 (hP.trans_le hr1.le) (y J)‖ = Nr / R ^ m := by
    intro J P hP
    have h := T.norm_ptEval_of_mult_eq_zero (hy0 J) P.2 (hP.trans_lt hr1)
      (by rw [hP]; exact hym J R le_rfl le_rfl)
    rw [h, hrIoc P.2 hP, hny]

  have hstep : ∀ J, ∀ P ∈ l J, ∃ Q ∈ l (J + 1), ‖T.ptE P.2 (Q.1 : Γ)‖ < t J := by
    intro J P hP
    have hPr := hlrad J P hP
    have hPle : T.ptRad P.1 ≤ ρ0 := hPr.trans_le hr1.le
    have h0 : T.ptEval P.2 hPle (c J : T.RobbaExt ρ0) = 0 := by
      rw [hcy J, map_mul, T.ptEval_ptProd_eq_zero_of_mem hP hPle, zero_mul]
    have hsmall : ‖T.ptEval P.2 hPle (c (J + 1) : T.RobbaExt ρ0)‖ < ε J := by
      have e : (c (J + 1) : T.RobbaExt ρ0) = ((c (J + 1) : T.RobbaExt ρ0) - c J) + c J := by ring
      rw [e, map_add, h0, add_zero]
      refine (T.norm_ptEval_le P.2 hPle _).trans_lt ?_
      rw [hrIoc P.2 hPr, ← annNorm_toAnn, map_sub, toAnn_coe, toAnn_coe]
      have e2 : T.coeAnn (c (J + 1)) - T.coeAnn (c J) = (v - T.coeAnn (c J)) - (v - T.coeAnn (c (J + 1))) := by
        ring
      rw [e2]
      exact (T.annNorm_sub_le r _ _).trans_lt (max_lt (hcε J r) ((hcε (J + 1) r).trans_le (hεanti (Nat.le_succ J))))
    rw [hcy (J + 1), map_mul, norm_mul, hvaly (J + 1) P hPr, ptProd, map_list_prod, List.map_map,
      List.norm_prod, List.map_map] at hsmall
    have hprod : ((l (J + 1)).map fun Q => ‖T.ptEval P.2 hPle (T.ξExt Q.1 ρ0)‖).prod < t J ^ (l (J + 1)).length := by
      rw [hlen (J + 1), ← hεt J]
      have hq : 0 < Nr / R ^ m := div_pos hNr (pow_pos hR0 m)
      rw [lt_div_iff₀ hNr]
      have := (lt_div_iff₀ hq).2 hsmall
      calc ((l (J + 1)).map fun Q => ‖T.ptEval P.2 hPle (T.ξExt Q.1 ρ0)‖).prod * Nr
          = (((l (J + 1)).map fun Q => ‖T.ptEval P.2 hPle (T.ξExt Q.1 ρ0)‖).prod * (Nr / R ^ m)) * R ^ m := by
            field_simp
        _ < ε J * R ^ m := by
            refine mul_lt_mul_of_pos_right ?_ (pow_pos hR0 m)
            simpa [Function.comp_def] using hsmall
    obtain ⟨Q, hQ, hQt⟩ := exists_lt_of_prod_lt _ _ (fun Q => norm_nonneg _) (ht0 J).le hprod
    exact ⟨Q, hQ, by rw [← T.ptEval_ξExt_eq_ptE P hPle]; exact hQt⟩

  have hne0 : (l 0) ≠ [] := by
    intro h; have := hlen 0; rw [h, List.length_nil] at this; omega
  obtain ⟨P0, hP0⟩ := List.exists_mem_of_ne_nil _ hne0
  choose nextP hnextP hnextPt using hstep
  let chain : (J : ℕ) → {P : T.Pt // P ∈ l J} := fun J =>
    Nat.rec ⟨P0, hP0⟩ (fun J P => ⟨nextP J P.1 P.2, hnextP J P.1 P.2⟩) J
  have hchain : ∀ J, (chain (J + 1)).1 = nextP J (chain J).1 (chain J).2 := fun J => rfl
  set x : ℕ → T.Pt := fun J => (chain J).1
  have hxr : ∀ J, T.ptRad (x J).1 = R := fun J => hlrad J _ (chain J).2
  have hxstep : ∀ J, ‖T.ptE (x J).2 ((x (J + 1)).1 : Γ)‖ < t J := fun J => by
    show ‖T.ptE (chain J).1.2 ((chain (J + 1)).1.1 : Γ)‖ < t J
    rw [hchain]; exact hnextPt J _ _
  have hΓ : ∀ J, ∃ (q : T.int) (z : L) (V : Γ), IsUnit q ∧ ‖z‖ ≤ t J ∧ V ∈ T.int ∧
      ((x (J + 1)).1 : Γ) = (x J).1 * q + T.teich z * V := fun J =>
    T.exists_step_pt ((hxr (J + 1)).trans (hxr J).symm) (by rw [hxr J]; exact htR J) (hxstep J).le
  choose q z V hq hz hV hrel using hΓ
  obtain ⟨η, hη, hηr, hηlim⟩ := T.exists_limit_pt (fun J => (x J).1) (fun J => (x J).2) hxr q hq z V hV hrel
    t htanti htlim hz (by simp only [htdef]; nlinarith)
  refine ⟨η, hη, hηr, ?_⟩

  have hηle : T.ptRad η ≤ ρ0 := hηr.trans_le hr1.le
  have hbound : ∀ J, ‖T.annEval hη (by rw [hηr]; exact r.2) v‖ ≤
      max (ε J) (‖T.ptE hη ((x J).1 : Γ)‖ * (Nr / R ^ m)) := by
    intro J
    have e : v = (v - T.coeAnn (c J)) + T.coeAnn (c J) := by ring
    rw [e, map_add]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ ?_)
    · refine (T.norm_annEval_le hη _ _).trans ?_
      have : T.ptAnnRad (by rw [hηr]; exact r.2 : T.ptRad η ∈ Set.Icc (σ0 : ℝ) ρ0) = r := Subtype.ext hηr
      rw [this]; exact (hcε J r).le
    · rw [← toAnn_coe, annEval_toAnn, hcy J, map_mul, norm_mul]
      have hperm := List.perm_cons_erase (chain J).2
      have hsplit : T.ptProd ρ0 (l J) = T.ξExt (x J).1 ρ0 * T.ptProd ρ0 ((l J).erase (x J)) := by
        rw [ptProd, (hperm.map _).prod_eq, List.map_cons, List.prod_cons]; rfl
      rw [hsplit, map_mul, norm_mul, T.ptEval_ξExt_eq_ptE ⟨η, hη⟩ hηle]
      have h1 : ‖T.ptEval hη hηle (T.ptProd ρ0 ((l J).erase (x J)))‖ ≤ 1 := by
        refine (T.norm_ptEval_le hη hηle _).trans ?_
        rw [T.extNorm_ptProd _ _ fun P hP => by
          rw [hlrad J P (List.mem_of_mem_erase hP)]; exact hηr.ge]
        exact pow_le_one₀ (T.ptRad_pos' hη).le (T.ptRad_lt_one' hη).le
      have h2 : ‖T.ptEval hη hηle (y J)‖ ≤ Nr / R ^ m := by
        refine (T.norm_ptEval_le hη hηle _).trans ?_
        rw [hrIoc hη hηr, hny]
      calc ‖T.ptE hη ((x J).1 : Γ)‖ * ‖T.ptEval hη hηle (T.ptProd ρ0 ((l J).erase (x J)))‖ *
            ‖T.ptEval hη hηle (y J)‖ ≤ ‖T.ptE hη ((x J).1 : Γ)‖ * 1 * (Nr / R ^ m) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
              (mul_nonneg (norm_nonneg _) zero_le_one)
        _ = ‖T.ptE hη ((x J).1 : Γ)‖ * (Nr / R ^ m) := by ring
  have hlim : Tendsto (fun J => max (ε J) (‖T.ptE hη ((x J).1 : Γ)‖ * (Nr / R ^ m))) atTop (𝓝 0) := by
    have := hεlim.max (hηlim.mul_const (Nr / R ^ m))
    rwa [zero_mul, max_self] at this
  exact norm_eq_zero.1 (le_antisymm (ge_of_tendsto' hlim hbound) (norm_nonneg _))
end GroundTheory.PAdicHodge.TeichLift
