-- Prove2me | solution 1 for GlobalTheory.GalStep.tail_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:26:46.68659+00:00
-- url     : https://prove2.me/submissions/41276a05-49f4-436a-bdea-a5ea4b42a5c4

import Mathlib
import Definitions.hex_3e.hex_73.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsPotential
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_41.hex_1d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeCrystallineLattices_f7c19956c6994ea9
import Definitions.hex_95.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ConductorExponents
import Definitions.hex_4a.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanOfPowMul
import Theorems.hex_0b.hex_4e.Thm_GlobalTheory_GalStep_YD_add
import Theorems.hex_91.hex_a9.Thm_GlobalTheory_GalStep_YD_E_pow_smul
import Theorems.hex_3b.hex_88.Thm_GlobalTheory_GalStep_mem_span_of_pow_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_b6.hex_d6.Thm_GlobalTheory_BK_N_mem
import Theorems.hex_26.hex_b9.Thm_GlobalTheory_BK_PhiMod_EN_apply
import Theorems.hex_2e.hex_14.Thm_GlobalTheory_BK_PhiMod_M_le_Man
import Theorems.hex_af.hex_51.Thm_GlobalTheory_BK_PhiMod_conn_smul
import Theorems.hex_04.hex_6a.Thm_GlobalTheory_BK_PhiMod_conn_xiExt
import Theorems.hex_06.hex_46.Thm_GlobalTheory_BK_Raises_pow_mem
import Theorems.hex_77.hex_e7.Thm_GlobalTheory_BK_Rot_invL
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_d5.hex_a0.Thm_GlobalTheory_BK_derivative_mem_R
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_79.hex_d3.Thm_GlobalTheory_FrobInj_pow_mem
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.GalStep
variable {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [Algebra ℤ_[l] O]
variable {a : ℕ} [NeZero a] {e : ℕ} [NeZero e] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {K : Type} [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] [NormedAlgebra ℚ_[l] K]
  [CompleteSpace K] (t : Wq l a →ₐ[ℤ_[l]] O) (ϖ : PiSys l e) {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.GalStep
theorem _root_.solution (P : PhiMod O K l e a ι) (hnz : ∀ y : OD l O, ED K t ϖ * y = 0 → y = 0)
    (hman : ∀ α : ℕ, (∀ v ∈ P.L, E K l e ^ α • v ∈ P.M) →
      ∀ w ∈ P.Mext (invL l (S O K e)), E K l e ^ α • P.xiExt w ∈ P.Man)
    (hdesc : ∀ (i : ℕ) (w : Vec K a ι), w ∈ P.Mext (invL l (S O K e)) →
      (fun τ j => descN K i (w τ j)) ∈ P.Mext (invL l (S O K e)))
    (α β₀ n : ℕ) (hα : ∀ v ∈ P.L, E K l e ^ α • v ∈ P.M) {m : Vec K a ι} (hm : m ∈ P.M)
    (hn : E K l e ^ n • P.EN m ∈ P.Man) {wx : Vec K a ι} (hwx : wx ∈ P.Mext (invL l (S O K e)))
    (hwxdef : P.xiExt wx = E K l e ^ (β₀ + n) • m) (j : ι)
    (hD1 : ED K t ϖ * YD t ϖ (E K l e ^ α • P.xiExt (fun τ k => descN K 1 (wx τ k))) j ∈
      Ideal.span {ED K t ϖ ^ (α + (β₀ + n))}) :
    YD t ϖ (E K l e ^ n • P.EN m) j ∈ Ideal.span {ED K t ϖ ^ n} := by
  obtain ⟨x, hxdef⟩ : ∃ x, x = E K l e ^ (β₀ + n) • m := ⟨_, rfl⟩
  rw [← hxdef] at hwxdef
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = α + (β₀ + n) := ⟨_, rfl⟩
  rw [← hγ] at hD1
  have hwx1 : (fun τ k => descN K 1 (wx τ k)) = fun τ k => N K (wx τ k) := by
    funext τ k
    simp [descN, descPochhammer_one]
  have hconn : P.xiExt (fun τ k => descN K 1 (wx τ k)) = P.conn x := by
    rw [hwx1, ← P.conn_xiExt, hwxdef]
  have hcM : E K l e ^ α • P.conn x ∈ P.Man := by
    rw [← hconn]
    exact hman α hα _ (hdesc 1 wx hwx)
  have hE : E K l e ∈ Rpi O K l e := E_mem l e _
  have hD1' : YD t ϖ (E K l e ^ (α + 1) • P.conn x) j ∈ Ideal.span {ED K t ϖ ^ γ} := by
    have h1 := congrFun (YD_E_pow_smul t ϖ hcM 1) j
    rw [smul_smul, ← pow_add, add_comm 1 α, Pi.smul_apply, smul_eq_mul, pow_one] at h1
    rw [h1]
    rwa [hconn] at hD1
  have hNE : N K (E K l e) ∈ Rpi O K l e := N_mem (derivative_mem_R l hE)
  obtain ⟨y1, hy1def⟩ : ∃ y1, y1 = (((β₀ + n : ℕ) : PowerSeries K) * N K (E K l e)) • m := ⟨_, rfl⟩
  have hy1 : y1 ∈ P.Man := hy1def ▸ P.smul_mem_Man (mul_mem (natCast_mem _ _) hNE) (P.M_le_Man hm)
  have hkey : E K l e ^ (α + 1) * N K (E K l e ^ (β₀ + n)) =
      E K l e ^ γ * (((β₀ + n : ℕ) : PowerSeries K) * N K (E K l e)) := by
    rw [hγ]
    rcases Nat.eq_zero_or_pos (β₀ + n) with h0 | h0
    · rw [h0, pow_zero, Derivation.map_one_eq_zero, Nat.cast_zero]
      ring
    · obtain ⟨b, hb⟩ : ∃ b, β₀ + n = b + 1 := ⟨β₀ + n - 1, by omega⟩
      rw [hb, Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring
  have hdec : E K l e ^ (α + 1) • P.conn x = E K l e ^ γ • y1 + E K l e ^ γ • P.EN m := by
    funext τ i
    rw [hxdef, P.conn_smul, hy1def, P.EN_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hγ] at hkey ⊢
    linear_combination (m τ i) * hkey
  have hγM : E K l e ^ γ • y1 ∈ P.Man := P.smul_mem_Man (pow_mem hE γ) hy1
  have hENM : E K l e ^ γ • P.EN m ∈ P.Man := by
    have h1 : E K l e ^ (α + 1) • P.conn x ∈ P.Man := by
      rw [pow_succ, mul_comm, mul_smul]
      exact P.smul_mem_Man hE hcM
    have h2 : E K l e ^ γ • P.EN m = E K l e ^ (α + 1) • P.conn x - E K l e ^ γ • y1 := by
      rw [hdec]
      abel
    rw [h2]
    exact sub_mem h1 hγM
  have hsum := congrFun (YD_add t ϖ hγM hENM) j
  rw [← hdec, Pi.add_apply] at hsum
  have hy1' : YD t ϖ (E K l e ^ γ • y1) j ∈ Ideal.span {ED K t ϖ ^ γ} := by
    rw [YD_E_pow_smul t ϖ hy1 γ, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hEN : YD t ϖ (E K l e ^ γ • P.EN m) j ∈ Ideal.span {ED K t ϖ ^ γ} := by
    have h1 : YD t ϖ (E K l e ^ γ • P.EN m) j =
        YD t ϖ (E K l e ^ (α + 1) • P.conn x) j - YD t ϖ (E K l e ^ γ • y1) j := by
      rw [hsum]
      ring
    rw [h1]
    exact sub_mem hD1' hy1'
  have hsplit : E K l e ^ γ • P.EN m = E K l e ^ (α + β₀) • (E K l e ^ n • P.EN m) := by
    rw [smul_smul, ← pow_add, hγ, add_assoc]
  rw [hsplit, YD_E_pow_smul t ϖ hn (α + β₀), Pi.smul_apply, smul_eq_mul, hγ, ← add_assoc] at hEN
  exact mem_span_of_pow_mul hnz (α + β₀) n hEN
end GlobalTheory.GalStep
