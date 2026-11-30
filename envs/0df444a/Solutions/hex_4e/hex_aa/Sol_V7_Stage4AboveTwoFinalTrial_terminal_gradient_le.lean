-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.terminal_gradient_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:18:21.399308+00:00
-- url     : https://prove2.me/submissions/bbe275bd-1d2b-43ae-b415-992ae1847cda

import Definitions.hex_c0.hex_25.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Contract
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Definitions.hex_cd.hex_23.Def_V7_Proofs_Stage4AboveTwoFinalTrial_AnalyticBridge
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_8a.hex_a7.Thm_V7_Stage3BelowTwoS3F_cocoPairHolds_exact_iff
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_2d.hex_54.Thm_V7_Stage3BelowTwoS3F_dual_dynamics
import Theorems.hex_42.hex_29.Thm_V7_Stage3BelowTwoS3F_dual_queried_at
import Theorems.hex_7e.hex_96.Thm_V7_Stage3BelowTwoS3F_dual_trace_exact
import Theorems.hex_0a.hex_b1.Thm_V7_Stage3BelowTwoS3F_dual_trace_length
import Theorems.hex_63.hex_a9.Thm_V7_Stage3BelowTwoS3F_exists_minimizer_at_radius
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_9f.hex_48.Thm_V7_Stage3BelowTwoS3F_normalizedGradient_phaseTwo
import Theorems.hex_5b.hex_5e.Thm_V7_Stage3BelowTwoS3F_normalized_bddBelow
import Theorems.hex_1a.hex_0c.Thm_V7_Stage3BelowTwoS3F_normalized_convex
import Theorems.hex_ee.hex_ea.Thm_V7_Stage3BelowTwoS3F_normalized_coordinateGradient
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_99.hex_b4.Thm_V7_Stage3BelowTwoS3F_primal_dynamics
import Theorems.hex_8a.hex_83.Thm_V7_Stage3BelowTwoS3F_primal_queried_at
import Theorems.hex_cd.hex_7e.Thm_V7_Stage3BelowTwoS3F_primal_trace_exact
import Theorems.hex_96.hex_a9.Thm_V7_Stage3BelowTwoS3F_primal_trace_length
import Theorems.hex_8d.hex_ce.Thm_V7_Stage3BelowTwoS3F_sInf_range_eq_of_min
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_fb.hex_e9.Thm_V7_Stage4AboveTwoFinalTrial_delta_pos
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_0b.hex_3a.Thm_V7_Stage4AboveTwoFinalTrial_dual_dynamics
import Theorems.hex_f6.hex_d3.Thm_V7_Stage4AboveTwoFinalTrial_dual_queried_at
import Theorems.hex_68.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dual_trace_exact
import Theorems.hex_3c.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_dual_trace_length
import Theorems.hex_74.hex_c3.Thm_V7_Stage4AboveTwoFinalTrial_etaD_pos
import Theorems.hex_b9.hex_98.Thm_V7_Stage4AboveTwoFinalTrial_etaF_pos
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_0b.hex_68.Thm_V7_Stage4AboveTwoFinalTrial_normalizedGradient_phaseTwo
import Theorems.hex_96.hex_d4.Thm_V7_Stage4AboveTwoFinalTrial_one_le_nD
import Theorems.hex_63.hex_e9.Thm_V7_Stage4AboveTwoFinalTrial_one_le_nF
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
import Theorems.hex_d0.hex_87.Thm_V7_Stage4AboveTwoFinalTrial_primalState_zero
import Theorems.hex_9b.hex_1d.Thm_V7_Stage4AboveTwoFinalTrial_primal_dynamics
import Theorems.hex_fe.hex_60.Thm_V7_Stage4AboveTwoFinalTrial_primal_queried_at
import Theorems.hex_bf.hex_4c.Thm_V7_Stage4AboveTwoFinalTrial_primal_trace_exact
import Theorems.hex_7c.hex_49.Thm_V7_Stage4AboveTwoFinalTrial_primal_trace_length
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
import Theorems.hex_92.hex_66.Thm_V7_abovePhaseOneHorizonBound
import Theorems.hex_3a.hex_3e.Thm_V7_abovePhaseTwoTerminalGradientBound
import Theorems.hex_83.hex_a3.Thm_V7_belowGuardScaling
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.primalState_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
open V7.Stage3BelowTwoS3F
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (p eps M D : ℝ) (hp : 2 < p)
    (heps : 0 < eps) (hM : 0 < M) (hD : 0 < D)
    (inst : PositiveInstance p d x0) (hDR : inst.R ≤ D)
    (hP : ∀ k < nF p eps M D, cocoPairHolds p M
      (phaseOneObs p eps M D x0 inst.oracle k)
      (phaseOneObs p eps M D x0 inst.oracle (k + 1)))
    (hQ : ∀ k < nD p eps M D, cocoPairHolds p M
      (phaseTwoObs p eps M D x0 inst.oracle k)
      (phaseTwoObs p eps M D x0 inst.oracle (k + 1))) :
    lpNorm (conjugateExponent p)
      (phaseTwoObs p eps M D x0 inst.oracle (nD p eps M D)).gradient ≤ eps := by
  let nf := nF p eps M D
  let nd := nD p eps M D
  let delta0 := delta eps M D
  have hp1 : 1 < p := by linarith
  have hdelta : 0 < delta0 := delta_pos heps hM hD
  have hnf : 1 ≤ nf := one_le_nF hp heps hM hD
  have hnd : 1 ≤ nd := one_le_nD hp heps hM hD
  obtain ⟨xstar, hxstar, hradius⟩ := exists_minimizer_at_radius inst hp1
  have hxD : lpNorm p (xstar - x0) ≤ D := hradius.trans_le hDR
  let z : Point d := (1 / D) • (xstar - x0)
  have hzphys : x0 + D • z = xstar := by
    dsimp [z]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hD.ne']
    ring
  have hznorm : lpNorm p z ≤ 1 := by
    change O3.lpNorm p ((1 / D) • (xstar - x0)) ≤ 1
    rw [O3.Stage2RouteC.lpNorm_smul hp1.le,
      abs_of_pos (one_div_pos.mpr hD)]
    simpa [div_eq_mul_inv, mul_comm] using (div_le_one hD).2 hxD
  let oracle1 := phaseOneOracle x0 M D inst.oracle
  let fstar1 := oracle1.value z
  let pdata := primalData p (etaF p) nf oracle1 fstar1
  have hzmin1 : ∀ y, oracle1.value z ≤ oracle1.value y := by
    intro y
    dsimp [oracle1, phaseOneOracle, normalizedPairOracle]
    rw [hzphys]
    exact div_le_div_of_nonneg_right (by linarith [hxstar (x0 + D • y)])
      (mul_nonneg hM.le (sq_nonneg D))
  have hpguards : ∀ k < nf,
      FunctionBregman oracle1.value oracle1.gradient
          (primalState p (etaF p) nf oracle1 k).x
          (primalState p (etaF p) nf oracle1 (k + 1)).x ≥
        (1 / 2) * (lpNorm (conjugateExponent p)
          (oracle1.gradient (primalState p (etaF p) nf oracle1 k).x -
            oracle1.gradient (primalState p (etaF p) nf oracle1 (k + 1)).x)) ^
              (2 : ℕ) := by
    intro k hk
    have hphys := hP k (by simpa [nf] using hk)
    have hguard : CocoercivityGuard p M inst.oracle
        (phaseOneObs p eps M D x0 inst.oracle k).point
        (phaseOneObs p eps M D x0 inst.oracle (k + 1)).point :=
      (cocoPairHolds_exact_iff p M inst.oracle _ _).1 hphys
    have hs := (belowGuardScaling p M D hp1 hM hD d inst.oracle x0
      (primalState p (etaF p) nf oracle1 k).x
      (primalState p (etaF p) nf oracle1 (k + 1)).x).2.2
    apply hs.2
    simpa [phaseOneObs, phaseOneState, oracle1, nf,
      O3.PairOracle.observe] using hguard
  have hpass : AbovePrimalPhaseAssumptions pdata := by
    have hdyn := primal_dynamics p (etaF p) nf hp (etaF_pos hp) hnf
      oracle1 fstar1
    rcases hdyn with ⟨hn, hcoeff, hs0, hv0, hx0, hstep⟩
    refine ⟨⟨hn, hcoeff, hs0, hv0, hx0, hstep⟩,
      normalized_convex inst x0 hM hD,
      normalized_coordinateGradient inst x0 hM hD, ?_,
      ⟨z, rfl, hzmin1⟩, hcoeff, hs0, hv0, hx0, ?_,
      primal_trace_exact p (etaF p) nf oracle1,
      primal_trace_length p (etaF p) nf oracle1, ?_⟩
    · exact (sInf_range_eq_of_min oracle1.value z hzmin1).symm
    · intro k hk
      exact ⟨(hstep k hk).1, (hstep k hk).2.1, (hstep k hk).2.2,
        hpguards k hk⟩
    · intro k hk
      exact primal_queried_at p (etaF p) nf oracle1 k hk
  have hgap1 : oracle1.value (primalState p (etaF p) nf oracle1 nf).x -
      fstar1 ≤ delta0 := by
    apply abovePhaseOneHorizonBound p hp delta0 hdelta nf
      (by rfl) pdata hpass z rfl hznorm
    · rfl
    · rfl
  let center := phaseTwoCenter p eps M D x0 inst.oracle
  let oracle2 := phaseTwoOracle p eps M D x0 inst.oracle
  let ddata := dualData p (etaD p eps M D) nd oracle2
  let z2 : Point d := (1 / D) • (xstar - center)
  have hz2phys : center + D • z2 = xstar := by
    dsimp [z2]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hD.ne']
    ring
  have hzmin2 : ∀ y, oracle2.value z2 ≤ oracle2.value y := by
    intro y
    dsimp [oracle2, phaseTwoOracle, normalizedPairOracle]
    rw [hz2phys]
    exact div_le_div_of_nonneg_right (by linarith [hxstar (center + D • y)])
      (mul_nonneg hM.le (sq_nonneg D))
  have hqguards : ∀ k < nd,
      FunctionBregman oracle2.value oracle2.gradient
          (dualQ p (etaD p eps M D) nd oracle2 k)
          (dualQ p (etaD p eps M D) nd oracle2 (k + 1)) ≥
        (1 / 2) * (lpNorm (conjugateExponent p)
          (oracle2.gradient (dualQ p (etaD p eps M D) nd oracle2 k) -
            oracle2.gradient
              (dualQ p (etaD p eps M D) nd oracle2 (k + 1)))) ^ (2 : ℕ) := by
    intro k hk
    have hphys := hQ k (by simpa [nd] using hk)
    have hguard : CocoercivityGuard p M inst.oracle
        (phaseTwoObs p eps M D x0 inst.oracle k).point
        (phaseTwoObs p eps M D x0 inst.oracle (k + 1)).point :=
      (cocoPairHolds_exact_iff p M inst.oracle _ _).1 hphys
    have hs := (belowGuardScaling p M D hp1 hM hD d inst.oracle center
      (dualQ p (etaD p eps M D) nd oracle2 k)
      (dualQ p (etaD p eps M D) nd oracle2 (k + 1))).2.2
    apply hs.2
    simpa [phaseTwoObs, center, oracle2, nd,
      O3.PairOracle.observe] using hguard
  have hdass : AboveDualPhaseAssumptions ddata := by
    have hdyn := dual_dynamics p (etaD p eps M D) nd hp
      (etaD_pos hp heps hM hD) hnd oracle2
    refine ⟨hdyn, normalized_convex inst center hM hD,
      normalized_coordinateGradient inst center hM hD,
      normalized_bddBelow inst center hM hD,
      dual_trace_exact p (etaD p eps M D) nd oracle2,
      dual_trace_length p (etaD p eps M D) nd oracle2,
      (fun k hk => ⟨dual_queried_at p (etaD p eps M D) nd oracle2 k hk,
        rfl⟩), hdyn.2.2.1, ?_⟩
    intro k hk
    exact ⟨(hdyn.2.2.2 k hk).1, (hdyn.2.2.2 k hk).2, hqguards k hk⟩
  have hsinf2 : sInf (Set.range oracle2.value) = oracle2.value z2 :=
    sInf_range_eq_of_min oracle2.value z2 hzmin2
  have hlink : oracle2.value (dualQ p (etaD p eps M D) nd oracle2 0) -
      oracle2.value z2 =
      oracle1.value (primalState p (etaF p) nf oracle1 nf).x - fstar1 := by
    simp only [dualQ_zero]
    have hcenter : center =
        x0 + D • (primalState p (etaF p) nf oracle1 nf).x := by rfl
    change
      ((inst.oracle.value (center + D • (0 : Point d)) -
          inst.oracle.value center) / (M * D ^ 2) -
        (inst.oracle.value (center + D • z2) - inst.oracle.value center) /
          (M * D ^ 2)) =
      ((inst.oracle.value
          (x0 + D • (primalState p (etaF p) nf oracle1 nf).x) -
            inst.oracle.value x0) / (M * D ^ 2) -
        (inst.oracle.value (x0 + D • z) - inst.oracle.value x0) /
          (M * D ^ 2))
    simp only [smul_zero, add_zero]
    rw [hz2phys, hzphys, hcenter]
    ring
  have hgap0 : ddata.oracle.value (ddata.q 0) -
      sInf (Set.range ddata.oracle.value) ≤ delta0 := by
    change oracle2.value (dualQ p (etaD p eps M D) nd oracle2 0) -
      sInf (Set.range oracle2.value) ≤ delta0
    rw [hsinf2, hlink]
    exact hgap1
  have hdual := (abovePhaseTwoTerminalGradientBound p hp delta0 hdelta nd
    (by rfl) ddata hdass hgap0 (by rfl) (by rfl)).2
  have hscale : lpNorm (conjugateExponent p)
      (oracle2.gradient (dualQ p (etaD p eps M D) nd oracle2 nd)) =
      (1 / (M * D)) * lpNorm (conjugateExponent p)
        (phaseTwoObs p eps M D x0 inst.oracle nd).gradient := by
    rw [← normalizedGradient_phaseTwo]
    change O3.lpNorm (O3.conjugateExponent p) ((1 / (M * D)) • _) = _
    rw [O3.Stage2RouteC.lpNorm_smul
      (O3.one_lt_conjugateExponent hp1).le,
      abs_of_pos (one_div_pos.mpr (mul_pos hM hD))]
  change lpNorm (conjugateExponent p)
    (oracle2.gradient (dualQ p (etaD p eps M D) nd oracle2 nd)) ≤ delta0 at hdual
  rw [hscale] at hdual
  have hMD : 0 < M * D := mul_pos hM hD
  have hscaled : (1 / (M * D)) *
      lpNorm (conjugateExponent p)
        (phaseTwoObs p eps M D x0 inst.oracle nd).gradient ≤
      (1 / (M * D)) * eps := by
    simpa [delta0, delta, div_eq_mul_inv, mul_comm] using hdual
  exact (mul_le_mul_iff_left₀ (one_div_pos.mpr hMD)).mp
    (by simpa [nd, mul_comm] using hscaled)
end V7.Stage4AboveTwoFinalTrial
