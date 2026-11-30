-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.smooth_shiftedLpNorm_gradient_dual_norm_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:58:00.976846+00:00
-- url     : https://prove2.me/submissions/8dbbc693-902f-4c77-ac03-d3bdd466586f

import Definitions.hex_e0.hex_23.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_QueryGap
import Definitions.hex_fa.hex_38.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_OutsideGradient
import Theorems.hex_1b.hex_03.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_lpNorm_supporting_vector_dual_norm_eq_one
import Theorems.hex_e4.hex_3d.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_kernel_radial_barrier_of_unit_boundary
import Theorems.hex_ad.hex_ef.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_supporting_vector_eq_coordinate_gradient
import Theorems.hex_23.hex_d4.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_shiftedLpNorm_convex_oneLipschitz
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_8f.hex_6f.Thm_V7_Stage5AboveTwoLowerResume_exists_infimal_minimizer_of_radial_kernel
import Theorems.hex_18.hex_f3.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_localSmoothingValue_supporting_of_minimizers
import Theorems.hex_01.hex_10.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_minimizer_supporting_inequality
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLowerResume
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution
    (kernel : SmoothingKernelData p d) (hp : 1 < p)
    {chi : ℝ} (hchi : 0 < chi)
    (hkernel : SmoothingKernelAssumptions kernel)
    {x : Point d} (hx : chi < lpNorm p x) :
    lpNorm (conjugateExponent p)
      ((kernel.smooth chi (fun z => lpNorm p z - 3 / 2)).gradient x) = 1 := by
  obtain ⟨hM, hconvPhi, hC2, hgradPhi, hHessian, hphiNonneg, hphi0,
    hgrad0, hboundary, hquad, hsymm, hvalue, hsmooth, hlocal, hequiv⟩ := hkernel
  let ell : Point d → ℝ := fun z => lpNorm p z - 3 / 2
  have hell := shiftedLpNorm_convex_oneLipschitz (d := d) hp.le (c := (3 / 2 : ℝ))
  have hphiContinuous : Continuous kernel.phi := hC2.continuous
  have hradial := kernel_radial_barrier_of_unit_boundary kernel hp.le
    hconvPhi hphi0 hboundary
  have hex : ∀ z : Point d, ∃ v : Point d,
      IsInfimalMinimizer kernel chi ell z v ∧ lpNorm p v < chi := by
    intro z
    exact exists_infimal_minimizer_of_radial_kernel kernel hchi ell z hp.le
      hell.2 hphiContinuous hphi0 hradial
  obtain ⟨v, hv, hvNorm⟩ := hex x
  let y := x + v
  have hy : y ≠ 0 := by
    intro hy0
    have hvx : v = -x := by
      dsimp [y] at hy0
      funext i
      have hi := congrFun hy0 i
      simp only [Pi.add_apply, Pi.zero_apply, Pi.neg_apply] at hi ⊢
      linarith
    have hnormvx : lpNorm p v = lpNorm p x := by
      rw [hvx]
      exact O3.lpNorm_neg p x
    linarith
  let g : Point d := -kernel.gradPhi ((1 / chi) • v)
  have hellSupport : ∀ z : Point d,
      lpNorm p y + O3.pairing g (z - y) ≤ lpNorm p z := by
    intro z
    have hs := minimizer_supporting_inequality kernel hchi ell hell.1 hgradPhi hv z
    change ell y + O3.pairing g (z - y) ≤ ell z at hs
    dsimp [ell] at hs
    linarith
  have hgNorm := lpNorm_supporting_vector_dual_norm_eq_one hp hy hellSupport
  have hlocalSupport : ∀ z : Point d,
      localSmoothingValue kernel chi ell x + O3.pairing g (z - x) ≤
        localSmoothingValue kernel chi ell z := by
    intro z
    exact localSmoothingValue_supporting_of_minimizers kernel hchi ell hell.1
      hconvPhi hgradPhi hv (hex z).choose_spec.1
  have hsmoothSupport : ∀ z : Point d,
      (kernel.smooth chi ell).value x + O3.pairing g (z - x) ≤
        (kernel.smooth chi ell).value z := by
    intro z
    simpa [hvalue chi hchi ell hell.1 hell.2 x,
      hvalue chi hchi ell hell.1 hell.2 z] using hlocalSupport z
  have hgeq : g = (kernel.smooth chi ell).gradient x :=
    supporting_vector_eq_coordinate_gradient (kernel.smooth chi ell).value
      (kernel.smooth chi ell).gradient x g
      (hsmooth chi hchi ell hell.1 hell.2).1 hsmoothSupport
  change lpNorm (conjugateExponent p) ((kernel.smooth chi ell).gradient x) = 1
  rw [← hgeq]
  exact hgNorm
end V7.Stage5AboveTwoLowerS5A2Envelope
