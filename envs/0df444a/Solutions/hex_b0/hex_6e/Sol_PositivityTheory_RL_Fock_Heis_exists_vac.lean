-- Prove2me | solution 1 for PositivityTheory.RL.Fock.Heis.exists_vac
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:14:47.425308+00:00
-- url     : https://prove2.me/submissions/9d8e32da-0acb-4cb5-a8fe-551120a8a014

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_b3.hex_81.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLActs
import Definitions.hex_ed.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBoundPolyMulExp
import Definitions.hex_94.hex_1e.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFock
import Theorems.hex_25.hex_19.Thm_PositivityTheory_RL_Fock_Heis_exists_sec
import Theorems.hex_e7.hex_16.Thm_PositivityTheory_RL_Fock_Heis_lam_neg
import Theorems.hex_a7.hex_de.Thm_PositivityTheory_RL_Fock_Heis_vac_iff
import Theorems.hex_a3.hex_68.Thm_PositivityTheory_RL_Fock_exists_schwartz_cexp
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped SchwartzMap LineDeriv
open MeasureTheory Complex
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Fock
open PositivityTheory.RL.Fock.Heis
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {L : Type} [Fintype L] (H : Heis V L) [FiniteDimensional ℝ V]
variable {H}
variable (H)
theorem solution : ∃ G : 𝓢(V, ℂ), G ≠ 0 ∧ H.Vac G ∧ ∀ f, H.Vac f → ∃ z : ℂ, f = z • G := by
  obtain ⟨s, h0, h1, h2⟩ := H.exists_sec
  let B : V →L[ℝ] V →L[ℝ] ℝ := Real.pi • (LinearMap.toContinuousLinearMap H.lam).comp s
  let B' : V →L[ℝ] V →L[ℝ] ℝ := Real.pi • (LinearMap.toContinuousLinearMap (H.lam.comp (mulI L))).comp s
  have hB : ∀ x y, B x y = Real.pi * H.lam (s x) y := fun x y => rfl
  have hB' : ∀ x y, B' x y = Real.pi * H.lam (I • s x) y := fun x y => rfl
  have s1 : ∀ x y, H.lam (s x) y = H.lam (s y) x := fun x y => by
    have a := H.form (I • s y) (s x)
    have b := H.form (I • s x) (s y)
    rw [h0, map_zero, h1, sub_zero] at a b
    rw [a, b, im_sum, im_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
    ring
  have s2 : ∀ x y, H.lam (I • s x) y = H.lam (I • s y) x := fun x y => by
    have a := H.form (I • s y) (I • s x)
    have b := H.form (s y) (s x)
    rw [h1, h1] at a
    rw [h0, h0, map_zero, map_zero, sub_zero] at b
    rw [← sub_eq_zero, a, b, im_sum, im_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  obtain ⟨G, hG⟩ := exists_schwartz_cexp B B' fun x hx => by
    have hs : s x ≠ 0 := fun e => hx (by rw [← h1 x, e, smul_zero, map_zero])
    have := H.lam_neg (h0 x) hs
    rw [h1] at this
    rw [hB]
    exact mul_neg_of_pos_of_neg Real.pi_pos this
  have hq : ∀ x, ∃ q : V →L[ℝ] ℂ, HasFDerivAt (fun x => ((B x x : ℝ) : ℂ) + I * (B' x x : ℝ)) q x ∧
      ∀ y, q y = 2 * Real.pi * ((H.lam (s y) x : ℝ) + I * (H.lam (I • s y) x : ℝ)) := fun x => by
    have a := ofRealCLM.hasFDerivAt.comp x (B.hasFDerivAt.clm_apply (hasFDerivAt_id x))
    have b := ofRealCLM.hasFDerivAt.comp x (B'.hasFDerivAt.clm_apply (hasFDerivAt_id x))
    refine ⟨_, a.fun_add (b.const_mul I), fun y => ?_⟩
    simp [hB, hB', s1 x y, s2 x y]
    ring
  have hGf : (G : V → ℂ) = fun x => cexp (((B x x : ℝ) : ℂ) + I * (B' x x : ℝ)) := funext hG
  refine ⟨G, fun e => ?_, (vac_iff h0 h1 h2 G).2 fun x y => ?_, fun f hf => ?_⟩
  · have := hG 0
    rw [e] at this
    exact Complex.exp_ne_zero _ this.symm
  · obtain ⟨q, a, b⟩ := hq x
    rw [hGf, a.cexp.fderiv, ← b]
    simp [mul_comm]
  · rw [vac_iff h0 h1 h2] at hf
    have hd : ∀ x, HasFDerivAt (fun x => f x * cexp (-(((B x x : ℝ) : ℂ) + I * (B' x x : ℝ)))) (0 : V →L[ℝ] ℂ) x := fun x => by
      obtain ⟨q, a, b⟩ := hq x
      refine ((f.hasFDerivAt x).fun_mul a.fun_neg.cexp).congr_fderiv ?_
      ext y
      simp [hf, ← b]
      ring
    have hc := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (hd x).differentiableAt) (fun x => (hd x).fderiv)
    refine ⟨f 0 * cexp (-(((B 0 0 : ℝ) : ℂ) + I * (B' 0 0 : ℝ))), ?_⟩
    ext x
    rw [smul_apply, hG, ← hc x 0, smul_eq_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
