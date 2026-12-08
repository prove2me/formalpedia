-- Prove2me | solution 1 for BOLDSelect.Balance.root_asymptotics_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:41:18.139937+00:00
-- url     : https://prove2.me/submissions/d9258e64-867e-45e1-87e1-388abb6b2bc7

import Theorems.hex_64.hex_cc.Thm_BOLDSelect_Balance_gammaRate_poisson
import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma bu_psi_nonneg (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) : 0 ≤ v * Real.log (v / θ) - v + θ := by
  have h := Real.log_le_sub_one_of_pos (div_pos hθ hv)
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) ≤ v * (θ / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_psi_pos (v θ : ℝ) (hv : 0 < v) (hθ : 0 < θ) (hne : v ≠ θ) :
    0 < v * Real.log (v / θ) - v + θ := by
  have hne1 : θ / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hθ hv) hne1
  have e : Real.log (θ / v) = - Real.log (v / θ) := by rw [← Real.log_inv, inv_div]
  rw [e] at h
  have h2 : v * (-Real.log (v / θ)) < v * (θ / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (θ / v - 1) = θ - v := by field_simp
  linarith

lemma bu_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v θ : ℝ) (hθ : 0 < θ) (hv : 0 < v) :
    rateE Fam x v θ = ENNReal.ofReal (v * Real.log (v / θ) - v + θ) := by
  unfold rateE
  rw [rateI_poisson Fam hFam x v θ hθ, if_pos hv]
  exact EReal.real_coe_toENNReal _


noncomputable def pw_psi (v s : ℝ) : ℝ := v * Real.log (v / s) - v + s

lemma pw_psi_nonneg (v s : ℝ) (hv : 0 < v) (hs : 0 < s) : 0 ≤ pw_psi v s :=
  bu_psi_nonneg v s hv hs

lemma pw_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (x : Fin M) (v s : ℝ) (hs : 0 < s) (hv : 0 < v) :
    rateE Fam x v s = ENNReal.ofReal (pw_psi v s) :=
  bu_rate Fam hFam x v s hs hv


end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (z y : Fin M) (p μy : ℝ) (hp : 0 < p)
    (hμy : 0 < μy) (hne : p ≠ μy) (K : ℕ) (hK : ∀ n, N n z = K) (hθz : ∀ n, θ n z = p)
    (hN : Tendsto (fun n => N n y) atTop atTop)
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    Tendsto (fun n => root Fam (N n) (θ n) z y - θ n y) atTop (𝓝 0) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ (rateI Fam z (root Fam (N n) (θ n) z y) p).toReal := by
  -- the explicit root, eventually
  set L : ℕ → ℝ := fun n => ((K : ℝ) * Real.log p + (N n y : ℝ) * Real.log (θ n y)) /
    ((K : ℝ) + (N n y : ℝ)) with hL
  have ev1 : ∀ᶠ n in atTop, 0 < θ n y := hθy.eventually (lt_mem_nhds hμy)
  have ev2 : ∀ᶠ n in atTop, 0 < N n y := hN.eventually (eventually_gt_atTop 0)
  have hroot : ∀ᶠ n in atTop, root Fam (N n) (θ n) z y = Real.exp (L n) := by
    filter_upwards [ev1, ev2] with n h1 h2
    have hz : 0 < θ n z := by rw [hθz]; exact hp
    have hsum : 0 < N n z + N n y := by omega
    rw [(gammaRate_poisson Fam hFam (N n) (θ n) z y hz h1 hsum _ rfl).1, hK, hθz]
  -- `L n - log (θ n y) → 0`
  have hNR : Tendsto (fun n => ((K : ℝ) + (N n y : ℝ))) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_natCast_atTop_atTop.comp hN)
  have hlog : Tendsto (fun n => Real.log (θ n y)) atTop (𝓝 (Real.log μy)) := hθy.log hμy.ne'
  have hnum : Tendsto (fun n => (K : ℝ) * (Real.log p - Real.log (θ n y))) atTop
      (𝓝 ((K : ℝ) * (Real.log p - Real.log μy))) := tendsto_const_nhds.mul (tendsto_const_nhds.sub hlog)
  have hdiff : Tendsto (fun n => (K : ℝ) * (Real.log p - Real.log (θ n y)) / ((K : ℝ) + (N n y : ℝ)))
      atTop (𝓝 0) := hnum.div_atTop hNR
  have hLeq : ∀ᶠ n in atTop, L n = Real.log (θ n y) +
      (K : ℝ) * (Real.log p - Real.log (θ n y)) / ((K : ℝ) + (N n y : ℝ)) := by
    filter_upwards [ev2] with n h2
    have : (0 : ℝ) < (K : ℝ) + (N n y : ℝ) := by
      have : (0 : ℝ) < N n y := by exact_mod_cast h2
      positivity
    rw [hL]; dsimp only; field_simp; ring
  have hLt : Tendsto L atTop (𝓝 (Real.log μy)) := by
    have := hlog.add hdiff
    rw [add_zero] at this
    exact this.congr' (hLeq.mono fun n h => h.symm)
  have hU : Tendsto (fun n => Real.exp (L n)) atTop (𝓝 μy) := by
    have := hLt.rexp; rwa [Real.exp_log hμy] at this
  have hR : Tendsto (fun n => root Fam (N n) (θ n) z y) atTop (𝓝 μy) :=
    hU.congr' (hroot.mono fun n h => h.symm)
  refine ⟨?_, ?_⟩
  · have := hR.sub hθy; rwa [sub_self] at this
  · -- the rate of `z` at the root converges to `ψ(μy, p) > 0`
    have hpsi : 0 < pw_psi μy p := bu_psi_pos μy p hμy hp hne.symm
    refine ⟨pw_psi μy p / 2, by linarith, ?_⟩
    have hct : Tendsto (fun n => pw_psi (root Fam (N n) (θ n) z y) p) atTop (𝓝 (pw_psi μy p)) := by
      unfold pw_psi
      exact ((hR.mul ((hR.div_const p).log (div_ne_zero hμy.ne' hp.ne'))).sub hR).add tendsto_const_nhds
    have ev3 : ∀ᶠ n in atTop, 0 < root Fam (N n) (θ n) z y := hR.eventually (lt_mem_nhds hμy)
    have ev4 : ∀ᶠ n in atTop, pw_psi μy p / 2 < pw_psi (root Fam (N n) (θ n) z y) p :=
      hct.eventually (lt_mem_nhds (by linarith))
    filter_upwards [ev3, ev4] with n h3 h4
    rw [rateI_poisson Fam hFam z _ p hp, if_pos h3, EReal.toReal_coe]
    exact h4.le


