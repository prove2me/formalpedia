-- Prove2me | solution 1 for FiniteEnergyPlane.exists_contDiffOn_det_ne_zero_closedBall_diff
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T06:48:50.679592+00:00
-- url     : https://prove2.me/submissions/cbc558d8-b69e-4183-a997-bdb87b8a71cc

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Definitions.hex_10.hex_9f.Def_FiniteEnergyPlane_Winding
import Theorems.hex_1e.hex_62.Thm_FiniteEnergyPlane_exists_contDiff_comp_ccwLoop_eq
import Theorems.hex_84.hex_4e.Thm_FiniteEnergyPlane_exists_hasLoopWind
import Theorems.hex_fe.hex_2a.Thm_FiniteEnergyPlane_exists_contDiff_periodic_log
import Mathlib



namespace FiniteEnergyPlane

open Metric Set Filter Topology
open scoped ContDiff Real ComplexConjugate

namespace TUBT

/-- A common radius for finitely many local conditions at the points of `Γ`. -/
lemma exists_common_radius (Γ : Finset ℂ) (P : ℂ → ℝ → Prop)
    (hmono : ∀ w r r', 0 < r' → r' ≤ r → P w r → P w r') (h : ∀ w ∈ Γ, ∃ r > 0, P w r) :
    ∃ r > 0, ∀ w ∈ Γ, P w r := by
  classical
  induction Γ using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a s ha ih =>
    obtain ⟨r, hr, hrP⟩ := ih fun w hw => h w (Finset.mem_insert_of_mem hw)
    obtain ⟨r', hr', hrP'⟩ := h a (Finset.mem_insert_self _ _)
    refine ⟨min r r', lt_min hr hr', fun w hw => ?_⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact hmono _ _ _ (lt_min hr hr') (min_le_right _ _) hrP'
    · exact hmono _ _ _ (lt_min hr hr') (min_le_left _ _) (hrP w hw)

/-- The unit phase `(z - w)/|z - w|`. -/
noncomputable def ph (w z : ℂ) : ℂ := (z - w) / (‖z - w‖ : ℂ)

lemma ph_ne_zero {w z : ℂ} (h : z ≠ w) : ph w z ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 h) (by simpa using sub_ne_zero.2 h)

lemma contDiffAt_cdiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℂ} {z : X}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (h0 : g z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => f z / g z) z := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h0)

lemma contDiffAt_ph {w z : ℂ} (h : z ≠ w) : ContDiffAt ℝ ∞ (ph w) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => z - w) z := contDiffAt_id.sub contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => ((‖z - w‖ : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z (h1.norm ℝ (sub_ne_zero.2 h))
  exact contDiffAt_cdiv h1 h2 (by simpa using sub_ne_zero.2 h)

lemma contDiffAt_zpow' {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) (h0 : f z ≠ 0) (k : ℤ) :
    ContDiffAt ℝ ∞ (fun z => f z ^ k) z := by
  rcases k with n | n
  · simpa using hf.pow n
  · have : (fun z => f z ^ (Int.negSucc n)) = fun z => (f z ^ (n + 1))⁻¹ :=
      funext fun z => zpow_negSucc _ _
    rw [this]
    exact (hf.pow (n + 1)).inv (pow_ne_zero _ h0)

end TUBT

open TUBT

theorem exists_contDiffOn_det_ne_zero_closedBall_diff_aux (Γ : Finset ℂ)
    (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (hne : Γ.Nonempty) (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1 \ (Γ : Set ℂ)))
    (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), τ z ≠ 0)
    (hend : ∀ w ∈ Γ, ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r → 0 < ((z - w) * (τ z).1).re)
    (v : ℝ → ℂ × ℂ) (hv : ContDiff ℝ ∞ v) (hvp : Function.Periodic v 1)
    (hdet : ∀ t : ℝ, (τ (ccwLoop 1 t)).1 * (v t).2 - (τ (ccwLoop 1 t)).2 * (v t).1 ≠ 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1 \ (Γ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      (∀ t : ℝ, ν (ccwLoop 1 t) = v t) ∧
      ∀ w ∈ Γ, ∃ (m : ℤ) (g : ℂ → ℂ) (r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g (ball w r) ∧ g w ≠ 0 ∧
        ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
          ν z = (0, g z * ((z - w) / (‖z - w‖ : ℂ)) ^ m) := by
  classical
  -- the circle
  have hccw : ∀ t, ccwLoop 1 t = Complex.exp (((2 * π * t : ℝ) : ℂ) * Complex.I) := fun t => by
    simp only [ccwLoop, Complex.ofReal_one, one_mul]
  have hccn : ∀ t, ‖ccwLoop 1 t‖ = 1 := fun t => by rw [hccw, Complex.norm_exp_ofReal_mul_I]
  have hccs : ContDiff ℝ ∞ (ccwLoop 1) := by
    have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    unfold ccwLoop; fun_prop
  have hccp : Function.Periodic (ccwLoop 1) 1 := fun t => by
    rw [hccw, hccw, show (((2 * π * (t + 1) : ℝ)) : ℂ) * Complex.I =
      ((2 * π * t : ℝ) : ℂ) * Complex.I + 2 * π * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hccΓ : ∀ t, ccwLoop 1 t ∉ (Γ : Set ℂ) := fun t h => by
    have := hΓ h; rw [mem_ball_zero_iff, hccn] at this; exact lt_irrefl _ this
  have hccD : ∀ t, ccwLoop 1 t ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) := fun t =>
    ⟨by rw [mem_closedBall_zero_iff, hccn], hccΓ t⟩
  -- a common radius
  obtain ⟨R, hR, hRP⟩ := exists_common_radius Γ (fun w r => ball w r ⊆ ball 0 1 ∧
      (∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r → 0 < ((z - w) * (τ z).1).re) ∧
      ∀ w' ∈ Γ, w' ≠ w → 2 * r ≤ dist w w')
    (fun w r r' hr' hle h => ⟨(ball_subset_ball hle).trans h.1,
      fun z h0 hz => h.2.1 z h0 (hz.trans_le hle), fun w' hw' hn =>
        (by linarith : 2 * r' ≤ 2 * r).trans (h.2.2 w' hw' hn)⟩) (fun w hw => by
      obtain ⟨r₁, hr₁, h₁⟩ := Metric.isOpen_ball.mem_nhds (hΓ hw) |> Metric.mem_nhds_iff.1
      obtain ⟨r₂, hr₂, h₂⟩ := hend w hw
      have hfin : ((Γ.erase w : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 w :=
        (Γ.erase w).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
      obtain ⟨r₃, hr₃, h₃⟩ := Metric.mem_nhds_iff.1 hfin
      refine ⟨min r₁ (min r₂ (r₃ / 2)), by positivity,
        (ball_subset_ball (min_le_left _ _)).trans h₁, fun z h0 hz => h₂ z h0 (hz.trans_le
          ((min_le_right _ _).trans (min_le_left _ _))), fun w' hw' hn => ?_⟩
      have h4 : min r₁ (min r₂ (r₃ / 2)) ≤ r₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
      by_contra hlt
      push_neg at hlt
      exact h₃ (show w' ∈ ball w r₃ by rw [mem_ball, dist_comm]; linarith)
        (by simp [hn, hw']))
  -- cutoffs
  let B : ℂ → ContDiffBump (0 : ℂ) := fun _ => ⟨R / 2, R, by positivity, by linarith⟩
  let β : ℂ → ℂ → ℝ := fun w z => B w (z - w)
  have hβs : ∀ w, ContDiff ℝ ∞ (β w) := fun w => (B w).contDiff.comp (contDiff_id.sub contDiff_const)
  have hβ0 : ∀ w z, 0 ≤ β w z := fun w z => (B w).nonneg
  have hβ1 : ∀ w z, ‖z - w‖ < R / 2 → β w z = 1 := fun w z h =>
    (B w).one_of_mem_closedBall (by simpa [B] using h.le)
  have hβle : ∀ w z, β w z ≤ 1 := fun w z => (B w).le_one
  have hβz : ∀ w z, R ≤ ‖z - w‖ → β w z = 0 := fun w z h =>
    (B w).zero_of_le_dist (by simpa [B] using h)
  -- near a given puncture the other cutoffs vanish
  have hβo : ∀ w ∈ Γ, ∀ w' ∈ Γ, w' ≠ w → ∀ z, ‖z - w‖ < R → β w' z = 0 := by
    intro w hw w' hw' hn z hz
    refine hβz w' z ?_
    have h1 := (hRP w hw).2.2 w' hw' hn
    have h2 : dist w w' ≤ ‖z - w‖ + ‖z - w'‖ := by
      rw [dist_eq_norm, show w - w' = (z - w') - (z - w) by ring]
      linarith [norm_sub_le (z - w') (z - w)]
    linarith
  let χ : ℂ → ℝ := fun z => ∑ w ∈ Γ, β w z
  have hχs : ContDiff ℝ ∞ χ := ContDiff.sum fun w _ => hβs w
  have hχe : ∀ w ∈ Γ, ∀ z, ‖z - w‖ < R → χ z = β w z := fun w hw z hz =>
    Finset.sum_eq_single_of_mem w hw fun w' hw' hn => hβo w hw w' hw' hn z hz
  have hχf : ∀ z, (∀ w ∈ Γ, R ≤ ‖z - w‖) → χ z = 0 := fun z h =>
    Finset.sum_eq_zero fun w hw => hβz w z (h w hw)
  have hχc : ∀ t, χ (ccwLoop 1 t) = 0 := fun t => hχf _ fun w hw => by
    by_contra hlt
    push_neg at hlt
    have := (hRP w hw).1 (show ccwLoop 1 t ∈ ball w R by rwa [mem_ball, dist_eq_norm])
    rw [mem_ball_zero_iff, hccn] at this; exact lt_irrefl _ this
  -- the first complement
  let c : ℂ → ℂ := fun z => ∑ w ∈ Γ, (β w z : ℂ) * ph w z
  have hce : ∀ w ∈ Γ, ∀ z, ‖z - w‖ < R → c z = (β w z : ℂ) * ph w z := fun w hw z hz =>
    Finset.sum_eq_single_of_mem w hw fun w' hw' hn => by rw [hβo w hw w' hw' hn z hz]; simp
  have hcf : ∀ z, (∀ w ∈ Γ, R ≤ ‖z - w‖) → c z = 0 := fun z h =>
    Finset.sum_eq_zero fun w hw => by rw [hβz w z (h w hw)]; simp
  let ν₀ : ℂ → ℂ × ℂ := fun z =>
    ((1 - χ z : ℝ) * -conj (τ z).2, (1 - χ z : ℝ) * conj (τ z).1 + c z)
  set D : Set ℂ := closedBall (0 : ℂ) 1 \ (Γ : Set ℂ) with hD
  have hofR : ∀ {f : ℂ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun z => (f z : ℂ) := fun h =>
    Complex.ofRealCLM.contDiff.comp h
  have hcs : ContDiffOn ℝ ∞ c D := ContDiffOn.sum fun w hw z hz =>
    ((hofR (hβs w)).contDiffAt.mul
      (contDiffAt_ph fun h => hz.2 (by rw [h]; exact hw))).contDiffWithinAt
  have hconj : ContDiff ℝ ∞ (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
  have hν₀s : ContDiffOn ℝ ∞ ν₀ D :=
    ((hofR (contDiff_const.sub hχs)).contDiffOn.mul (hconj.comp_contDiffOn hτ.snd).neg).prodMk
      (((hofR (contDiff_const.sub hχs)).contDiffOn.mul (hconj.comp_contDiffOn hτ.fst)).add hcs)
  have hν₀det : ∀ z ∈ D, 0 < ((τ z).1 * (ν₀ z).2 - (τ z).2 * (ν₀ z).1).re := by
    intro z hz
    have hpos : 0 < Complex.normSq (τ z).1 + Complex.normSq (τ z).2 := by
      rcases (add_nonneg (Complex.normSq_nonneg (τ z).1) (Complex.normSq_nonneg (τ z).2)).lt_or_eq
        with h | h
      · exact h
      · refine absurd (Prod.ext ?_ ?_) (hτ0 z hz)
        · exact Complex.normSq_eq_zero.1 (by
            linarith [Complex.normSq_nonneg (τ z).1, Complex.normSq_nonneg (τ z).2])
        · exact Complex.normSq_eq_zero.1 (by
            linarith [Complex.normSq_nonneg (τ z).1, Complex.normSq_nonneg (τ z).2])
    have hform : ((τ z).1 * (ν₀ z).2 - (τ z).2 * (ν₀ z).1).re =
        (1 - χ z) * (Complex.normSq (τ z).1 + Complex.normSq (τ z).2) + (c z * (τ z).1).re := by
      simp only [ν₀, Complex.normSq_apply, Complex.sub_re, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hform]
    by_cases h : ∀ w ∈ Γ, R ≤ ‖z - w‖
    · rw [hχf z h, hcf z h]; simpa using hpos
    · push_neg at h
      obtain ⟨w, hw, hzw⟩ := h
      have hzn : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h => hz.2 (h ▸ hw))
      rw [hχe w hw z hzw, hce w hw z hzw]
      have h1 := (hRP w hw).2.1 z hzn hzw
      have h2 : ((β w z : ℂ) * ph w z * (τ z).1).re =
          β w z * (((z - w) * (τ z).1).re / ‖z - w‖) := by
        rw [show (β w z : ℂ) * ph w z * (τ z).1 =
          ((β w z : ℝ) : ℂ) * (((z - w) * (τ z).1) / ((‖z - w‖ : ℝ) : ℂ)) by
            simp only [ph]; ring, Complex.re_ofReal_mul, Complex.div_ofReal_re]
      rw [h2]
      rcases (hβ0 w z).lt_or_eq with hb | hb
      · have := mul_pos hb (div_pos h1 hzn)
        have := mul_nonneg (sub_nonneg.2 (hβle w z)) hpos.le
        linarith
      · rw [← hb]; simpa using hpos
  have hd0 : ∀ z ∈ D, (τ z).1 * (ν₀ z).2 - (τ z).2 * (ν₀ z).1 ≠ 0 := fun z hz h => by
    have := hν₀det z hz; rw [h] at this; simp at this
  -- the boundary loop in the frame `(τ, ν₀)`
  have hτc : ContDiff ℝ ∞ fun t => τ (ccwLoop 1 t) := hτ.comp_contDiff hccs hccD
  have hνc : ContDiff ℝ ∞ fun t => ν₀ (ccwLoop 1 t) := hν₀s.comp_contDiff hccs hccD
  let δ : ℝ → ℂ := fun t => (τ (ccwLoop 1 t)).1 * (ν₀ (ccwLoop 1 t)).2 -
    (τ (ccwLoop 1 t)).2 * (ν₀ (ccwLoop 1 t)).1
  have hδs : ContDiff ℝ ∞ δ := (hτc.fst.mul hνc.snd).sub (hτc.snd.mul hνc.fst)
  have hδ0 : ∀ t, δ t ≠ 0 := fun t => hd0 _ (hccD t)
  let α : ℝ → ℂ := fun t => ((τ (ccwLoop 1 t)).1 * (v t).2 - (τ (ccwLoop 1 t)).2 * (v t).1) / δ t
  let η : ℝ → ℂ := fun t => ((v t).1 * (ν₀ (ccwLoop 1 t)).2 - (v t).2 * (ν₀ (ccwLoop 1 t)).1) / δ t
  have hαs : ContDiff ℝ ∞ α := contDiff_iff_contDiffAt.2 fun t =>
    contDiffAt_cdiv ((hτc.fst.mul hv.snd).sub (hτc.snd.mul hv.fst)).contDiffAt hδs.contDiffAt (hδ0 t)
  have hηs : ContDiff ℝ ∞ η := contDiff_iff_contDiffAt.2 fun t =>
    contDiffAt_cdiv ((hv.fst.mul hνc.snd).sub (hv.snd.mul hνc.fst)).contDiffAt hδs.contDiffAt (hδ0 t)
  have hα0 : ∀ t, α t ≠ 0 := fun t => div_ne_zero (hdet t) (hδ0 t)
  have hαp : Function.Periodic α 1 := fun t => by simp only [α, δ, hccp t, hvp t]
  have hηp : Function.Periodic η 1 := fun t => by simp only [η, δ, hccp t, hvp t]
  have hvdec : ∀ t, v t = (α t * (ν₀ (ccwLoop 1 t)).1 + η t * (τ (ccwLoop 1 t)).1,
      α t * (ν₀ (ccwLoop 1 t)).2 + η t * (τ (ccwLoop 1 t)).2) := fun t => by
    have h := hδ0 t
    ext
    · simp only [α, η]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
      simp only [δ]; ring
    · simp only [α, η]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h]
      simp only [δ]; ring
  -- the winding number
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨k, hk⟩ := exists_hasLoopWind α hαs.continuous hαp hα0
  obtain ⟨-, -, -, θ, hθ, hθe, hθk⟩ := hk
  have hzp : ∀ (t : ℝ) (j : ℤ), ccwLoop 1 t ^ j =
      Complex.exp (((2 * π * j * t : ℝ) : ℂ) * Complex.I) := fun t j => by
    rw [hccw, ← Complex.exp_int_mul]; congr 1; push_cast; ring
  have hcc0 : ∀ t, ccwLoop 1 t ≠ 0 := fun t h => by
    have := hccn t; rw [h] at this; simp at this
  let ψ : ℝ → ℂ := fun t => α t * ccwLoop 1 t ^ (-k)
  have hψs : ContDiff ℝ ∞ ψ := by
    have : ContDiff ℝ ∞ fun t : ℝ => Complex.exp (((2 * π * (-k : ℤ) * t : ℝ) : ℂ) * Complex.I) := by
      have hr : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
      exact ((hr.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp
    refine hαs.mul ?_
    rw [show (fun t => ccwLoop 1 t ^ (-k)) = _ from funext fun t => hzp t (-k)]
    exact this
  have hψn : ∀ t, ‖ψ t‖ = ‖α t‖ := fun t => by simp [ψ, norm_zpow, hccn]
  obtain ⟨L, hLs, hLp, hLe⟩ := exists_contDiff_periodic_log ψ hψs
    (fun t => by simp only [ψ, hαp t, hccp t])
    (fun t => mul_ne_zero (hα0 t) (zpow_ne_zero _ (hcc0 t)))
    (fun t => θ t - 2 * π * k * t) (hθ.sub (by fun_prop)) (fun t => by
      rw [hψn]
      show α t * _ = _
      rw [hzp, hθe t]
      simp only [norm_mul, Complex.norm_real, norm_norm, Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring) (by linarith)
  -- the phase at `w₀` along the circle
  have hw₀n : ‖w₀‖ < 1 := by simpa using hΓ hw₀
  let q : ℝ → ℂ := fun t => 1 - w₀ * conj (ccwLoop 1 t)
  have hqre : ∀ t, 0 < (q t).re := fun t => by
    have h1 : (w₀ * conj (ccwLoop 1 t)).re ≤ ‖w₀‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj, hccn, mul_one]
    simp only [q, Complex.sub_re, Complex.one_re]; linarith
  have hq0 : ∀ t, q t ≠ 0 := fun t h => by have := hqre t; rw [h] at this; simp at this
  have hqs : ContDiff ℝ ∞ q := contDiff_const.sub (contDiff_const.mul (hconj.comp hccs))
  have hqe : ∀ t, ccwLoop 1 t - w₀ = ccwLoop 1 t * q t := fun t => by
    have : ccwLoop 1 t * conj (ccwLoop 1 t) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hccn]; simp
    simp only [q]; linear_combination w₀ * this
  let p : ℝ → ℂ := fun t => q t / (‖q t‖ : ℂ)
  have hpph : ∀ t, ph w₀ (ccwLoop 1 t) = ccwLoop 1 t * p t := fun t => by
    simp only [ph, p, hqe t, norm_mul, hccn, one_mul]; ring
  have hps : ContDiff ℝ ∞ p :=
    contDiff_iff_contDiffAt.2 fun t => contDiffAt_cdiv hqs.contDiffAt
      (Complex.ofRealCLM.contDiff.comp (hqs.norm ℝ hq0)).contDiffAt (by simpa using hq0 t)
  have hp0 : ∀ t, p t ≠ 0 := fun t => div_ne_zero (hq0 t) (by simpa using hq0 t)
  have hpsl : ∀ t, p t ∈ Complex.slitPlane := fun t => Or.inl (by
    simp only [p, Complex.div_ofReal_re]; exact div_pos (hqre t) (norm_pos_iff.2 (hq0 t)))
  let ℓ : ℝ → ℂ := fun t => L t - k * Complex.log (p t)
  have hℓs : ContDiff ℝ ∞ ℓ := by
    refine hLs.sub (contDiff_const.mul (contDiff_iff_contDiffAt.2 fun t => ?_))
    exact ((Complex.contDiffAt_log (hpsl t)).restrict_scalars ℝ).comp t hps.contDiffAt
  have hℓp : Function.Periodic ℓ 1 := fun t => by simp only [ℓ, p, q, hLp t, hccp t]
  have hℓe : ∀ t, α t = ph w₀ (ccwLoop 1 t) ^ k * Complex.exp (ℓ t) := fun t => by
    simp only [ℓ]
    rw [hpph, mul_zpow, Complex.exp_sub, hLe, Complex.exp_int_mul, Complex.exp_log (hp0 t)]
    simp only [ψ]
    have h1 := zpow_ne_zero k (hp0 t)
    have h2 := zpow_ne_zero k (hcc0 t)
    rw [zpow_neg]; field_simp
  -- extension to the disk
  obtain ⟨E₁, hE₁, hE₁e⟩ := exists_contDiff_comp_ccwLoop_eq ℓ hℓs hℓp
  obtain ⟨E₂, hE₂, hE₂e⟩ := exists_contDiff_comp_ccwLoop_eq η hηs hηp
  let a : ℂ → ℂ := fun z => Complex.exp ((1 - χ z : ℝ) * E₁ z)
  let h : ℂ → ℂ := fun z => (1 - χ z : ℝ) * E₂ z
  have has : ContDiff ℝ ∞ a := ((hofR (contDiff_const.sub hχs)).mul hE₁).cexp
  have hhs : ContDiff ℝ ∞ h := (hofR (contDiff_const.sub hχs)).mul hE₂
  let A : ℂ → ℂ := fun z => ph w₀ z ^ k * a z
  have hAs : ∀ z, z ≠ w₀ → ContDiffAt ℝ ∞ A z := fun z hz =>
    (contDiffAt_zpow' (contDiffAt_ph hz) (ph_ne_zero hz) k).mul has.contDiffAt
  have hA0 : ∀ z, z ≠ w₀ → A z ≠ 0 := fun z hz =>
    mul_ne_zero (zpow_ne_zero _ (ph_ne_zero hz)) (Complex.exp_ne_zero _)
  have hDw : ∀ z ∈ D, z ≠ w₀ := fun z hz he => hz.2 (he ▸ hw₀)
  have hAD : ContDiffOn ℝ ∞ A D := fun z hz => (hAs z (hDw z hz)).contDiffWithinAt
  refine ⟨fun z => (A z * (ν₀ z).1 + h z * (τ z).1, A z * (ν₀ z).2 + h z * (τ z).2),
    ?_, ?_, ?_, ?_⟩
  · exact ((hAD.mul hν₀s.fst).add (hhs.contDiffOn.mul hτ.fst)).prodMk
      ((hAD.mul hν₀s.snd).add (hhs.contDiffOn.mul hτ.snd))
  · intro z hz
    have : (τ z).1 * (A z * (ν₀ z).2 + h z * (τ z).2) -
        (τ z).2 * (A z * (ν₀ z).1 + h z * (τ z).1) =
        A z * ((τ z).1 * (ν₀ z).2 - (τ z).2 * (ν₀ z).1) := by ring
    simp only [this]
    exact mul_ne_zero (hA0 z (hDw z hz)) (hd0 z hz)
  · intro t
    have h1 : A (ccwLoop 1 t) = α t := by
      rw [hℓe]; simp only [A, a, hχc t, hE₁e]; simp
    have h2 : h (ccwLoop 1 t) = η t := by simp only [h, hχc t, hE₂e]; simp
    simp only [h1, h2]
    exact (hvdec t).symm
  · intro w hw
    have hnear : ∀ z, 0 < ‖z - w‖ → ‖z - w‖ < R / 2 →
        a z = 1 ∧ h z = 0 ∧ ν₀ z = (0, ph w z) := by
      intro z h0 hz
      have hzR : ‖z - w‖ < R := by linarith
      have h1 : χ z = 1 := by rw [hχe w hw z hzR, hβ1 w z hz]
      have h2 : c z = ph w z := by rw [hce w hw z hzR, hβ1 w z hz]; simp
      refine ⟨by simp [a, h1], by simp [h, h1], by simp [ν₀, h1, h2]⟩
    by_cases hww : w = w₀
    · subst hww
      refine ⟨k + 1, fun _ => 1, R / 2, by positivity, contDiffOn_const, one_ne_zero,
        fun z h0 hz => ?_⟩
      obtain ⟨h1, h2, h3⟩ := hnear z h0 hz
      have hzw : z ≠ w := fun h => by simp [h] at h0
      simp only [A, h1, h2, h3]
      ext
      · simp
      · simp only [mul_one, zero_mul, add_zero, one_mul]
        rw [zpow_add_one₀ (by simpa [ph] using ph_ne_zero hzw)]; rfl
    · refine ⟨1, fun z => ph w₀ z ^ k, min (R / 2) (dist w w₀), by
          have := dist_pos.2 hww; positivity, fun z hz => ?_,
        zpow_ne_zero _ (ph_ne_zero hww), fun z h0 hz => ?_⟩
      · have hzw : z ≠ w₀ := fun h => by
          rw [h, mem_ball, dist_comm] at hz; exact absurd (hz.trans_le (min_le_right _ _)) (lt_irrefl _)
        exact (contDiffAt_zpow' (contDiffAt_ph hzw) (ph_ne_zero hzw) k).contDiffWithinAt
      · obtain ⟨h1, h2, h3⟩ := hnear z h0 (hz.trans_le (min_le_left _ _))
        simp only [A, h1, h2, h3, zpow_one]
        ext <;> simp [ph]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (Γ : Finset ℂ)
    (hΓ : (Γ : Set ℂ) ⊆ ball 0 1) (hne : Γ.Nonempty) (τ : ℂ → ℂ × ℂ)
    (hτ : ContDiffOn ℝ ∞ τ (closedBall 0 1 \ (Γ : Set ℂ)))
    (hτ0 : ∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), τ z ≠ 0)
    (hend : ∀ w ∈ Γ, ∃ r > 0, ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r → 0 < ((z - w) * (τ z).1).re)
    (v : ℝ → ℂ × ℂ) (hv : ContDiff ℝ ∞ v) (hvp : Function.Periodic v 1)
    (hdet : ∀ t : ℝ, (τ (ccwLoop 1 t)).1 * (v t).2 - (τ (ccwLoop 1 t)).2 * (v t).1 ≠ 0) :
    ∃ ν : ℂ → ℂ × ℂ, ContDiffOn ℝ ∞ ν (closedBall 0 1 \ (Γ : Set ℂ)) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1 \ (Γ : Set ℂ), (τ z).1 * (ν z).2 - (τ z).2 * (ν z).1 ≠ 0) ∧
      (∀ t : ℝ, ν (ccwLoop 1 t) = v t) ∧
      ∀ w ∈ Γ, ∃ (m : ℤ) (g : ℂ → ℂ) (r : ℝ), 0 < r ∧ ContDiffOn ℝ ∞ g (ball w r) ∧ g w ≠ 0 ∧
        ∀ z : ℂ, 0 < ‖z - w‖ → ‖z - w‖ < r →
          ν z = (0, g z * ((z - w) / (‖z - w‖ : ℂ)) ^ m) :=
  exists_contDiffOn_det_ne_zero_closedBall_diff_aux Γ hΓ hne τ hτ hτ0 hend v hv hvp hdet
