-- Prove2me | solution 1 for StochSQP.Vanishing.Supplement.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:37:58.651419+00:00
-- url     : https://prove2.me/submissions/99f0d5a7-0e78-4c5d-8e31-1b6cea3d40ed

import Mathlib
import Definitions.hex_d1.hex_17.Def_StochSQP_Vanishing_Supplement_Geometry
import Definitions.hex_73.hex_c9.Def_StochSQP_Vanishing_Supplement_Deterministic

open StochSQP
open StochSQP.Vanishing
open StochSQP.Vanishing.Supplement

open Filter
open scoped InnerProductSpace RealInnerProductSpace Topology
set_option maxHeartbeats 0

theorem solution
    {n m : ℕ} (P : Problem n m) (A : Params) (R : Run n m)
    (X : Set (E n)) (κH ζH : ℝ)
    (hA : A.Valid) (hP : Assumption1 P A.L A.Γ X)
    (hx : ∀ k, R.x k ∈ X) (hH : Assumption3 P R κH ζH)
    (hrun : IsRun P A R)
    (hdet : Deterministic P A R) :
    Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) ∧
    (EventualFullRank P R → Tendsto (fun k => ‖P.c (R.x k)‖) atTop (nhds 0)) := by
      classical
      rcases hA with ⟨hL, hΓ, hτ₀, hχ₀, hζ₀, hξ₀, hω, hεv, hεv1, hσ, hσ1,
        hετ, hετ1, hεχ, hεζ, hεζ1, hεξ, hεξ1, hη, hη1, hθ⟩
      rcases hP with ⟨hX, hconv, hmn, hfd, hcd, hfup, hflow, hglip, hgb, hcb, hJlip, hJb⟩
      rcases hdet with ⟨hgrad, β, hβcond, hβ⟩
      have hβpos : 0 < β := hβcond.1
      rcases hH with ⟨hκH, hζH, hH⟩
      obtain ⟨G, hG, hGbound⟩ := hgb.exists_pos_norm_le
      obtain ⟨C, hC, hCbound⟩ := hcb.exists_pos_norm_le
      obtain ⟨J, hJ, hJbound⟩ := hJb.exists_pos_norm_le
      have hg : ∀ k, ‖R.g k‖ ≤ G := fun k => by
        rw [hgrad]; exact hGbound _ ⟨R.x k, hx k, rfl⟩
      have hc : ∀ k, ‖P.c (R.x k)‖ ≤ C := fun k => hCbound _ ⟨R.x k, hx k, rfl⟩
      have hJk : ∀ k, ‖P.J (R.x k)‖ ≤ J := fun k => hJbound _ ⟨R.x k, hx k, rfl⟩
      have hJu : ∀ k, P.J (R.x k) (R.u k) = 0 := fun k => (hrun k).2.2.2.2.2.2.1
      have hd : ∀ k, R.d k = R.v k + R.u k := fun k => (hrun k).2.2.2.2.2.2.2.1
      have hvbound : ∀ k, ‖R.v k‖ ≤ A.ω * ‖P.Jt (R.x k) (P.c (R.x k))‖ :=
        fun k => (hrun k).2.2.2.1
      have horth : ∀ k, ⟪R.v k, R.u k⟫_ℝ = 0 := by
        intro k
        obtain ⟨z, hz⟩ := (hrun k).2.2.1
        rw [← hz]
        change ⟪(ContinuousLinearMap.adjoint (P.J (R.x k))) z, R.u k⟫_ℝ = 0
        rw [ContinuousLinearMap.adjoint_inner_left, hJu, inner_zero_right]
      have hdsq : ∀ k, ‖R.d k‖ ^ 2 = ‖R.v k‖ ^ 2 + ‖R.u k‖ ^ 2 := by
        intro k
        rw [hd, norm_add_sq_real, horth]
        ring
      have hucoerc : ∀ k, ζH * ‖R.u k‖ ^ 2 ≤ ⟪R.u k, R.H k (R.u k)⟫_ℝ :=
        fun k => (hH k).2.2 _ (hJu k)
      have hstation : ∀ k, ⟪R.u k, R.H k (R.u k)⟫_ℝ =
          -⟪R.u k, R.g k⟫_ℝ - ⟪R.u k, R.H k (R.v k)⟫_ℝ := by
        intro k
        have h := congrArg (fun z => ⟪R.u k, z⟫_ℝ) (hrun k).2.2.2.2.2.1
        simp only [inner_add_right, inner_neg_right, Problem.Jt,
          ContinuousLinearMap.adjoint_inner_right, hJu, inner_zero_left] at h
        linarith
      have hqbound : ∀ k, ‖P.Jt (R.x k) (P.c (R.x k))‖ ≤ J * C := by
        intro k
        calc
          _ ≤ ‖P.Jt (R.x k)‖ * ‖P.c (R.x k)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ J * C := by
            rw [Problem.Jt, ContinuousLinearMap.adjoint.norm_map]
            exact mul_le_mul (hJk k) (hc k) (norm_nonneg _) hJ.le
      have hv : ∀ k, ‖R.v k‖ ≤ A.ω * (J * C) := by
        intro k
        exact (hvbound k).trans (mul_le_mul_of_nonneg_left (hqbound k) hω.le)
      have hu : ∀ k, ‖R.u k‖ ≤ (G + κH * (A.ω * (J * C))) / ζH := by
        intro k
        have h1 := norm_inner_le_norm (𝕜 := ℝ) (R.u k) (R.g k)
        have h2 := norm_inner_le_norm (𝕜 := ℝ) (R.u k) (R.H k (R.v k))
        have h3 := (R.H k).le_opNorm (R.v k)
        have h4 : ‖R.H k (R.v k)‖ ≤ κH * (A.ω * (J * C)) :=
          h3.trans (mul_le_mul (hH k).2.1 (hv k) (norm_nonneg _) hκH.le)
        rw [Real.norm_eq_abs] at h1 h2
        have h5 := (neg_le_abs ⟪R.u k, R.g k⟫_ℝ).trans (h1.trans (mul_le_mul_of_nonneg_left (hg k) (norm_nonneg _)))
        have h6 := (neg_le_abs ⟪R.u k, R.H k (R.v k)⟫_ℝ).trans
          (h2.trans (mul_le_mul_of_nonneg_left h4 (norm_nonneg _)))
        have h7 := hucoerc k
        rw [hstation] at h7
        apply (le_div_iff₀ hζH).2
        by_cases hz : ‖R.u k‖ = 0
        · simpa [hz] using (show 0 ≤ G + κH * (A.ω * (J * C)) by positivity)
        · have hn : 0 < ‖R.u k‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
          apply le_of_mul_le_mul_left (a := ‖R.u k‖) _ hn
          linarith only [h5, h6, h7]
      let q : ℕ → ℝ := fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖
      let red : ℕ → ℝ := fun k => ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.v k)‖
      let a : ℝ := min A.ω (1 / J ^ 2)
      have ha : 0 < a := lt_min hω (by positivity)
      have haω : a ≤ A.ω := min_le_left _ _
      have haJ : a * J ^ 2 ≤ 1 := by
        have := min_le_right A.ω (1 / J ^ 2)
        exact (le_div_iff₀ (sq_pos_of_pos hJ)).mp this
      have hred : ∀ k, A.εv * a / (2 * C) * q k ^ 2 ≤ red k := by
        intro k
        let c := P.c (R.x k)
        let w := P.Jt (R.x k) c
        let z := P.J (R.x k) (-w)
        have hw : ‖w‖ = q k := rfl
        have hz : ‖z‖ ≤ J * q k := by
          calc
            ‖z‖ ≤ ‖P.J (R.x k)‖ * ‖-w‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ J * q k := by rw [norm_neg, hw]; gcongr; exact hJk k
        have hi : ⟪c, z⟫_ℝ = -(q k ^ 2) := by
          dsimp [z]
          rw [map_neg, inner_neg_right, ← ContinuousLinearMap.adjoint_inner_left]
          change -⟪w, w⟫_ℝ = -(q k ^ 2)
          rw [real_inner_self_eq_norm_sq, hw]
        have hzsq : ‖z‖ ^ 2 ≤ J ^ 2 * q k ^ 2 := by
          exact (sq_le_sq₀ (norm_nonneg z) (mul_nonneg hJ.le (norm_nonneg _))).2 hz |>.trans_eq (by ring)
        have hb : ‖c + a • z‖ ^ 2 ≤ ‖c‖ ^ 2 - a * q k ^ 2 := by
          rw [norm_add_sq_real, inner_smul_right, hi, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
          have h1 := mul_le_mul_of_nonneg_left hzsq (sq_nonneg a)
          have h2 := mul_le_mul_of_nonneg_right haJ (show 0 ≤ a * q k ^ 2 by positivity)
          linarith only [h1, h2]
        have hbn : ‖c + a • z‖ ≤ ‖c‖ := by
          nlinarith only [hb, norm_nonneg c, norm_nonneg (c + a • z), mul_nonneg ha.le (sq_nonneg (q k))]
        have hr : a / (2 * C) * q k ^ 2 ≤ ‖c‖ - ‖c + a • z‖ := by
          have hp : (‖c‖ - ‖c + a • z‖) * (‖c‖ + ‖c + a • z‖) ≤
              (‖c‖ - ‖c + a • z‖) * (2 * C) := by
            apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hbn)
            have hck : ‖c‖ ≤ C := hc k
            linarith only [hck, hbn]
          have hp' : a * q k ^ 2 ≤ (‖c‖ - ‖c + a • z‖) * (2 * C) := by
            linarith only [hb, hp]
          rw [div_mul_eq_mul_div]
          exact (div_le_iff₀ (by positivity : 0 < 2 * C)).2 hp'
        have hcauchy := (hrun k).2.2.2.2.1 a ⟨ha.le, haω⟩
        change A.εv * (‖c‖ - ‖c + a • z‖) ≤ red k at hcauchy
        have := mul_le_mul_of_nonneg_left hr hεv.le
        simpa only [mul_div_assoc, mul_assoc] using this.trans hcauchy
      have hred0 : ∀ k, 0 ≤ red k := by
        intro k
        exact le_trans (by positivity) (hred k)
      have hvred : ∀ k, (A.εv * a / (2 * C * A.ω ^ 2)) * ‖R.v k‖ ^ 2 ≤ red k := by
        intro k
        have hvk := hvbound k
        have hvk' : ‖R.v k‖ ^ 2 ≤ A.ω ^ 2 * q k ^ 2 := by
          exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hω.le (norm_nonneg _))).2 hvk |>.trans_eq (by ring)
        have h := mul_le_mul_of_nonneg_left hvk' (show 0 ≤ A.εv * a / (2 * C * A.ω ^ 2) by positivity)
        have hr := hred k
        have he : A.εv * a / (2 * C * A.ω ^ 2) * (A.ω ^ 2 * q k ^ 2) =
          A.εv * a / (2 * C) * q k ^ 2 := by field_simp
        rw [he] at h
        exact h.trans hr
      have hredD : ∀ k, red k = ‖P.c (R.x k)‖ - ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖ := by
        intro k
        simp [hd, map_add, hJu, red]
      have hred_vzero : ∀ k, red k = 0 → R.v k = 0 := by
        intro k hk
        have hr := hvred k
        rw [hk] at hr
        have hv0 : ‖R.v k‖ ^ 2 = 0 := by
          have hcoef : 0 < A.εv * a / (2 * C * A.ω ^ 2) := by positivity
          nlinarith only [hr, sq_nonneg ‖R.v k‖, hcoef]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hv0)
      have hdenred : ∀ k, 0 < ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ → 0 < red k := by
        intro k hk
        by_contra hn
        have hr : red k = 0 := le_antisymm (le_of_not_gt hn) (hred0 k)
        have hz := hred_vzero k hr
        have hs := hstation k
        rw [hz, map_zero, inner_zero_right] at hs
        have hd' : R.d k = R.u k := by simp [hd, hz]
        rw [hd', real_inner_comm (R.u k) (R.g k)] at hk
        linarith only [hs, hk]
      have hτstep : ∀ k, 0 < prev R.τ A.τ₀ k →
          0 < R.τ k ∧ R.τ k ≤ prev R.τ A.τ₀ k ∧
          R.τ k * ζH * ‖R.u k‖ ^ 2 + A.σ * red k ≤
            deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
        intro k hp
        by_cases hz : R.d k = 0
        · have ht := (hrun k).2.2.2.2.2.2.2.2.1 hz
          have hs := hdsq k
          rw [hz, norm_zero, zero_pow (by decide)] at hs
          have hu0 : R.u k = 0 := norm_eq_zero.mp (by nlinarith only [hs, sq_nonneg ‖R.v k‖, norm_nonneg (R.u k)])
          have hr : red k = 0 := by simp [hredD, hz]
          refine ⟨ht.1 ▸ hp, le_of_eq ht.1, ?_⟩
          simp [deltaL, hz, hu0, hr]
        · have ht := ((hrun k).2.2.2.2.2.2.2.2.2.1 hz).1
          let b := ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ
          have hmain : ∀ t : ℝ, 0 < t → t * b ≤ (1 - A.σ) * red k →
              t * ζH * ‖R.u k‖ ^ 2 + A.σ * red k ≤
              deltaL P (R.x k) t (R.g k) (R.d k) := by
            intro t ht hb
            have hc := mul_le_mul_of_nonneg_left (hucoerc k) ht.le
            rw [deltaL]
            have hr := hredD k
            dsimp [b] at hb
            linarith only [hc, hb, hr]
          by_cases hb : b ≤ 0
          · have he := ht.1 hb
            refine ⟨he ▸ hp, le_of_eq he, hmain _ (he ▸ hp) ?_⟩
            exact le_trans (mul_nonpos_of_nonneg_of_nonpos (he ▸ hp.le) hb)
              (mul_nonneg (sub_nonneg.mpr hσ1.le) (hred0 k))
          · have hb' : 0 < b := lt_of_not_ge hb
            have hr := hdenred k hb'
            let t := (1 - A.σ) * red k / b
            have htpos : 0 < t := by dsimp [t]; positivity
            have htr := ht.2 hb'
            rw [← hredD] at htr
            change (prev R.τ A.τ₀ k ≤ t → R.τ k = prev R.τ A.τ₀ k) ∧
              (t < prev R.τ A.τ₀ k → R.τ k = min ((1 - A.ετ) * prev R.τ A.τ₀ k) t) at htr
            have hτ : 0 < R.τ k ∧ R.τ k ≤ prev R.τ A.τ₀ k ∧ R.τ k ≤ t := by
              by_cases hpt : prev R.τ A.τ₀ k ≤ t
              · rw [htr.1 hpt]; exact ⟨hp, le_rfl, hpt⟩
              · rw [htr.2 (lt_of_not_ge hpt)]
                refine ⟨lt_min (mul_pos (sub_pos.mpr hετ1) hp) htpos, ?_, min_le_right _ _⟩
                exact (min_le_left _ _).trans (by nlinarith only [hετ, hp])
            refine ⟨hτ.1, hτ.2.1, hmain _ hτ.1 ?_⟩
            exact (le_div_iff₀ hb').mp hτ.2.2
      have hτ : ∀ k, 0 < R.τ k ∧ R.τ k ≤ A.τ₀ := by
        intro k
        induction k with
        | zero => exact ⟨(hτstep 0 hτ₀).1, (hτstep 0 hτ₀).2.1⟩
        | succ k ih =>
          have h := hτstep (k + 1) ih.1
          exact ⟨h.1, h.2.1.trans ih.2⟩
      have hτprev : ∀ k, 0 < prev R.τ A.τ₀ k := by
        intro k; cases k with
        | zero => exact hτ₀
        | succ k => exact (hτ k).1
      have hδ : ∀ k, R.τ k * ζH * ‖R.u k‖ ^ 2 + A.σ * red k ≤
          deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := fun k => (hτstep k (hτprev k)).2.2
      have hδ0 : ∀ k, 0 ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
        intro k
        exact le_trans (add_nonneg (mul_nonneg (mul_nonneg (hτ k).1.le hζH.le) (sq_nonneg _)) (mul_nonneg hσ.le (hred0 k))) (hδ k)
      have hbil : ∀ k (z w : E n), |⟪z, R.H k w⟫_ℝ| ≤ κH * ‖z‖ * ‖w‖ := by
        intro k z w
        calc
          _ ≤ ‖z‖ * ‖R.H k w‖ := abs_real_inner_le_norm z (R.H k w)
          _ ≤ ‖z‖ * (κH * ‖w‖) := mul_le_mul_of_nonneg_left
            ((R.H k).le_opNorm w |>.trans (mul_le_mul_of_nonneg_right (hH k).2.1 (norm_nonneg w))) (norm_nonneg z)
          _ = _ := by ring
      have hquadratic : ∀ k, ζH ^ 2 * ‖R.u k‖ ^ 2 ≤
          2 * ζH * ⟪R.d k, R.H k (R.d k)⟫_ℝ +
            (2 * ζH * κH + 4 * κH ^ 2) * ‖R.v k‖ ^ 2 := by
        intro k
        have hdH : ⟪R.d k, R.H k (R.d k)⟫_ℝ =
            ⟪R.v k, R.H k (R.v k)⟫_ℝ + ⟪R.v k, R.H k (R.u k)⟫_ℝ +
            ⟪R.u k, R.H k (R.v k)⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ := by
          rw [hd]; simp only [map_add, inner_add_left, inner_add_right]; ring
        have h1 := neg_le_abs ⟪R.v k, R.H k (R.v k)⟫_ℝ |>.trans (hbil k (R.v k) (R.v k))
        have h2 := neg_le_abs ⟪R.v k, R.H k (R.u k)⟫_ℝ |>.trans (hbil k (R.v k) (R.u k))
        have h3 := neg_le_abs ⟪R.u k, R.H k (R.v k)⟫_ℝ |>.trans (hbil k (R.u k) (R.v k))
        have h4 : ζH * ‖R.u k‖ ^ 2 ≤ ⟪R.d k, R.H k (R.d k)⟫_ℝ +
            κH * ‖R.v k‖ ^ 2 + 2 * κH * ‖R.v k‖ * ‖R.u k‖ := by
          linarith only [hucoerc k, hdH, h1, h2, h3]
        have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * ζH by positivity)
        linarith only [h5, sq_nonneg (ζH * ‖R.u k‖ - 2 * κH * ‖R.v k‖)]
      let T : ℝ := (8 * ζH * κH + 16 * κH ^ 2) / ζH ^ 2 + 1
      have hT : 0 < T := by dsimp [T]; positivity
      have hforbid : ∀ k, T ≤ prev R.χ A.χ₀ k → prev R.ζ A.ζ₀ k ≤ ζH / 2 → ¬ Cond15 A R k := by
        intro k hχ hζ ⟨htang, hneg⟩
        have h1 := mul_le_mul_of_nonneg_right hχ (sq_nonneg ‖R.v k‖)
        have h2 := mul_le_mul_of_nonneg_right hζ (sq_nonneg ‖R.u k‖)
        have h3 : ζH ^ 2 * T = 8 * ζH * κH + 16 * κH ^ 2 + ζH ^ 2 := by
          dsimp [T]; field_simp <;> ring
        have h4 := mul_le_mul_of_nonneg_left (h1.trans htang) (sq_nonneg ζH)
        have h5 := mul_lt_mul_of_pos_left hneg (show 0 < 4 * ζH by positivity)
        have h6 := mul_le_mul_of_nonneg_left h2 hζH.le
        have h7 := hquadratic k
        rw [← mul_assoc, h3] at h4
        linarith only [h4, h5, h6, h7, mul_nonneg (sq_nonneg ζH) (sq_nonneg ‖R.u k‖),
          mul_nonneg (sq_nonneg ζH) (sq_nonneg ‖R.v k‖)]
      let upd : ℕ → Prop := fun k => R.d k ≠ 0 ∧ Cond15 A R k
      let cnt : ℕ → ℕ := Nat.rec 0 (fun k t => if upd k then t + 1 else t)
      have hcnt : ∀ k, cnt (k + 1) = if upd k then cnt k + 1 else cnt k := fun k => rfl
      have hscalar : ∀ k,
          R.χ k = prev R.χ A.χ₀ k * (if upd k then 1 + A.εχ else 1) ∧
          R.ζ k = prev R.ζ A.ζ₀ k * (if upd k then 1 - A.εζ else 1) := by
        intro k
        by_cases hd0 : R.d k = 0
        · have h := (hrun k).2.2.2.2.2.2.2.2.1 hd0
          simp [upd, hd0, h.2.1, h.2.2.1]
        · have h := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).2.1
          by_cases h15 : Cond15 A R k
          · simpa [upd, hd0, h15, mul_comm] using h.1 h15
          · simpa [upd, hd0, h15] using h.2 h15
      have hform : ∀ k,
          prev R.χ A.χ₀ k = A.χ₀ * (1 + A.εχ) ^ cnt k ∧
          prev R.ζ A.ζ₀ k = A.ζ₀ * (1 - A.εζ) ^ cnt k := by
        intro k
        induction k with
        | zero => simp [prev, cnt]
        | succ k ih =>
          change R.χ k = _ ∧ R.ζ k = _
          rw [(hscalar k).1, (hscalar k).2, ih.1, ih.2, hcnt]
          split_ifs <;> simp [pow_succ, mul_assoc]
      have hpowχ : Tendsto (fun l : ℕ => A.χ₀ * (1 + A.εχ) ^ l) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt (by linarith)).const_mul_atTop hχ₀
      have hpowζ : Tendsto (fun l : ℕ => A.ζ₀ * (1 - A.εζ) ^ l) atTop (nhds 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - A.εζ)
          (by linarith : 1 - A.εζ < 1)).const_mul A.ζ₀
      obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ l ≥ N,
          T ≤ A.χ₀ * (1 + A.εχ) ^ l ∧ A.ζ₀ * (1 - A.εζ) ^ l ≤ ζH / 2 := by
        exact eventually_atTop.mp ((hpowχ.eventually (eventually_ge_atTop T)).and
          (hpowζ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ζH / 2))))
      have hcntbound : ∀ k, cnt k ≤ N := by
        intro k
        induction k with
        | zero => simp [cnt]
        | succ k ih =>
          rw [hcnt]
          split_ifs with hup
          · have hk : cnt k < N := by
              apply lt_of_not_ge
              intro hn
              have hbig := hN (cnt k) (by omega)
              exact hforbid k ((hform k).1 ▸ hbig.1) ((hform k).2 ▸ hbig.2) hup.2
            omega
          · exact ih
      let χmax : ℝ := A.χ₀ * (1 + A.εχ) ^ N
      have hχmax : 0 < χmax := by dsimp [χmax]; positivity
      have hχbound : ∀ k, R.χ k ≤ χmax := by
        intro k
        have hf := (hform (k + 1)).1
        change R.χ k = _ at hf
        rw [hf]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (hcntbound (k + 1))) hχ₀.le
      let B : ℝ := A.εv * a / (2 * C * A.ω ^ 2)
      have hB : 0 < B := by dsimp [B]; positivity
      let b : ℝ := min ζH (A.σ * B / A.τ₀)
      have hb : 0 < b := lt_min hζH (by positivity)
      have hδτ : ∀ k, R.τ k * b * ‖R.d k‖ ^ 2 ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
        intro k
        have h1 : R.τ k * b ≤ R.τ k * ζH := mul_le_mul_of_nonneg_left (min_le_left _ _) (hτ k).1.le
        have h2 : R.τ k * b ≤ A.σ * B := calc
          R.τ k * b ≤ A.τ₀ * b := mul_le_mul_of_nonneg_right (hτ k).2 hb.le
          _ ≤ A.σ * B := by
            have := (le_div_iff₀ hτ₀).mp (min_le_right ζH (A.σ * B / A.τ₀))
            simpa [mul_comm] using this
        have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖R.u k‖)
        have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖R.v k‖)
        have h5 := mul_le_mul_of_nonneg_left (hvred k) hσ.le
        rw [hdsq]
        change A.σ * (B * ‖R.v k‖ ^ 2) ≤ A.σ * red k at h5
        linarith only [h3, h4, h5, hδ k]
      let bn : ℝ := A.σ * B / (1 + χmax)
      have hbn : 0 < bn := by dsimp [bn]; positivity
      let ell : ℝ := min b bn
      have hell : 0 < ell := lt_min hb hbn
      have htrial : ∀ k, R.d k ≠ 0 → ell ≤ xiTrial P R k := by
        intro k hd0
        have hn : 0 < ‖R.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
        dsimp [xiTrial]
        split_ifs with htang
        · apply (le_div_iff₀ (mul_pos (hτ k).1 hn)).2
          have h := mul_le_mul_of_nonneg_right (min_le_left b bn) (mul_nonneg (hτ k).1.le hn.le)
          linarith only [h, hδτ k]
        · apply (le_div_iff₀ hn).2
          have ht : ‖R.u k‖ ^ 2 ≤ χmax * ‖R.v k‖ ^ 2 :=
            (le_of_lt (lt_of_not_ge htang)).trans (mul_le_mul_of_nonneg_right (hχbound k) (sq_nonneg _))
          have h1 : ‖R.d k‖ ^ 2 ≤ (1 + χmax) * ‖R.v k‖ ^ 2 := by
            rw [hdsq]; linarith only [ht]
          have h2 := mul_le_mul_of_nonneg_left h1 hbn.le
          have h3 : bn * (1 + χmax) = A.σ * B := by dsimp [bn]; field_simp
          have h4 := mul_le_mul_of_nonneg_right (min_le_right b bn) hn.le
          have h5 := mul_le_mul_of_nonneg_left (hvred k) hσ.le
          have h6 : 0 ≤ R.τ k * ζH * ‖R.u k‖ ^ 2 := by have := (hτ k).1; positivity
          rw [← mul_assoc, h3] at h2
          linarith only [h2, h4, h5, h6, hδ k]
      let ξmin : ℝ := min A.ξ₀ ((1 - A.εξ) * ell)
      have hξmin : 0 < ξmin := lt_min hξ₀ (mul_pos (sub_pos.mpr hεξ1) hell)
      have hξstep : ∀ k, ξmin ≤ prev R.ξ A.ξ₀ k → prev R.ξ A.ξ₀ k ≤ A.ξ₀ →
          ξmin ≤ R.ξ k ∧ R.ξ k ≤ prev R.ξ A.ξ₀ k ∧
          (R.d k ≠ 0 → R.ξ k ≤ xiTrial P R k) := by
        intro k hlo hhi
        by_cases hd0 : R.d k = 0
        · have he := ((hrun k).2.2.2.2.2.2.2.2.1 hd0).2.2.2.1
          exact ⟨he ▸ hlo, le_of_eq he, fun hn => (hn hd0).elim⟩
        · have hr := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).2.2.1
          by_cases hle : prev R.ξ A.ξ₀ k ≤ xiTrial P R k
          · rw [hr.1 hle]; exact ⟨hlo, le_rfl, fun _ => hle⟩
          · have hlt := lt_of_not_ge hle
            rw [hr.2 hlt]
            have hlow : ξmin ≤ (1 - A.εξ) * prev R.ξ A.ξ₀ k :=
              (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ((htrial k hd0).trans hlt.le) (sub_nonneg.mpr hεξ1.le))
            have hlow' : ξmin ≤ xiTrial P R k := calc
              ξmin ≤ (1 - A.εξ) * ell := min_le_right _ _
              _ ≤ ell := by nlinarith only [hεξ, hell]
              _ ≤ _ := htrial k hd0
            refine ⟨le_min hlow hlow', ?_, fun _ => min_le_right _ _⟩
            exact (min_le_left _ _).trans (by have hp := hξmin.trans_le hlo; nlinarith only [hεξ, hp])
      have hξ : ∀ k, ξmin ≤ R.ξ k ∧ R.ξ k ≤ A.ξ₀ := by
        intro k
        induction k with
        | zero =>
          have h := hξstep 0 (min_le_left _ _) le_rfl
          exact ⟨h.1, h.2.1⟩
        | succ k ih =>
          have h := hξstep (k + 1) ih.1 ih.2
          exact ⟨h.1, h.2.1.trans ih.2⟩
      have hξtrial : ∀ k, R.d k ≠ 0 → R.ξ k ≤ xiTrial P R k := by
        intro k
        cases k with
        | zero => exact (hξstep 0 (min_le_left _ _) le_rfl).2.2
        | succ k => exact (hξstep (k + 1) (hξ k).1 (hξ k).2).2.2
      have hdenom : ∀ k, 0 < R.τ k * A.L + A.Γ := by
        intro k; have := (hτ k).1; positivity
      have hlo : ∀ k, 0 < projLo A R k ∧ projLo A R k ≤ 1 := by
        intro k
        have hξp : 0 < R.ξ k := hξmin.trans_le (hξ k).1
        have hnum : 0 < 2 * (1 - A.η) * β := by have := hβcond.1; positivity
        have hnum' : 2 * (1 - A.η) * β * A.ξ₀ * max A.τ₀ 1 ≤ A.Γ :=
          by simpa using (div_le_iff₀ hΓ).mp hβcond.2.2.2
        have hden : A.Γ ≤ R.τ k * A.L + A.Γ := by have := (hτ k).1; linarith only [mul_nonneg (hτ k).1.le hL.le]
        dsimp [projLo]
        rw [hβ]
        split_ifs with hdom
        · refine ⟨div_pos (by have := (hτ k).1; positivity) (hdenom k), ?_⟩
          apply (div_le_one (hdenom k)).2
          have hprod : R.ξ k * R.τ k ≤ A.ξ₀ * max A.τ₀ 1 :=
            mul_le_mul (hξ k).2 ((hτ k).2.trans (le_max_left _ _)) (hτ k).1.le hξ₀.le
          have h := mul_le_mul_of_nonneg_left hprod hnum.le
          linarith only [h, hnum', hden]
        · refine ⟨div_pos (by positivity) (hdenom k), ?_⟩
          apply (div_le_one (hdenom k)).2
          have hprod : R.ξ k ≤ A.ξ₀ * max A.τ₀ 1 := calc
            _ ≤ A.ξ₀ := (hξ k).2
            _ ≤ _ := le_mul_of_one_le_right hξ₀.le (le_max_right _ _)
          have h := mul_le_mul_of_nonneg_left hprod hnum.le
          linarith only [h, hnum', hden]
      have hα : ∀ k, 0 < R.α k ∧ R.α k ≤ 1 ∧
          (R.d k ≠ 0 → R.α k ≤ alphaSuff P A R k ∧ projLo A R k ≤ R.α k) := by
        intro k
        by_cases hd0 : R.d k = 0
        · rw [((hrun k).2.2.2.2.2.2.2.2.1 hd0).2.2.2.2]
          exact ⟨zero_lt_one, le_rfl, fun hn => (hn hd0).elim⟩
        · have hαrule := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).2.2.2
          have hn : 0 < ‖R.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
          have hlow : projLo A R k ≤ alphaSuff P A R k := by
            apply le_min _ (hlo k).2
            have htrial' := hξtrial k hd0
            have hfac : 0 < 2 * (1 - A.η) * R.β k := by have := (hrun k).1.1; positivity
            dsimp [xiTrial] at htrial'
            dsimp [projLo]
            split_ifs with hdom
            · rw [if_pos hdom] at htrial'
              have h1 := (le_div_iff₀ (mul_pos (hτ k).1 hn)).mp htrial'
              have h2 := mul_le_mul_of_nonneg_left h1 hfac.le
              apply (div_le_div_iff₀ (hdenom k) (mul_pos (hdenom k) hn)).2
              linarith only [mul_le_mul_of_nonneg_right h2 (hdenom k).le]
            · rw [if_neg hdom] at htrial'
              have h1 := (le_div_iff₀ hn).mp htrial'
              have h2 := mul_le_mul_of_nonneg_left h1 hfac.le
              apply (div_le_div_iff₀ (hdenom k) (mul_pos (hdenom k) hn)).2
              linarith only [mul_le_mul_of_nonneg_right h2 (hdenom k).le]
          have hhi : projLo A R k ≤ projHi A R k := by dsimp [projHi]; linarith only [mul_nonneg hθ (sq_nonneg (R.β k))]
          have he : R.α k = min (alphaSuff P A R k) (projHi A R k) := by
            rw [hαrule, proj, max_eq_right (le_min hlow hhi)]
          rw [he]
          have hlow' := le_min hlow hhi
          exact ⟨(hlo k).1.trans_le hlow', (min_le_left _ _).trans (min_le_right _ _),
            fun _ => ⟨min_le_left _ _, hlow'⟩⟩
      have htaylor : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
          (f : E n → F) (D : E n → E n →L[ℝ] F) (L : ℝ), 0 ≤ L →
          (∀ x ∈ X, HasFDerivAt f (D x) x) →
          (∀ x ∈ X, ∀ y ∈ X, ‖D x - D y‖ ≤ L * ‖x - y‖) →
          ∀ x ∈ X, ∀ y ∈ X, ‖f y - f x - D x (y - x)‖ ≤ L / 2 * ‖y - x‖ ^ 2 := by
        intro F _ _ f D L hL' hf hD x hxx y hyy
        let v := y - x
        let p : ℝ → E n := fun t => x + t • v
        let e : ℝ → F := fun t => f (p t) - f x - t • D x v
        have hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, p t ∈ X :=
          fun t ht => hconv.add_smul_sub_mem hxx hyy ht
        have hp' : ∀ t : ℝ, HasDerivAt p v t := by
          intro t
          simpa [p] using ((hasDerivAt_id t).smul_const v).const_add x
        have he' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
            HasDerivAt e ((D (p t) - D x) v) t := by
          intro t ht
          have hcomp := (hf (p t) (hp t ht)).comp_hasDerivAt t (hp' t)
          convert! (hcomp.sub_const (f x)).sub ((hasDerivAt_id t).smul_const (D x v)) using 1 <;>
            simp [sub_apply]
        have hecont : ContinuousOn e (Set.Icc (0 : ℝ) 1) :=
          fun t ht => (he' t ht).continuousAt.continuousWithinAt
        have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
            ‖(D (p t) - D x) v‖ ≤ L * ‖v‖ ^ 2 * t := by
          intro t ht
          have h1 := hD (p t) (hp t ⟨ht.1, ht.2.le⟩) x hxx
          have hnorm : ‖p t - x‖ = t * ‖v‖ := by
            simp [p, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
          rw [hnorm] at h1
          calc
            _ ≤ ‖D (p t) - D x‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ (L * (t * ‖v‖)) * ‖v‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
            _ = _ := by ring
        have hB' : ∀ t : ℝ, HasDerivAt (fun s : ℝ => L / 2 * ‖v‖ ^ 2 * s ^ 2)
            (L * ‖v‖ ^ 2 * t) t := by
          intro t
          convert! ((hasDerivAt_id t).pow 2).const_mul (L / 2 * ‖v‖ ^ 2) using 1 <;> simp <;> ring
        have he0 : ‖e 0‖ ≤ L / 2 * ‖v‖ ^ 2 * 0 ^ 2 := by simp [e, p]
        have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary hecont
          (fun t ht => (he' t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) he0 hB' hbound (x := 1) ⟨zero_le_one, le_rfl⟩
        simpa [e, p, v] using h
      have hdf : ∀ x ∈ X, HasFDerivAt P.f ((InnerProductSpace.toDual ℝ (E n)) (P.grad x)) x := by
        intro x hxx
        exact ((hfd.differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds hxx)).hasGradientAt.hasFDerivAt
      have hdc : ∀ x ∈ X, HasFDerivAt P.c (P.J x) x := by
        intro x hxx
        exact ((hcd.differentiableOn (by norm_num)).differentiableAt (hX.mem_nhds hxx)).hasFDerivAt
      have hflin : ∀ x ∈ X, ∀ y ∈ X,
          P.f y ≤ P.f x + ⟪P.grad x, y - x⟫_ℝ + A.L / 2 * ‖y - x‖ ^ 2 := by
        intro x hxx y hyy
        have hD : ∀ x ∈ X, ∀ y ∈ X,
            ‖(InnerProductSpace.toDual ℝ (E n)) (P.grad x) - (InnerProductSpace.toDual ℝ (E n)) (P.grad y)‖ ≤ A.L * ‖x - y‖ := by
          intro x hxx y hyy
          rw [← map_sub, (InnerProductSpace.toDual ℝ (E n)).norm_map]
          exact hglip x hxx y hyy
        have h := htaylor P.f _ A.L hL.le hdf hD x hxx y hyy
        rw [Real.norm_eq_abs] at h
        have h' := (le_abs_self _).trans h
        change P.f y - P.f x - ⟪P.grad x, y - x⟫_ℝ ≤ _ at h'
        linarith only [h']
      have hclin : ∀ x ∈ X, ∀ y ∈ X,
          ‖P.c y - P.c x - P.J x (y - x)‖ ≤ A.Γ / 2 * ‖y - x‖ ^ 2 :=
        htaylor P.c P.J A.Γ hΓ.le hdc hJlip
      have hdescent : ∀ k,
          merit P (R.x k) (R.τ k) - merit P (R.x (k + 1)) (R.τ k) ≥
            A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
        intro k
        have hxnext := (hrun k).2.2.2.2.2.2.2.2.2.2
        have hs : R.x (k + 1) - R.x k = R.α k • R.d k := by rw [hxnext]; abel
        have hf := hflin (R.x k) (hx k) (R.x (k + 1)) (hx (k + 1))
        have hc' := hclin (R.x k) (hx k) (R.x (k + 1)) (hx (k + 1))
        rw [hs, inner_smul_right, ← hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos (hα k).1] at hf
        rw [hs, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (hα k).1] at hc'
        have hn : ‖P.c (R.x (k + 1))‖ ≤ ‖P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)‖ +
            A.Γ / 2 * (R.α k * ‖R.d k‖) ^ 2 := by
          have h := norm_le_norm_add_norm_sub
            (P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)) (P.c (R.x (k + 1)))
          have he : P.c (R.x (k + 1)) - (P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)) =
            P.c (R.x (k + 1)) - P.c (R.x k) - R.α k • P.J (R.x k) (R.d k) := by abel
          rw [norm_sub_rev (P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)) (P.c (R.x (k + 1))), he] at h
          linarith only [h, hc']
        have hconvnorm : ‖P.c (R.x k) + R.α k • P.J (R.x k) (R.d k)‖ ≤
            (1 - R.α k) * ‖P.c (R.x k)‖ + R.α k * ‖P.c (R.x k) + P.J (R.x k) (R.d k)‖ := by
          have he : P.c (R.x k) + R.α k • P.J (R.x k) (R.d k) =
              (1 - R.α k) • P.c (R.x k) + R.α k • (P.c (R.x k) + P.J (R.x k) (R.d k)) := by
            module
          rw [he]
          calc
            _ ≤ ‖(1 - R.α k) • P.c (R.x k)‖ + ‖R.α k • (P.c (R.x k) + P.J (R.x k) (R.d k))‖ := norm_add_le _ _
            _ = _ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hα k).2.1), abs_of_pos (hα k).1]
        have hmodel : merit P (R.x (k + 1)) (R.τ k) ≤ merit P (R.x k) (R.τ k) -
            R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) +
            (R.τ k * A.L + A.Γ) / 2 * (R.α k * ‖R.d k‖) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hf (hτ k).1.le
          dsimp [merit, deltaL]
          linarith only [h1, hn, hconvnorm]
        by_cases hd0 : R.d k = 0
        · simpa [hd0, deltaL] using hmodel
        · have ha' := (hα k).2.2 hd0 |>.1
          have ha'' : R.α k ≤ 2 * (1 - A.η) * R.β k *
              deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) /
              ((R.τ k * A.L + A.Γ) * ‖R.d k‖ ^ 2) := ha'.trans (min_le_left _ _)
          have hn : 0 < ‖R.d k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
          have hb := (le_div_iff₀ (mul_pos (hdenom k) hn)).mp ha''
          have hβδ := mul_le_mul_of_nonneg_right (hrun k).1.2
            (show 0 ≤ 2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) from
              mul_nonneg (by linarith) (hδ0 k))
          have hb' : (R.τ k * A.L + A.Γ) * R.α k * ‖R.d k‖ ^ 2 ≤
              2 * (1 - A.η) * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
            linarith only [hb, hβδ]
          have hb'' := mul_le_mul_of_nonneg_right hb' (hα k).1.le
          linarith only [hmodel, hb'']
      obtain ⟨fInf, hfInf⟩ := hflow
      have hfInfk : ∀ k, fInf ≤ P.f (R.x k) := fun k => hfInf ⟨R.x k, hx k, rfl⟩
      let s : ℕ → ℝ := fun k => R.τ k * (P.f (R.x k) - fInf) + ‖P.c (R.x k)‖
      have hs0 : ∀ k, 0 ≤ s k := by
        intro k
        exact add_nonneg (mul_nonneg (hτ k).1.le (sub_nonneg.mpr (hfInfk k))) (norm_nonneg _)
      have hsdec : ∀ k, A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) ≤ s k - s (k + 1) := by
        intro k
        have hτnext := (hτstep (k + 1) (hτ k).1).2.1
        change R.τ (k + 1) ≤ R.τ k at hτnext
        have h := mul_le_mul_of_nonneg_right hτnext (sub_nonneg.mpr (hfInfk (k + 1)))
        have hd' := hdescent k
        dsimp [merit] at hd'
        dsimp [s]
        linarith only [h, hd']
      have hsanti : Antitone s := antitone_nat_of_succ_le (fun k => by
        have hp : 0 ≤ A.η * R.α k * deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) :=
          mul_nonneg (mul_nonneg hη.le (hα k).1.le) (hδ0 k)
        linarith only [hsdec k, hp])
      have hsconv : Tendsto s atTop (nhds (⨅ k, s k)) :=
        tendsto_atTop_ciInf hsanti ⟨0, by rintro _ ⟨k, rfl⟩; exact hs0 k⟩
      have hsinf : ∀ k, (⨅ l, s l) ≤ s k :=
        fun k => ciInf_le ⟨0, by rintro _ ⟨l, rfl⟩; exact hs0 l⟩ k
      have hsdiff : Tendsto (fun k => s k - s (k + 1)) atTop (nhds 0) := by
        simpa using hsconv.sub (hsconv.comp (tendsto_add_atTop_nat 1))
      let r : ℝ := A.η * A.σ * (A.εv * a / (2 * C))
      have hr : 0 < r := by dsimp [r]; positivity
      have hcost : ∀ k, r * R.α k * q k ^ 2 ≤ s k - s (k + 1) := by
        intro k
        have h1 := mul_le_mul_of_nonneg_left (hred k) hσ.le
        have h2 : A.σ * red k ≤ deltaL P (R.x k) (R.τ k) (R.g k) (R.d k) := by
          have hp : 0 ≤ R.τ k * ζH * ‖R.u k‖ ^ 2 := by have := (hτ k).1; positivity
          linarith only [hδ k, hp]
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (mul_nonneg hη.le (hα k).1.le)
        dsimp [r]
        linarith only [h3, hsdec k]
      let D : ℝ := A.ω * (J * C) + (G + κH * (A.ω * (J * C))) / ζH
      have hD : 0 < D := by dsimp [D]; positivity
      have hdBound : ∀ k, ‖R.d k‖ ≤ D := by
        intro k
        rw [hd]
        exact (norm_add_le _ _).trans (add_le_add (hv k) (hu k))
      have hcLip : ∀ x ∈ X, ∀ y ∈ X, ‖P.c y - P.c x‖ ≤ J * ‖y - x‖ := by
        intro x hxx y hyy
        exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun z hz => (hdc z hz).hasFDerivWithinAt)
          (fun z hz => hJbound _ ⟨z, hz, rfl⟩) hconv hxx hyy
      have hqLip : ∀ i j, q i - q j ≤ (A.Γ * C + J ^ 2) * ‖R.x i - R.x j‖ := by
        intro i j
        let M := P.Jt (R.x i) - P.Jt (R.x j)
        have hM : ‖M‖ ≤ A.Γ * ‖R.x i - R.x j‖ := by
          dsimp [M, Problem.Jt]
          rw [← map_sub, ContinuousLinearMap.adjoint.norm_map]
          exact hJlip _ (hx i) _ (hx j)
        have he : P.Jt (R.x i) (P.c (R.x i)) - P.Jt (R.x j) (P.c (R.x j)) =
            M (P.c (R.x i)) + P.Jt (R.x j) (P.c (R.x i) - P.c (R.x j)) := by
          simp [M, map_sub]
        have h1 : ‖M (P.c (R.x i))‖ ≤ (A.Γ * ‖R.x i - R.x j‖) * C :=
          (M.le_opNorm _).trans (mul_le_mul hM (hc i) (norm_nonneg _) (by positivity))
        have h2 : ‖P.Jt (R.x j) (P.c (R.x i) - P.c (R.x j))‖ ≤
            J * (J * ‖R.x i - R.x j‖) := by
          have hJt : ‖P.Jt (R.x j)‖ ≤ J := by rw [Problem.Jt, ContinuousLinearMap.adjoint.norm_map]; exact hJk j
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hJt (hcLip _ (hx j) _ (hx i)) (norm_nonneg _) hJ.le)
        have h := norm_sub_norm_le (P.Jt (R.x i) (P.c (R.x i))) (P.Jt (R.x j) (P.c (R.x j)))
        change q i - q j ≤ _ at h
        rw [he] at h
        have h3 := norm_add_le (M (P.c (R.x i))) (P.Jt (R.x j) (P.c (R.x i) - P.c (R.x j)))
        linarith only [h, h3, h1, h2]
      let K : ℝ := (A.Γ * C + J ^ 2) * D
      have hK : 0 < K := by dsimp [K]; positivity
      have hqstep : ∀ k, q k - q (k + 1) ≤ K * R.α k := by
        intro k
        have he : ‖R.x k - R.x (k + 1)‖ = R.α k * ‖R.d k‖ := by
          rw [norm_sub_rev, (hrun k).2.2.2.2.2.2.2.2.2.2, add_sub_cancel_left,
            norm_smul, Real.norm_eq_abs, abs_of_pos (hα k).1]
        have h1 := hqLip k (k + 1)
        rw [he] at h1
        have h2 := mul_le_mul_of_nonneg_left (hdBound k)
          (show 0 ≤ (A.Γ * C + J ^ 2) * R.α k by have := (hα k).1; positivity)
        dsimp [K]
        linarith only [h1, h2]
      let M : ℝ := G * D + κH * D ^ 2 + 1
      have hM : 0 < M := by dsimp [M]; positivity
      have hdenBound : ∀ k, ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ ≤ M := by
        intro k
        have h1 := (real_inner_le_norm (R.g k) (R.d k)).trans
          (mul_le_mul (hg k) (hdBound k) (norm_nonneg _) hG.le)
        have huD : ‖R.u k‖ ≤ D := by
          have hv0 : 0 ≤ A.ω * (J * C) := by positivity
          dsimp [D]; linarith only [hu k, hv0]
        have h2 := le_abs_self ⟪R.u k, R.H k (R.u k)⟫_ℝ |>.trans (hbil k (R.u k) (R.u k))
        have h3 : κH * ‖R.u k‖ * ‖R.u k‖ ≤ κH * D ^ 2 := by
          have hsq := (sq_le_sq₀ (norm_nonneg _) hD.le).2 huD
          linarith only [mul_le_mul_of_nonneg_left hsq hκH.le]
        dsimp [M]; linarith only [h1, h2, h3]
      have hτlower : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ ∀ k,
          ε ≤ q k → min t (prev R.τ A.τ₀ k) ≤ R.τ k := by
        intro ε hε
        let t0 : ℝ := (1 - A.σ) * (A.εv * a / (2 * C)) * ε ^ 2 / M
        have ht0 : 0 < t0 := by dsimp [t0]; positivity
        refine ⟨(1 - A.ετ) * t0, mul_pos (sub_pos.mpr hετ1) ht0, ?_⟩
        intro k hq
        by_cases hd0 : R.d k = 0
        · rw [((hrun k).2.2.2.2.2.2.2.2.1 hd0).1]; exact min_le_right _ _
        · have ht := ((hrun k).2.2.2.2.2.2.2.2.2.1 hd0).1
          by_cases hden : ⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ ≤ 0
          · rw [ht.1 hden]; exact min_le_right _ _
          · have hden' := lt_of_not_ge hden
            have htriallow : t0 ≤ (1 - A.σ) * red k /
                (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ) := by
              have hsq := (sq_le_sq₀ hε.le (show 0 ≤ q k from norm_nonneg _)).2 hq
              have hred' := mul_le_mul_of_nonneg_left hsq
                (show 0 ≤ A.εv * a / (2 * C) by positivity)
              have hn := mul_le_mul_of_nonneg_left (hred'.trans (hred k)) (sub_nonneg.mpr hσ1.le)
              dsimp [t0]
              apply div_le_div₀ (mul_nonneg (sub_nonneg.mpr hσ1.le) (hred0 k)) _ hden' (hdenBound k)
              simpa only [mul_assoc] using hn
            have htr := ht.2 hden'
            rw [← hredD] at htr
            by_cases hle : prev R.τ A.τ₀ k ≤ (1 - A.σ) * red k /
                (⟪R.g k, R.d k⟫_ℝ + ⟪R.u k, R.H k (R.u k)⟫_ℝ)
            · rw [htr.1 hle]; exact min_le_right _ _
            · have hlt := lt_of_not_ge hle
              rw [htr.2 hlt]
              apply le_min
              · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (htriallow.trans hlt.le) (sub_nonneg.mpr hετ1.le))
              · exact (min_le_left _ _).trans ((by nlinarith only [hετ, ht0] : (1 - A.ετ) * t0 ≤ t0).trans htriallow)
      have hαlower : ∀ t : ℝ, 0 < t → ∃ α : ℝ, 0 < α ∧ ∀ k, t ≤ R.τ k → α ≤ R.α k := by
        intro t ht
        let α := min 1 (2 * (1 - A.η) * β * ξmin * min t 1 / (A.τ₀ * A.L + A.Γ))
        have hαp : 0 < α := by dsimp [α]; have := hβcond.1; positivity
        refine ⟨α, hαp, ?_⟩
        intro k htk
        by_cases hd0 : R.d k = 0
        · rw [((hrun k).2.2.2.2.2.2.2.2.1 hd0).2.2.2.2]; exact min_le_left _ _
        · apply le_trans (min_le_right _ _) (le_trans ?_ ((hα k).2.2 hd0).2)
          dsimp [projLo]
          rw [hβ]
          have hden : R.τ k * A.L + A.Γ ≤ A.τ₀ * A.L + A.Γ :=
            by linarith only [mul_le_mul_of_nonneg_right (hτ k).2 hL.le]
          have hξp : 0 < R.ξ k := hξmin.trans_le (hξ k).1
          have hτp := (hτ k).1
          have hfac : 0 ≤ 2 * (1 - A.η) * β := by have := hβcond.1; positivity
          split_ifs with hdom
          · apply div_le_div₀ (by positivity) _ (hdenom k) hden
            have hprod := mul_le_mul (hξ k).1 ((min_le_left t 1).trans htk) (le_min ht.le zero_le_one) (hξmin.trans_le (hξ k).1).le
            linarith only [mul_le_mul_of_nonneg_left hprod hfac]
          · apply div_le_div₀ (by positivity) _ (hdenom k) hden
            have hprod : ξmin * min t 1 ≤ R.ξ k := calc
              _ ≤ ξmin := mul_le_of_le_one_right hξmin.le (min_le_right _ _)
              _ ≤ _ := (hξ k).1
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hprod hfac
      have hsmall : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N, q k < ε := by
        intro ε hε N
        by_contra hnot
        push Not at hnot
        obtain ⟨t, ht, htlow⟩ := hτlower ε hε
        let tmin := min t (prev R.τ A.τ₀ N)
        have htmin : 0 < tmin := lt_min ht (hτprev N)
        have htbound : ∀ k ≥ N, tmin ≤ R.τ k := by
          apply Nat.le_induction
          · exact htlow N (hnot N le_rfl)
          · intro k hk ih
            have h := htlow (k + 1) (hnot (k + 1) (by omega))
            exact (le_min (min_le_left _ _) ih).trans h
        obtain ⟨α, hαp, hαbound⟩ := hαlower tmin htmin
        have hpos : 0 < r * α * ε ^ 2 := by positivity
        have hlt := hsdiff.eventually (gt_mem_nhds hpos)
        obtain ⟨k, hkN, hklt⟩ := ((eventually_ge_atTop N).and hlt).exists
        have h1 := hαbound k (htbound k hkN)
        have h2 : ε ^ 2 ≤ q k ^ 2 := (sq_le_sq₀ hε.le (norm_nonneg _)).2 (hnot k hkN)
        have h3 : r * α * ε ^ 2 ≤ r * R.α k * q k ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 hr.le) h2 (sq_nonneg _) (mul_nonneg hr.le (hα k).1.le)
        linarith only [h3, hcost k, hklt]
      have hfull : Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) →
          EventualFullRank P R → Tendsto (fun k => ‖P.c (R.x k)‖) atTop (nhds 0) := by
        intro ht ⟨K, s, hs, hb⟩
        have ht' := ht.div_const s
        simp only [zero_div] at ht'
        apply squeeze_zero' (Eventually.of_forall (fun k => norm_nonneg _)) ?_ ht'
        filter_upwards [eventually_ge_atTop K] with k hk
        exact (le_div_iff₀ hs).2 (by simpa [mul_comm] using hb k hk (P.c (R.x k)))
      have hlimit : Tendsto (fun k => ‖P.Jt (R.x k) (P.c (R.x k))‖) atTop (nhds 0) := by
        change Tendsto q atTop (nhds 0)
        apply tendsto_order.2
        constructor
        · intro a ha
          exact Eventually.of_forall (fun k => ha.trans_le (norm_nonneg _))
        · intro ε hε
          let F : ℝ := K / (r * (ε / 2) ^ 2)
          have hF : 0 < F := by dsimp [F]; positivity
          have htail := hsconv.eventually (gt_mem_nhds (show (⨅ k, s k) < (⨅ k, s k) + ε / (2 * F) by exact lt_add_of_pos_right _ (by positivity)))
          obtain ⟨N, hN⟩ := eventually_atTop.mp htail
          refine eventually_atTop.mpr ⟨N, ?_⟩
          intro k hk
          by_contra hbad
          have hbad' : ε ≤ q k := le_of_not_gt hbad
          have hex : ∃ l : ℕ, k ≤ l ∧ q l < ε / 2 := hsmall (ε / 2) (by positivity) k
          let l : ℕ := Nat.find hex
          have hkl : k ≤ l := (Nat.find_spec hex).1
          have hql : q l < ε / 2 := (Nat.find_spec hex).2
          have hhigh : ∀ i, k ≤ i → i < l → ε / 2 ≤ q i := by
            intro i hki hil
            have hi := Nat.find_min hex hil
            exact le_of_not_gt (fun hq => hi ⟨hki, hq⟩)
          have hstep : ∀ i, k ≤ i → i < l → q i - q (i + 1) ≤ F * (s i - s (i + 1)) := by
            intro i hki hil
            have hsq : (ε / 2) ^ 2 ≤ q i ^ 2 :=
              (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 (hhigh i hki hil)
            have hc' := (mul_le_mul_of_nonneg_left hsq (mul_nonneg hr.le (hα i).1.le)).trans (hcost i)
            calc
              q i - q (i + 1) ≤ K * R.α i := hqstep i
              _ = F * (r * R.α i * (ε / 2) ^ 2) := by dsimp [F]; field_simp <;> ring
              _ ≤ F * (s i - s (i + 1)) := mul_le_mul_of_nonneg_left hc' hF.le
          have hinterval : ∀ j ≥ k, j ≤ l → q k - q j ≤ F * (s k - s j) := by
            apply Nat.le_induction
            · intro _; simp
            · intro j hkj ih hjl
              have hprev := ih (by omega)
              have hnext := hstep j hkj (by omega)
              linarith only [hprev, hnext]
          have hsum := hinterval l hkl le_rfl
          have htail' := hN k hk
          have hsend := hsinf l
          have hm : F * (s k - s l) < ε / 2 := by
            have hgap : s k - s l < ε / (2 * F) := by linarith only [htail', hsend]
            have hmul := mul_lt_mul_of_pos_left hgap hF
            have he : F * (ε / (2 * F)) = ε / 2 := by field_simp
            linarith only [hmul, he]
          linarith only [hbad', hql, hsum, hm]
      exact ⟨hlimit, hfull hlimit⟩
