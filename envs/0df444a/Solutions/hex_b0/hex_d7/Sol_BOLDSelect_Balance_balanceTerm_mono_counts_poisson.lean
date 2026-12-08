-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_mono_counts_poisson
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:29:12.565861+00:00
-- url     : https://prove2.me/submissions/b5d3cd16-2656-4070-a72a-a307a878060c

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

/-- the weighted log-mean `w(λ,p,q) = (1-λ) log p + λ log q`. -/
noncomputable def bu_w (t : ℝ × ℝ × ℝ) : ℝ := (1 - t.1) * Real.log t.2.1 + t.1 * Real.log t.2.2

noncomputable def bu_psi (v θ : ℝ) : ℝ := v * Real.log (v / θ) - v + θ

noncomputable def bu_F (t : ℝ × ℝ × ℝ) : ℝ :=
  bu_psi (Real.exp (bu_w t)) t.2.1 / bu_psi (Real.exp (bu_w t)) t.2.2

lemma bu_ne (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hqp : t.2.2 < t.2.1) (hl : t.1 < 1) :
    Real.exp (bu_w t) ≠ t.2.2 := by
  intro h
  have h1 : bu_w t = Real.log t.2.2 := by rw [← h, Real.log_exp]
  have hlog : Real.log t.2.2 < Real.log t.2.1 := Real.log_lt_log hq hqp
  unfold bu_w at h1
  have : (1 - t.1) * (Real.log t.2.1 - Real.log t.2.2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · linarith

lemma bu_cont (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hqp : t.2.2 < t.2.1) (hl : t.1 < 1) :
    ContinuousAt bu_F t := by
  have hp0 : t.2.1 ≠ 0 := by linarith
  have hq0 : t.2.2 ≠ 0 := hq.ne'
  have hp : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hq' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hf : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1) t := continuous_fst.continuousAt
  have hw : ContinuousAt bu_w t :=
    ((continuousAt_const.sub hf).mul (hp.log hp0)).add (hf.mul (hq'.log hq0))
  have hU : ContinuousAt (fun s => Real.exp (bu_w s)) t := hw.rexp
  have hUp : Real.exp (bu_w t) / t.2.1 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hp0
  have hUq : Real.exp (bu_w t) / t.2.2 ≠ 0 := div_ne_zero (Real.exp_pos _).ne' hq0
  have h1 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.1) t :=
    ((hU.mul ((hU.div hp hp0).log hUp)).sub hU).add hp
  have h2 : ContinuousAt (fun s => bu_psi (Real.exp (bu_w s)) s.2.2) t :=
    ((hU.mul ((hU.div hq' hq0).log hUq)).sub hU).add hq'
  have hden : bu_psi (Real.exp (bu_w t)) t.2.2 ≠ 0 :=
    (bu_psi_pos _ _ (Real.exp_pos _) hq (bu_ne t hq hqp hl)).ne'
  exact h1.div h2 hden

lemma bu_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bu_psi_up (θ a b : ℝ) (hθ : 0 < θ) (ha : θ ≤ a) (hab : a < b) :
    bu_psi a θ < bu_psi b θ := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 := bu_part_lt b a hb0 ha0 hab.ne'
  unfold bu_psi
  rw [Real.log_div hb0.ne' hθ.ne', Real.log_div ha0.ne' hθ.ne']
  rw [Real.log_div ha0.ne' hb0.ne'] at h1
  have h2 : Real.log θ ≤ Real.log a := Real.log_le_log hθ ha
  have h3 : 0 ≤ (b - a) * (Real.log a - Real.log θ) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma bu_psi_down (θ a b : ℝ) (ha0 : 0 < a) (hab : a < b) (hb : b ≤ θ) :
    bu_psi b θ < bu_psi a θ := by
  have hb0 : 0 < b := by linarith
  have hθ : 0 < θ := by linarith
  have h1 := bu_part_lt a b ha0 hb0 hab.ne
  unfold bu_psi
  rw [Real.log_div hb0.ne' hθ.ne', Real.log_div ha0.ne' hθ.ne']
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have h2 : Real.log b ≤ Real.log θ := Real.log_le_log hb0 hb
  have h3 : 0 ≤ (b - a) * (Real.log θ - Real.log b) := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma bu_F_nonneg (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hp : 0 < t.2.1) : 0 ≤ bu_F t :=
  div_nonneg (bu_psi_nonneg _ _ (Real.exp_pos _) hp) (bu_psi_nonneg _ _ (Real.exp_pos _) hq)

lemma bu_mono (l l' p q : ℝ) (hl : 0 ≤ l) (hll : l < l') (hl' : l' < 1) (hq : 0 < q)
    (hqp : q < p) : bu_F (l, p, q) < bu_F (l', p, q) := by
  have hlog : Real.log q < Real.log p := Real.log_lt_log hq hqp
  have hw : bu_w (l', p, q) < bu_w (l, p, q) := by
    unfold bu_w; dsimp only; nlinarith
  have hwp : bu_w (l, p, q) ≤ Real.log p := by unfold bu_w; dsimp only; nlinarith
  have hwq : Real.log q ≤ bu_w (l', p, q) := by unfold bu_w; dsimp only; nlinarith
  set U := Real.exp (bu_w (l, p, q)) with hU
  set U' := Real.exp (bu_w (l', p, q)) with hU'
  have hUU : U' < U := Real.exp_lt_exp.mpr hw
  have hUp : U ≤ p := by
    have := Real.exp_le_exp.mpr hwp; rwa [Real.exp_log (by linarith : 0 < p)] at this
  have hUq : q ≤ U' := by
    have := Real.exp_le_exp.mpr hwq; rwa [Real.exp_log hq] at this
  have hne' : U' ≠ q := bu_ne (l', p, q) hq hqp hl'
  have hne : U ≠ q := bu_ne (l, p, q) hq hqp (by linarith)
  have hd' : 0 < bu_psi U' q := bu_psi_pos _ _ (Real.exp_pos _) hq hne'
  have hd : 0 < bu_psi U q := bu_psi_pos _ _ (Real.exp_pos _) hq hne
  have hn : 0 ≤ bu_psi U p := bu_psi_nonneg _ _ (Real.exp_pos _) (by linarith)
  have h1 : bu_psi U p < bu_psi U' p := bu_psi_down p U' U (Real.exp_pos _) hUU hUp
  have h2 : bu_psi U' q < bu_psi U q := bu_psi_up q U' U hq hUq hUU
  show bu_psi U p / bu_psi U q < bu_psi U' p / bu_psi U' q
  rw [div_lt_div_iff₀ hd hd']
  calc bu_psi U p * bu_psi U' q ≤ bu_psi U p * bu_psi U q :=
        mul_le_mul_of_nonneg_left h2.le hn
    _ < bu_psi U' p * bu_psi U q := mul_lt_mul_of_pos_right h1 hd

lemma bu_F_zero (p q : ℝ) (hp : 0 < p) : bu_F (0, p, q) = 0 := by
  unfold bu_F bu_w bu_psi
  simp only [sub_zero, one_mul, zero_mul, add_zero, Real.exp_log hp, div_self hp.ne',
    Real.log_one, mul_zero, zero_sub, neg_add_cancel, zero_div]


lemma mn_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθx : 0 < θ x) (hθy : 0 < θ y)
    (hyx : θ y < θ x) (hNx : 0 < N x) :
    rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
      ENNReal.ofReal (bu_F ((N y : ℝ) / (N x + N y), θ x, θ y)) := by
  have hNx' : (0 : ℝ) < N x := by exact_mod_cast hNx
  have hAB : (0 : ℝ) < (N x : ℝ) + N y := by positivity
  have hr := (gammaRate_poisson Fam hFam N θ x y hθx hθy (by omega) _ rfl).1
  have hw : ((N x : ℝ) * Real.log (θ x) + (N y : ℝ) * Real.log (θ y)) / ((N x : ℝ) + (N y : ℝ)) =
      bu_w ((N y : ℝ) / (N x + N y), θ x, θ y) := by
    unfold bu_w; field_simp; ring
  rw [hw] at hr
  set t : ℝ × ℝ × ℝ := ((N y : ℝ) / (N x + N y), θ x, θ y) with ht
  have hl : t.1 < 1 := by
    rw [ht]; dsimp only
    rw [div_lt_one hAB]
    linarith
  have hne := bu_ne t hθy hyx hl
  have hden : 0 < bu_psi (Real.exp (bu_w t)) (θ y) := bu_psi_pos _ _ (Real.exp_pos _) hθy hne
  have r1 : rateE Fam x (Real.exp (bu_w t)) (θ x) = ENNReal.ofReal (bu_psi (Real.exp (bu_w t)) (θ x)) :=
    bu_rate Fam hFam x _ _ hθx (Real.exp_pos _)
  have r2 : rateE Fam y (Real.exp (bu_w t)) (θ y) = ENNReal.ofReal (bu_psi (Real.exp (bu_w t)) (θ y)) :=
    bu_rate Fam hFam y _ _ hθy (Real.exp_pos _)
  rw [hr, r1, r2, ← ENNReal.ofReal_div_of_pos hden]
  rfl

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (b x : Fin M) (hθx : 0 < θ x) (hlt : θ x < θ b)
    (hNb : N b ≤ N' b) (hNx : N' x ≤ N x) (hpos : 0 < N' b) :
    rateE Fam b (root Fam N' θ b x) (θ b) / rateE Fam x (root Fam N' θ b x) (θ x) ≤
      rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x) := by
  have hθb : 0 < θ b := hθx.trans hlt
  rw [mn_val Fam hFam N' θ b x hθb hθx hlt hpos]
  rcases Nat.eq_zero_or_pos (N' x) with h0 | h0
  · rw [h0, Nat.cast_zero, zero_div, bu_F_zero _ _ hθb, ENNReal.ofReal_zero]
    exact bot_le
  rcases Nat.eq_zero_or_pos (N b) with hb0 | hb0
  · -- no samples of `b`: the root sits at `θ x`, so the right-hand side is `⊤`
    have hN : 0 < N b + N x := by omega
    have hr := (gammaRate_poisson Fam hFam N θ b x hθb hθx hN _ rfl).1
    have hu : Real.exp (((N b : ℝ) * Real.log (θ b) + (N x : ℝ) * Real.log (θ x)) /
        ((N b : ℝ) + (N x : ℝ))) = θ x := by
      have hx1 : 0 < N x := by omega
      have hx0 : (N x : ℝ) ≠ 0 := by exact_mod_cast hx1.ne'
      rw [hb0, Nat.cast_zero, zero_mul, zero_add, zero_add, mul_div_cancel_left₀ _ hx0,
        Real.exp_log hθx]
    rw [hr, hu]
    have r1 : rateE Fam b (θ x) (θ b) = ENNReal.ofReal (bu_psi (θ x) (θ b)) :=
      bu_rate Fam hFam b _ _ hθb hθx
    have r2 : rateE Fam x (θ x) (θ x) = 0 := by
      rw [bu_rate Fam hFam x _ _ hθx hθx, div_self hθx.ne', Real.log_one, mul_zero, zero_sub,
        neg_add_cancel, ENNReal.ofReal_zero]
    have hpsi : 0 < bu_psi (θ x) (θ b) := bu_psi_pos _ _ hθx hθb hlt.ne
    rw [r1, r2, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hpsi).ne']
    exact le_top
  rw [mn_val Fam hFam N θ b x hθb hθx hlt hb0]
  apply ENNReal.ofReal_le_ofReal
  have hA : (0 : ℝ) < N' b := by exact_mod_cast hpos
  have hA2 : (0 : ℝ) < N b := by exact_mod_cast hb0
  have hC : (0 : ℝ) ≤ N' x := Nat.cast_nonneg _
  have hNb' : (N b : ℝ) ≤ N' b := by exact_mod_cast hNb
  have hNx' : (N' x : ℝ) ≤ N x := by exact_mod_cast hNx
  have hle : (N' x : ℝ) / (N' b + N' x) ≤ (N x : ℝ) / (N b + N x) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_le_mul hNx' hNb' hA2.le (by linarith : (0:ℝ) ≤ N x)]
  have hl1 : (N x : ℝ) / (N b + N x) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  rcases hle.lt_or_eq with hlt' | heq
  · exact (bu_mono _ _ _ _ (div_nonneg hC (by linarith)) hlt' hl1 hθx hlt).le
  · rw [heq]


