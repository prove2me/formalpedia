-- Prove2me | solution 1 for BOLDSelect.Balance.bernoulli_optimal_individual_balance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T05:35:15.961583+00:00
-- url     : https://prove2.me/submissions/ba5f567e-8f17-4c5c-8f97-735bddbb1c36

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Theorems.hex_a8.hex_20.Thm_BOLDSelect_Balance_optimal_individual_balance_of_strictMono

open MeasureTheory ProbabilityTheory Set Finset Filter Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma b9_psi_nonneg (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 ≤ x * Real.log (x / y) - x + y := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have e : Real.log (x / y) = - Real.log (y / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx.le
  have e2 : x * (y / x - 1) = y - x := by field_simp
  linarith

lemma b9_psi_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    0 < x * Real.log (x / y) - x + y := by
  have hne : y / x ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq hx.ne']; exact fun h => hxy h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos hy hx) hne
  have e : Real.log (x / y) = - Real.log (y / x) := by
    rw [← Real.log_inv, inv_div]
  rw [e]
  have : x * Real.log (y / x) < x * (y / x - 1) := mul_lt_mul_of_pos_left h hx
  have e2 : x * (y / x - 1) = y - x := by field_simp
  linarith

lemma b9_K_eq (v θ : ℝ) :
    v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ)) =
      (v * Real.log (v / θ) - v + θ) + ((1 - v) * Real.log ((1 - v) / (1 - θ)) - (1 - v) + (1 - θ)) := by
  ring

lemma b9_min (A B p q v v0 : ℝ) (hA : 0 < A) (hB : 0 < B) (hp : 0 < p ∧ p < 1) (hq : 0 < q ∧ q < 1)
    (hv : 0 < v ∧ v < 1) (hv0 : 0 < v0 ∧ v0 < 1)
    (hrel : (A + B) * (Real.log v0 - Real.log (1 - v0)) =
      A * (Real.log p - Real.log (1 - p)) + B * (Real.log q - Real.log (1 - q))) :
    A * (v0 * Real.log (v0 / p) + (1 - v0) * Real.log ((1 - v0) / (1 - p))) +
      B * (v0 * Real.log (v0 / q) + (1 - v0) * Real.log ((1 - v0) / (1 - q))) ≤
    A * (v * Real.log (v / p) + (1 - v) * Real.log ((1 - v) / (1 - p))) +
      B * (v * Real.log (v / q) + (1 - v) * Real.log ((1 - v) / (1 - q))) := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have hv01 : 0 < 1 - v0 := by linarith [hv0.2]
  have hAB : 0 < A + B := by linarith
  have k1 := b9_psi_nonneg v v0 hv.1 hv0.1
  have k2 := b9_psi_nonneg (1 - v) (1 - v0) hv1 hv01
  rw [Real.log_div hv.1.ne' hv0.1.ne'] at k1
  rw [Real.log_div hv1.ne' hv01.ne'] at k2
  rw [Real.log_div hv0.1.ne' hp.1.ne', Real.log_div hv01.ne' hp1.ne', Real.log_div hv0.1.ne' hq.1.ne',
    Real.log_div hv01.ne' hq1.ne', Real.log_div hv.1.ne' hp.1.ne', Real.log_div hv1.ne' hp1.ne',
    Real.log_div hv.1.ne' hq.1.ne', Real.log_div hv1.ne' hq1.ne']
  have e : A * (v * (Real.log v - Real.log p) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p))) +
      B * (v * (Real.log v - Real.log q) + (1 - v) * (Real.log (1 - v) - Real.log (1 - q))) -
      (A * (v0 * (Real.log v0 - Real.log p) + (1 - v0) * (Real.log (1 - v0) - Real.log (1 - p))) +
      B * (v0 * (Real.log v0 - Real.log q) + (1 - v0) * (Real.log (1 - v0) - Real.log (1 - q)))) =
      (A + B) * ((v * (Real.log v - Real.log v0) - v + v0) +
        ((1 - v) * (Real.log (1 - v) - Real.log (1 - v0)) - (1 - v) + (1 - v0))) := by
    linear_combination (v - v0) * hrel
  nlinarith [mul_nonneg hAB.le (add_nonneg k1 k2)]

lemma b9_sig (L : ℝ) :
    0 < Real.exp L / (1 + Real.exp L) ∧ Real.exp L / (1 + Real.exp L) < 1 ∧
      Real.log (Real.exp L / (1 + Real.exp L)) - Real.log (1 - Real.exp L / (1 + Real.exp L)) = L := by
  have he := Real.exp_pos L
  have h1 : 0 < 1 + Real.exp L := by linarith
  have e1 : 1 - Real.exp L / (1 + Real.exp L) = 1 / (1 + Real.exp L) := by field_simp; ring
  refine ⟨by positivity, by rw [div_lt_one h1]; linarith, ?_⟩
  rw [e1, Real.log_div he.ne' h1.ne', Real.log_div one_ne_zero h1.ne', Real.log_exp, Real.log_one]
  ring

/-- the sigmoid is strictly increasing and inverts the logit -/
lemma b9_lt_sig (q L : ℝ) (hq : 0 < q ∧ q < 1) (h : Real.log q - Real.log (1 - q) < L) :
    q < Real.exp L / (1 + Real.exp L) := by
  have hq1 : 0 < 1 - q := by linarith [hq.2]
  have he := Real.exp_pos L
  rw [← Real.log_div hq.1.ne' hq1.ne'] at h
  have := Real.exp_lt_exp.2 h
  rw [Real.exp_log (div_pos hq.1 hq1), div_lt_iff₀ hq1] at this
  rw [lt_div_iff₀ (by linarith)]; nlinarith

lemma b9_sig_lt (p L : ℝ) (hp : 0 < p ∧ p < 1) (h : L < Real.log p - Real.log (1 - p)) :
    Real.exp L / (1 + Real.exp L) < p := by
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have he := Real.exp_pos L
  rw [← Real.log_div hp.1.ne' hp1.ne'] at h
  have := Real.exp_lt_exp.2 h
  rw [Real.exp_log (div_pos hp.1 hp1), lt_div_iff₀ hp1] at this
  rw [div_lt_iff₀ (by linarith)]; nlinarith

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (μ : Fin M → ℝ) (hμ01 : ∀ x, 0 < μ x ∧ μ x < 1) (xstar : Fin M)
    (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (α : Fin M → ℝ) (hα : ∀ x, 0 < α x) (hα1 : ∑ x, α x = 1)
    (hopt : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∀ x, x ≠ xstar →
      ∃ y, y ≠ xstar ∧
        (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (β xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (β y) * rateE Fam y v (μ y)) ≤
        (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x))) :
    ∀ x y, x ≠ xstar → y ≠ xstar →
      (⨅ v ∈ Icc (μ x) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α x) * rateE Fam x v (μ x)) =
      (⨅ v ∈ Icc (μ y) (μ xstar), ENNReal.ofReal (α xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (α y) * rateE Fam y v (μ y)) := by
  have hμpos : ∀ x, 0 < μ x := fun x => (hμ01 x).1
  -- the explicit objective and minimiser
  set F : Fin M → ℝ → ℝ → ℝ → ℝ := fun w a t v =>
    a * (v * Real.log (v / μ xstar) + (1 - v) * Real.log ((1 - v) / (1 - μ xstar))) +
      t * (v * Real.log (v / μ w) + (1 - v) * Real.log ((1 - v) / (1 - μ w))) with hF
  set Lg : Fin M → ℝ → ℝ → ℝ := fun w a t =>
    (a * (Real.log (μ xstar) - Real.log (1 - μ xstar)) + t * (Real.log (μ w) - Real.log (1 - μ w))) /
      (a + t) with hLg
  set V : Fin M → ℝ → ℝ → ℝ := fun w a t =>
    Real.exp (Lg w a t) / (1 + Real.exp (Lg w a t)) with hV
  set G : (Fin M → ℝ) → Fin M → ℝ := fun γ w => F w (γ xstar) (γ w) (V w (γ xstar) (γ w)) with hG
  have hrate : ∀ x v θ, 0 < θ ∧ θ < 1 → 0 < v ∧ v < 1 →
      rateE Fam x v θ =
        ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
    intro x v θ hθ hv
    unfold rateE
    rw [rateI_bernoulli Fam hFam x v θ hv hθ]
    exact EReal.real_coe_toENNReal _
  have hKnn : ∀ v θ, 0 < v ∧ v < 1 → 0 < θ ∧ θ < 1 →
      0 ≤ v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ)) := by
    intro v θ hv hθ
    rw [b9_K_eq]
    exact add_nonneg (b9_psi_nonneg _ _ hv.1 hθ.1)
      (b9_psi_nonneg _ _ (by linarith [hv.2]) (by linarith [hθ.2]))
  have hKpos : ∀ v θ, 0 < v ∧ v < 1 → 0 < θ ∧ θ < 1 → v ≠ θ →
      0 < v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ)) := by
    intro v θ hv hθ hne
    rw [b9_K_eq]
    exact add_pos_of_pos_of_nonneg (b9_psi_pos _ _ hv.1 hθ.1 hne)
      (b9_psi_nonneg _ _ (by linarith [hv.2]) (by linarith [hθ.2]))
  have hV01 : ∀ w a t, 0 < V w a t ∧ V w a t < 1 := fun w a t =>
    ⟨(b9_sig (Lg w a t)).1, (b9_sig (Lg w a t)).2.1⟩
  have hmin : ∀ w a t v, 0 < a → 0 < t → 0 < v ∧ v < 1 → F w a t (V w a t) ≤ F w a t v := by
    intro w a t v ha ht hv
    have hrel : (a + t) * (Real.log (V w a t) - Real.log (1 - V w a t)) =
        a * (Real.log (μ xstar) - Real.log (1 - μ xstar)) + t * (Real.log (μ w) - Real.log (1 - μ w)) := by
      rw [hV, (b9_sig _).2.2, hLg]; field_simp
    have := b9_min a t (μ xstar) (μ w) v (V w a t) ha ht (hμ01 _) (hμ01 _) hv (hV01 w a t) hrel
    simpa only [hF] using this
  have hVbt : ∀ w, w ≠ xstar → ∀ a t, 0 < a → 0 < t → μ w < V w a t ∧ V w a t < μ xstar := by
    intro w hw a t ha ht
    have hlt : Real.log (μ w) - Real.log (1 - μ w) < Real.log (μ xstar) - Real.log (1 - μ xstar) := by
      have h1 := Real.log_lt_log (hμ01 w).1 (hxstar w hw)
      have h2 := Real.log_lt_log (by linarith [(hμ01 xstar).2]) (show 1 - μ xstar < 1 - μ w by
        linarith [hxstar w hw])
      linarith
    have hat : 0 < a + t := by linarith
    constructor
    · apply b9_lt_sig _ _ (hμ01 w)
      simp only [hLg]; rw [lt_div_iff₀ hat]; nlinarith
    · apply b9_sig_lt _ _ (hμ01 xstar)
      simp only [hLg]; rw [div_lt_iff₀ hat]; nlinarith
  have hFnn : ∀ w a t v, 0 ≤ a → 0 ≤ t → 0 < v ∧ v < 1 → 0 ≤ F w a t v := by
    intro w a t v ha ht hv
    have h1 := hKnn v _ hv (hμ01 xstar)
    have h2 := hKnn v _ hv (hμ01 w)
    simp only [hF]; positivity
  have hinf : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) = ENNReal.ofReal (G γ w) := by
    intro γ hγ w hw
    have hval : ∀ v ∈ Icc (μ w) (μ xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (μ w) = ENNReal.ofReal (F w (γ xstar) (γ w) v) := by
      intro v hv
      have hv0 : 0 < v ∧ v < 1 :=
        ⟨lt_of_lt_of_le (hμpos w) hv.1, lt_of_le_of_lt hv.2 (hμ01 xstar).2⟩
      have h1 := hKnn v _ hv0 (hμ01 xstar)
      have h2 := hKnn v _ hv0 (hμ01 w)
      have := hγ xstar; have := hγ w
      rw [hrate xstar v _ (hμ01 _) hv0, hrate w v _ (hμ01 _) hv0,
        ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    obtain ⟨b1, b2⟩ := hVbt w hw (γ xstar) (γ w) (hγ _) (hγ _)
    apply le_antisymm
    · refine le_trans (iInf₂_le (V w (γ xstar) (γ w)) ⟨b1.le, b2.le⟩) ?_
      rw [hval _ ⟨b1.le, b2.le⟩]
    · refine le_iInf₂ fun v hv => ?_
      rw [hval v hv]
      exact ENNReal.ofReal_le_ofReal (hmin w _ _ v (hγ _) (hγ _)
        ⟨lt_of_lt_of_le (hμpos w) hv.1, lt_of_le_of_lt hv.2 (hμ01 xstar).2⟩)
  -- the three structural properties
  have hloc : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → γ' w = γ w →
      G γ' w = G γ w := by
    intro γ γ' w _ h1 h2; simp only [hG, h1, h2]
  have hmono : ∀ γ γ' : Fin M → ℝ, ∀ w, w ≠ xstar → γ' xstar = γ xstar → 0 < γ xstar →
      0 < γ w → γ w < γ' w → G γ w < G γ' w := by
    intro γ γ' w hw h0 ha ht htt
    simp only [hG, h0]
    set a := γ xstar; set t := γ w; set t' := γ' w
    have ht' : 0 < t' := ht.trans htt
    obtain ⟨b1, b2⟩ := hVbt w hw a t' ha ht'
    refine lt_of_le_of_lt (hmin w a t _ ha ht (hV01 w a t')) ?_
    have hs := hKpos (V w a t') (μ w) (hV01 w a t') (hμ01 w) b1.ne'
    simp only [hF]
    nlinarith [mul_pos (sub_pos.2 htt) hs]
  have hcont : ∀ γ : Fin M → ℝ, (∀ z, 0 < γ z) → ∀ w, w ≠ xstar →
      ContinuousAt (fun t => G (Function.update γ w t) w) (γ w) := by
    intro γ hγ w hw
    have hfun : (fun t => G (Function.update γ w t) w) =
        fun t => F w (γ xstar) t (V w (γ xstar) t) := by
      funext t; simp only [hG, Function.update_self, Function.update_of_ne (Ne.symm hw)]
    rw [hfun]
    have hd : γ xstar + γ w ≠ 0 := by have := hγ xstar; have := hγ w; positivity
    have hLc : ContinuousAt (fun t => Lg w (γ xstar) t) (γ w) := by
      simp only [hLg]
      exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
    have hVc : ContinuousAt (fun t => V w (γ xstar) t) (γ w) := by
      simp only [hV]
      exact ContinuousAt.div hLc.rexp (continuousAt_const.add hLc.rexp) (by positivity)
    obtain ⟨c1, c2⟩ := hV01 w (γ xstar) (γ w)
    have l1 : ContinuousAt (fun t => Real.log (V w (γ xstar) t / μ xstar)) (γ w) :=
      (hVc.div_const _).log (div_pos c1 (hμpos _)).ne'
    have l2 : ContinuousAt (fun t => Real.log (V w (γ xstar) t / μ w)) (γ w) :=
      (hVc.div_const _).log (div_pos c1 (hμpos _)).ne'
    have l3 : ContinuousAt (fun t => Real.log ((1 - V w (γ xstar) t) / (1 - μ xstar))) (γ w) :=
      ((continuousAt_const.sub hVc).div_const _).log
        (div_pos (by simp only [Pi.sub_apply]; linarith) (by linarith [(hμ01 xstar).2])).ne'
    have l4 : ContinuousAt (fun t => Real.log ((1 - V w (γ xstar) t) / (1 - μ w))) (γ w) :=
      ((continuousAt_const.sub hVc).div_const _).log
        (div_pos (by simp only [Pi.sub_apply]; linarith) (by linarith [(hμ01 w).2])).ne'
    simp only [hF]
    exact (continuousAt_const.mul ((hVc.mul l1).add ((continuousAt_const.sub hVc).mul l3))).add
      (continuousAt_id.mul ((hVc.mul l2).add ((continuousAt_const.sub hVc).mul l4)))
  intro x y hx hy
  have hopt' : ∀ β : Fin M → ℝ, (∀ x, 0 < β x) → ∑ x, β x = 1 → ∃ y, y ≠ xstar ∧
      ∀ x, x ≠ xstar → G β y ≤ G α x := by
    intro β hβ hβ1
    have hS : (univ.erase xstar).Nonempty := ⟨x, mem_erase.2 ⟨hx, mem_univ x⟩⟩
    obtain ⟨x0, hx0S, hx0⟩ := exists_min_image (univ.erase xstar) (G α) hS
    have hx0n := ne_of_mem_erase hx0S
    obtain ⟨y, hy, hle⟩ := hopt β hβ hβ1 x0 hx0n
    refine ⟨y, hy, fun x hx => ?_⟩
    rw [hinf β hβ y hy, hinf α hα x0 hx0n] at hle
    have hG0 : 0 ≤ G α x0 := hFnn _ _ _ _ (hα _).le (hα _).le
      (hV01 _ _ _)
    exact ((ENNReal.ofReal_le_ofReal_iff hG0).1 hle).trans (hx0 x (mem_erase.2 ⟨hx, mem_univ x⟩))
  rw [hinf α hα x hx, hinf α hα y hy,
    optimal_individual_balance_of_strictMono G xstar α hα hα1 hloc hmono hcont hopt' x y hx hy]


