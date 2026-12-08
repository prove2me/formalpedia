-- Prove2me | solution 1 for BOLDSelect.Balance.bernoulli_pairwise_rate_unique_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T16:09:51.837879+00:00
-- url     : https://prove2.me/submissions/32f5b232-a4bf-4593-bc71-f8bd379edadc

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma ub_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma ub_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma ub_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma ub_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := ub_part v t hv.1 ht.1
  have h2 := ub_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [ub_flip _ _ ht.1 hv.1] at h1
  rw [ub_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma ub_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := ub_part_lt v t hv.1 ht.1 hne
  have h2 := ub_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [ub_flip _ _ ht.1 hv.1] at h1
  rw [ub_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma ub_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
    (0 < U ∧ U < 1) ∧ Real.log (U / (1 - U)) = L := by
  have he : 0 < Real.exp (-L) := Real.exp_pos _
  have hd : 0 < 1 + Real.exp (-L) := by linarith
  have hU0 : 0 < U := by rw [hU]; exact inv_pos.2 hd
  have hU1 : U < 1 := by rw [hU]; exact inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨⟨hU0, hU1⟩, ?_⟩
  have h1 : U / (1 - U) = Real.exp L := by
    have hm : Real.exp (-L) * Real.exp L = 1 := by rw [← Real.exp_add]; simp
    rw [hU, div_eq_iff (by rw [← hU]; linarith)]
    field_simp
    linear_combination -hm
  rw [h1, Real.log_exp]

lemma ub_mono (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Real.log (a / (1 - a)) < Real.log (b / (1 - b))) : a < b := by
  by_contra hc
  push_neg at hc
  have : b / (1 - b) ≤ a / (1 - a) := by
    rw [div_le_div_iff₀ (by linarith [hb.2]) (by linarith [ha.2])]; nlinarith
  have := Real.log_le_log (div_pos hb.1 (by linarith [hb.2])) this
  linarith

lemma ub_min (A B p1 p2 v U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hv : 0 < v ∧ v < 1) (hU : 0 < U ∧ U < 1)
    (hroot : (A + B) * Real.log (U / (1 - U)) =
      A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) :
    A * (U * Real.log (U / p1) + (1 - U) * Real.log ((1 - U) / (1 - p1))) +
        B * (U * Real.log (U / p2) + (1 - U) * Real.log ((1 - U) / (1 - p2))) ≤
      A * (v * Real.log (v / p1) + (1 - v) * Real.log ((1 - v) / (1 - p1))) +
        B * (v * Real.log (v / p2) + (1 - v) * Real.log ((1 - v) / (1 - p2))) := by
  have hK := ub_K_nonneg v U hv hU
  have q1 : 0 < 1 - p1 := by linarith [h1.2]
  have q2 : 0 < 1 - p2 := by linarith [h2.2]
  have qv : 0 < 1 - v := by linarith [hv.2]
  have qU : 0 < 1 - U := by linarith [hU.2]
  rw [Real.log_div hU.1.ne' qU.ne', Real.log_div h1.1.ne' q1.ne',
    Real.log_div h2.1.ne' q2.ne'] at hroot
  rw [Real.log_div hv.1.ne' hU.1.ne', Real.log_div qv.ne' qU.ne'] at hK
  rw [Real.log_div hU.1.ne' h1.1.ne', Real.log_div hU.1.ne' h2.1.ne',
    Real.log_div qU.ne' q1.ne', Real.log_div qU.ne' q2.ne',
    Real.log_div hv.1.ne' h1.1.ne', Real.log_div hv.1.ne' h2.1.ne',
    Real.log_div qv.ne' q1.ne', Real.log_div qv.ne' q2.ne']
  have e : (A * (v * (Real.log v - Real.log p1) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p1))) +
        B * (v * (Real.log v - Real.log p2) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p2)))) -
      (A * (U * (Real.log U - Real.log p1) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p1))) +
        B * (U * (Real.log U - Real.log p2) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p2)))) =
      (A + B) * (v * (Real.log v - Real.log U) + (1 - v) * (Real.log (1 - v) - Real.log (1 - U))) := by
    linear_combination (v - U) * hroot
  nlinarith [mul_nonneg (add_pos hA hB).le hK]

lemma ub_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (v θ : ℝ) (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x v θ =
      ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
  unfold rateE
  rw [rateI_bernoulli Fam hFam x v θ hv hθ]
  exact EReal.real_coe_toENNReal _

lemma ub_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (γ : Fin M → ℝ)
    (hγ : ∀ x, 0 < γ x) (v : ℝ) (hv : 0 < v ∧ v < 1) :
    ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (p w) =
      ENNReal.ofReal (γ xstar * (v * Real.log (v / p xstar) + (1 - v) * Real.log ((1 - v) / (1 - p xstar))) +
        γ w * (v * Real.log (v / p w) + (1 - v) * Real.log ((1 - v) / (1 - p w)))) := by
  have h1 := ub_K_nonneg v _ hv (hp xstar)
  have h2 := ub_K_nonneg v _ hv (hp w)
  have := hγ xstar; have := hγ w
  rw [ub_rate Fam hFam xstar v _ hv (hp _), ub_rate Fam hFam w v _ hv (hp _),
    ← ENNReal.ofReal_mul (hγ _).le, ← ENNReal.ofReal_mul (hγ _).le,
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma ub_between (A B p1 p2 U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hlt : p2 < p1)
    (hU : U = (1 + Real.exp (-((A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) /
      (A + B))))⁻¹) :
    (0 < U ∧ U < 1) ∧ p2 < U ∧ U < p1 := by
  obtain ⟨hU01, hlog⟩ := ub_logit _ U hU
  refine ⟨hU01, ?_, ?_⟩
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply ub_mono _ _ h2 hU01
    rw [hlog, lt_div_iff₀ (by linarith)]; nlinarith
  · have hl : Real.log (p2 / (1 - p2)) < Real.log (p1 / (1 - p1)) := by
      apply Real.log_lt_log (div_pos h2.1 (by linarith [h2.2]))
      rw [div_lt_div_iff₀ (by linarith [h2.2]) (by linarith [h1.2])]; nlinarith
    apply ub_mono _ _ hU01 h1
    rw [hlog, div_lt_iff₀ (by linarith)]; nlinarith

lemma ub_inf {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (hw : p w < p xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) (U : ℝ)
    (hU : U = (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ w * Real.log (p w / (1 - p w))) / (γ xstar + γ w))))⁻¹) :
    (⨅ v ∈ Icc (p w) (p xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
        ENNReal.ofReal (γ w) * rateE Fam w v (p w)) =
      ENNReal.ofReal (γ xstar * (U * Real.log (U / p xstar) + (1 - U) * Real.log ((1 - U) / (1 - p xstar))) +
        γ w * (U * Real.log (U / p w) + (1 - U) * Real.log ((1 - U) / (1 - p w)))) := by
  obtain ⟨hU01, b1, b2⟩ :=
    ub_between _ _ _ _ U (hγ xstar) (hγ w) (hp xstar) (hp w) hw hU
  have hroot : (γ xstar + γ w) * Real.log (U / (1 - U)) =
      γ xstar * Real.log (p xstar / (1 - p xstar)) + γ w * Real.log (p w / (1 - p w)) := by
    rw [(ub_logit _ U hU).2]
    have : γ xstar + γ w ≠ 0 := by have := hγ xstar; have := hγ w; linarith
    field_simp
  apply le_antisymm
  · refine le_trans (iInf₂_le U ⟨b1.le, b2.le⟩) ?_
    rw [ub_val Fam hFam p hp xstar w γ hγ U hU01]
  · refine le_iInf₂ fun v hv => ?_
    have hv01 : 0 < v ∧ v < 1 :=
      ⟨lt_of_lt_of_le (hp w).1 hv.1, lt_of_le_of_lt hv.2 (hp xstar).2⟩
    rw [ub_val Fam hFam p hp xstar w γ hγ v hv01]
    exact ENNReal.ofReal_le_ofReal
      (ub_min _ _ _ _ v U (hγ xstar) (hγ w) (hp xstar) (hp w) hv01 hU01 hroot)

lemma ub_min_strict (A B p1 p2 v U : ℝ) (hA : 0 < A) (hB : 0 < B) (h1 : 0 < p1 ∧ p1 < 1)
    (h2 : 0 < p2 ∧ p2 < 1) (hv : 0 < v ∧ v < 1) (hU : 0 < U ∧ U < 1)
    (hroot : (A + B) * Real.log (U / (1 - U)) =
      A * Real.log (p1 / (1 - p1)) + B * Real.log (p2 / (1 - p2))) (hne : v ≠ U) :
    A * (U * Real.log (U / p1) + (1 - U) * Real.log ((1 - U) / (1 - p1))) +
        B * (U * Real.log (U / p2) + (1 - U) * Real.log ((1 - U) / (1 - p2))) <
      A * (v * Real.log (v / p1) + (1 - v) * Real.log ((1 - v) / (1 - p1))) +
        B * (v * Real.log (v / p2) + (1 - v) * Real.log ((1 - v) / (1 - p2))) := by
  have hK := ub_K_pos v U hv hU hne
  have q1 : 0 < 1 - p1 := by linarith [h1.2]
  have q2 : 0 < 1 - p2 := by linarith [h2.2]
  have qv : 0 < 1 - v := by linarith [hv.2]
  have qU : 0 < 1 - U := by linarith [hU.2]
  rw [Real.log_div hU.1.ne' qU.ne', Real.log_div h1.1.ne' q1.ne',
    Real.log_div h2.1.ne' q2.ne'] at hroot
  rw [Real.log_div hv.1.ne' hU.1.ne', Real.log_div qv.ne' qU.ne'] at hK
  rw [Real.log_div hU.1.ne' h1.1.ne', Real.log_div hU.1.ne' h2.1.ne',
    Real.log_div qU.ne' q1.ne', Real.log_div qU.ne' q2.ne',
    Real.log_div hv.1.ne' h1.1.ne', Real.log_div hv.1.ne' h2.1.ne',
    Real.log_div qv.ne' q1.ne', Real.log_div qv.ne' q2.ne']
  have e : (A * (v * (Real.log v - Real.log p1) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p1))) +
        B * (v * (Real.log v - Real.log p2) + (1 - v) * (Real.log (1 - v) - Real.log (1 - p2)))) -
      (A * (U * (Real.log U - Real.log p1) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p1))) +
        B * (U * (Real.log U - Real.log p2) + (1 - U) * (Real.log (1 - U) - Real.log (1 - p2)))) =
      (A + B) * (v * (Real.log v - Real.log U) + (1 - v) * (Real.log (1 - v) - Real.log (1 - U))) := by
    linear_combination (v - U) * hroot
  nlinarith [mul_pos (add_pos hA hB) hK]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (hw : p w < p xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) :
    let U := (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ w * Real.log (p w / (1 - p w))) / (γ xstar + γ w))))⁻¹
    U ∈ Ioo (p w) (p xstar) ∧
      ENNReal.ofReal (γ xstar) * rateE Fam xstar U (p xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w U (p w) =
        (⨅ v ∈ Icc (p w) (p xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (p w)) ∧
      ∀ v ∈ Icc (p w) (p xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v (p w) =
          (⨅ v' ∈ Icc (p w) (p xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v' (p xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v' (p w)) → v = U := by
  intro U
  have hU : U = (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ w * Real.log (p w / (1 - p w))) / (γ xstar + γ w))))⁻¹ := rfl
  obtain ⟨hU01, b1, b2⟩ :=
    ub_between _ _ _ _ U (hγ xstar) (hγ w) (hp xstar) (hp w) hw hU
  have hroot : (γ xstar + γ w) * Real.log (U / (1 - U)) =
      γ xstar * Real.log (p xstar / (1 - p xstar)) + γ w * Real.log (p w / (1 - p w)) := by
    rw [(ub_logit _ U hU).2]
    have : γ xstar + γ w ≠ 0 := by have := hγ xstar; have := hγ w; linarith
    field_simp
  have hinf := ub_inf Fam hFam p hp xstar w hw γ hγ U hU
  refine ⟨⟨b1, b2⟩, by rw [hinf, ub_val Fam hFam p hp xstar w γ hγ U hU01], fun v hv heq => ?_⟩
  have hv01 : 0 < v ∧ v < 1 :=
    ⟨lt_of_lt_of_le (hp w).1 hv.1, lt_of_le_of_lt hv.2 (hp xstar).2⟩
  rw [hinf, ub_val Fam hFam p hp xstar w γ hγ v hv01] at heq
  have hn1 := ub_K_nonneg v _ hv01 (hp xstar)
  have hn2 := ub_K_nonneg v _ hv01 (hp w)
  have hn3 := ub_K_nonneg U _ hU01 (hp xstar)
  have hn4 := ub_K_nonneg U _ hU01 (hp w)
  have := hγ xstar; have := hγ w
  have hEq := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 heq
  by_contra hne
  have := ub_min_strict _ _ _ _ v U (hγ xstar) (hγ w) (hp xstar) (hp w) hv01 hU01 hroot hne
  linarith


