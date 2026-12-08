-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_uniform_continuity_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:01:23.293162+00:00
-- url     : https://prove2.me/submissions/11cfc916-9446-40ce-adf7-1762655b2587

import Theorems.hex_bd.hex_a1.Thm_BOLDSelect_Balance_root_bernoulli
import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

lemma bv_part (v t : ℝ) (hv : 0 < v) (ht : 0 < t) : v * Real.log (t / v) ≤ t - v := by
  have h := Real.log_le_sub_one_of_pos (div_pos ht hv)
  have h2 : v * Real.log (t / v) ≤ v * (t / v - 1) := mul_le_mul_of_nonneg_left h hv.le
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_part_lt (v t : ℝ) (hv : 0 < v) (ht : 0 < t) (hne : v ≠ t) :
    v * Real.log (t / v) < t - v := by
  have hne1 : t / v ≠ 1 := by rw [Ne, div_eq_one_iff_eq hv.ne']; exact fun h => hne h.symm
  have h := Real.log_lt_sub_one_of_pos (div_pos ht hv) hne1
  have h2 : v * Real.log (t / v) < v * (t / v - 1) := mul_lt_mul_of_pos_left h hv
  have e2 : v * (t / v - 1) = t - v := by field_simp
  linarith

lemma bv_flip (a b : ℝ) (_ha : 0 < a) (_hb : 0 < b) : Real.log (a / b) = - Real.log (b / a) := by
  rw [← Real.log_inv, inv_div]

lemma bv_K_nonneg (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) :
    0 ≤ v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part v t hv.1 ht.1
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_K_pos (v t : ℝ) (hv : 0 < v ∧ v < 1) (ht : 0 < t ∧ t < 1) (hne : v ≠ t) :
    0 < v * Real.log (v / t) + (1 - v) * Real.log ((1 - v) / (1 - t)) := by
  have h1 := bv_part_lt v t hv.1 ht.1 hne
  have h2 := bv_part (1 - v) (1 - t) (by linarith [hv.2]) (by linarith [ht.2])
  rw [bv_flip _ _ ht.1 hv.1] at h1
  rw [bv_flip _ _ (by linarith [ht.2]) (by linarith [hv.2])] at h2
  linarith

lemma bv_logit (L U : ℝ) (hU : U = (1 + Real.exp (-L))⁻¹) :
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

lemma bv_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x : Fin M) (v θ : ℝ) (hv : 0 < v ∧ v < 1) (hθ : 0 < θ ∧ θ < 1) :
    rateE Fam x v θ =
      ENNReal.ofReal (v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))) := by
  unfold rateE
  rw [rateI_bernoulli Fam hFam x v θ hv hθ]
  exact EReal.real_coe_toENNReal _

noncomputable def bv_lg (p : ℝ) : ℝ := Real.log p - Real.log (1 - p)

noncomputable def bv_w (t : ℝ × ℝ × ℝ) : ℝ := (1 - t.1) * bv_lg t.2.1 + t.1 * bv_lg t.2.2

noncomputable def bv_U (t : ℝ × ℝ × ℝ) : ℝ := 1 / (1 + Real.exp (-(bv_w t)))

noncomputable def bv_K (v θ : ℝ) : ℝ := v * Real.log (v / θ) + (1 - v) * Real.log ((1 - v) / (1 - θ))

noncomputable def bv_F (t : ℝ × ℝ × ℝ) : ℝ := bv_K (bv_U t) t.2.1 / bv_K (bv_U t) t.2.2

lemma bv_U_mem (t : ℝ × ℝ × ℝ) : (0 < bv_U t ∧ bv_U t < 1) ∧ Real.log (bv_U t / (1 - bv_U t)) = bv_w t :=
  bv_logit (bv_w t) (bv_U t) (by unfold bv_U; rw [one_div])

lemma bv_lg_eq (p : ℝ) (hp : 0 < p ∧ p < 1) : Real.log (p / (1 - p)) = bv_lg p := by
  unfold bv_lg; rw [Real.log_div hp.1.ne' (by linarith [hp.2])]

lemma bv_ne (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hqp : t.2.2 < t.2.1) (hp1 : t.2.1 < 1)
    (hl : t.1 < 1) : bv_U t ≠ t.2.2 := by
  intro h
  have h1 := (bv_U_mem t).2
  rw [h, bv_lg_eq _ ⟨hq, by linarith⟩] at h1
  have hlt : bv_lg t.2.2 < bv_lg t.2.1 := by
    rw [← bv_lg_eq _ ⟨hq, by linarith⟩, ← bv_lg_eq _ ⟨by linarith, hp1⟩]
    apply Real.log_lt_log (div_pos hq (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  unfold bv_w at h1
  have : (1 - t.1) * (bv_lg t.2.1 - bv_lg t.2.2) = 0 := by linarith
  rcases mul_eq_zero.mp this with h2 | h2
  · linarith
  · linarith

lemma bv_cont (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2) (hqp : t.2.2 < t.2.1) (hp1 : t.2.1 < 1)
    (hl : t.1 < 1) : ContinuousAt bv_F t := by
  have hp0 : t.2.1 ≠ 0 := by linarith
  have hq0 : t.2.2 ≠ 0 := hq.ne'
  have hp10 : 1 - t.2.1 ≠ 0 := by linarith
  have hq10 : 1 - t.2.2 ≠ 0 := by linarith
  have hp : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.1) t :=
    (continuous_fst.comp continuous_snd).continuousAt
  have hq' : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.2.2) t :=
    (continuous_snd.comp continuous_snd).continuousAt
  have hf : ContinuousAt (fun s : ℝ × ℝ × ℝ => s.1) t := continuous_fst.continuousAt
  have hlp : ContinuousAt (fun s : ℝ × ℝ × ℝ => bv_lg s.2.1) t :=
    (hp.log hp0).sub ((continuousAt_const.sub hp).log hp10)
  have hlq : ContinuousAt (fun s : ℝ × ℝ × ℝ => bv_lg s.2.2) t :=
    (hq'.log hq0).sub ((continuousAt_const.sub hq').log hq10)
  have hw : ContinuousAt bv_w t := ((continuousAt_const.sub hf).mul hlp).add (hf.mul hlq)
  have hden : 1 + Real.exp (-(bv_w t)) ≠ 0 := by positivity
  have hU : ContinuousAt bv_U t := continuousAt_const.div (continuousAt_const.add hw.neg.rexp) hden
  obtain ⟨⟨hU0, hU1⟩, -⟩ := bv_U_mem t
  have hK : ∀ (g : ℝ × ℝ × ℝ → ℝ), ContinuousAt g t → 0 < g t → g t < 1 →
      ContinuousAt (fun s => bv_K (bv_U s) (g s)) t := by
    intro g hg hg0 hg1
    exact (hU.mul ((hU.div hg hg0.ne').log (div_ne_zero hU0.ne' hg0.ne'))).add
      ((continuousAt_const.sub hU).mul (((continuousAt_const.sub hU).div
        (continuousAt_const.sub hg) (show (1 : ℝ) - g t ≠ 0 by linarith)).log
        (div_ne_zero (show (1 : ℝ) - bv_U t ≠ 0 by linarith) (show (1 : ℝ) - g t ≠ 0 by linarith))))
  have hd : bv_K (bv_U t) t.2.2 ≠ 0 :=
    (bv_K_pos _ _ ⟨hU0, hU1⟩ ⟨hq, by linarith⟩ (bv_ne t hq hqp hp1 hl)).ne'
  exact (hK _ hp (by linarith) hp1).div (hK _ hq' hq (by linarith)) hd

lemma bv_val {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : Fin M → ℕ) (θ : Fin M → ℝ) (x y : Fin M) (hθy : 0 < θ y)
    (hyx : θ y < θ x) (hθx : θ x < 1) (hNx : 0 < N x) (hNy : 0 < N y) :
    rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) =
      ENNReal.ofReal (bv_F ((N y : ℝ) / (N x + N y), θ x, θ y)) := by
  have hAB : (0 : ℝ) < (N x : ℝ) + N y := by positivity
  have hr := root_bernoulli Fam hFam N θ x y hNx hNy ⟨by linarith, hθx⟩ ⟨hθy, by linarith⟩
  set t : ℝ × ℝ × ℝ := ((N y : ℝ) / (N x + N y), θ x, θ y) with ht
  have hw : ((N x : ℝ) * (Real.log (θ x) - Real.log (1 - θ x)) +
      (N y : ℝ) * (Real.log (θ y) - Real.log (1 - θ y))) / ((N x : ℝ) + (N y : ℝ)) = bv_w t := by
    rw [ht]; unfold bv_w bv_lg; dsimp only; field_simp; ring
  have hrU : root Fam N θ x y = bv_U t := by rw [hr, hw]; rfl
  have hl : t.1 < 1 := by
    rw [ht]; dsimp only
    rw [div_lt_one hAB]; have : (0 : ℝ) < N x := by exact_mod_cast hNx
    linarith
  have hne := bv_ne t hθy hyx hθx hl
  obtain ⟨hU, -⟩ := bv_U_mem t
  rw [hrU, bv_rate Fam hFam x _ _ hU ⟨by linarith, hθx⟩, bv_rate Fam hFam y _ _ hU ⟨hθy, by linarith⟩,
    ← ENNReal.ofReal_div_of_pos (bv_K_pos _ _ hU ⟨hθy, by linarith⟩ hne)]
  rfl

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (hμx : μx < 1) (l0 l1 : ℝ)
    (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∀ ε > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ θ' : Fin M → ℝ),
      θ x ∈ Icc (μx - r) (μx + r) → θ y ∈ Icc (μy - r) (μy + r) →
      θ' x ∈ Icc (μx - r) (μx + r) → θ' y ∈ Icc (μy - r) (μy + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      |(N y : ℝ) / (N x + N y) - (N' y : ℝ) / (N' x + N' y)| < η →
      |θ x - θ' x| < η → |θ y - θ' y| < η →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) ≤
        rateE Fam x (root Fam N' θ' x y) (θ' x) / rateE Fam y (root Fam N' θ' x y) (θ' y) +
          ENNReal.ofReal ε := by
  set r : ℝ := min (min μy (1 - μx)) (μx - μy) / 3 with hr
  have hm := lt_min (lt_min hμy (sub_pos.mpr hμx)) (sub_pos.mpr hxy)
  have hr0 : 0 < r := by rw [hr]; exact div_pos hm (by norm_num)
  have hmin1 : min (min μy (1 - μx)) (μx - μy) ≤ μy :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hmin2 : min (min μy (1 - μx)) (μx - μy) ≤ 1 - μx :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hmin3 : min (min μy (1 - μx)) (μx - μy) ≤ μx - μy := min_le_right _ _
  have hr1 : r < μy := by rw [hr]; linarith
  have hr2 : 2 * r < μx - μy := by rw [hr]; linarith
  have hr3 : r < 1 - μx := by rw [hr]; linarith
  set K : Set (ℝ × ℝ × ℝ) := Icc l0 l1 ×ˢ (Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r))
    with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKp : ∀ t ∈ K, 0 < t.2.2 ∧ t.2.2 < t.2.1 ∧ t.2.1 < 1 ∧ t.1 < 1 := by
    intro t ht
    rw [hK] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    exact ⟨by linarith [h3.1], by linarith [h3.2, h2.1], by linarith [h2.2], by linarith [h1.2]⟩
  have hcont : ContinuousOn bv_F K := fun t ht =>
    (bv_cont t (hKp t ht).1 (hKp t ht).2.1 (hKp t ht).2.2.1 (hKp t ht).2.2.2).continuousWithinAt
  have huc := Metric.uniformContinuousOn_iff.mp (hKc.uniformContinuousOn_of_continuous hcont)
  refine ⟨r, hr0, fun ε hε => ?_⟩
  obtain ⟨η, hη, hδ⟩ := huc ε hε
  refine ⟨η, hη, fun N N' θ θ' h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_⟩
  have hpos : ∀ (K : Fin M → ℕ), (K y : ℝ) / (K x + K y) ∈ Icc l0 l1 → 0 < K x ∧ 0 < K y := by
    intro K hK
    have hy : 0 < K y := by
      by_contra h
      have h0 : K y = 0 := by omega
      rw [h0] at hK; simp at hK; linarith [hK.1]
    refine ⟨?_, hy⟩
    by_contra h
    have h0 : K x = 0 := by omega
    have hy' : (K y : ℝ) ≠ 0 := by exact_mod_cast hy.ne'
    rw [h0, Nat.cast_zero, zero_add, div_self hy'] at hK
    linarith [hK.2]
  obtain ⟨a1, a2⟩ := hpos N h5
  obtain ⟨b1, b2⟩ := hpos N' h6
  rw [bv_val Fam hFam N θ x y (by linarith [h2.1]) (by linarith [h2.2, h1.1]) (by linarith [h1.2])
      a1 a2,
    bv_val Fam hFam N' θ' x y (by linarith [h4.1]) (by linarith [h4.2, h3.1]) (by linarith [h3.2])
      b1 b2]
  have hd := hδ ((N y : ℝ) / (N x + N y), θ x, θ y) ⟨h5, h1, h2⟩
    ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y) ⟨h6, h3, h4⟩ (by
    rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt h7 (max_lt h8 h9))
  rw [Real.dist_eq, abs_sub_lt_iff] at hd
  calc ENNReal.ofReal (bv_F ((N y : ℝ) / (N x + N y), θ x, θ y))
      ≤ ENNReal.ofReal (bv_F ((N' y : ℝ) / (N' x + N' y), θ' x, θ' y) + ε) :=
        ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ _ := ENNReal.ofReal_add_le


