-- Prove2me | solution 1 for BOLDSelect.Balance.balanceTerm_strict_gap_bernoulli
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T18:01:23.266022+00:00
-- url     : https://prove2.me/submissions/576b918f-232b-40b5-b2c9-81819ba509ec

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

lemma bv_mono (a b : ℝ) (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (h : Real.log (a / (1 - a)) < Real.log (b / (1 - b))) : a < b := by
  by_contra hc
  push_neg at hc
  have : b / (1 - b) ≤ a / (1 - a) := by
    rw [div_le_div_iff₀ (by linarith [hb.2]) (by linarith [ha.2])]; nlinarith
  have := Real.log_le_log (div_pos hb.1 (by linarith [hb.2])) this
  linarith

noncomputable def bu_psi (v θ : ℝ) : ℝ := v * Real.log (v / θ) - v + θ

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

lemma bv_K_eq (v θ : ℝ) : bv_K v θ = bu_psi v θ + bu_psi (1 - v) (1 - θ) := by
  unfold bv_K bu_psi; ring

lemma bv_K_up (θ a b : ℝ) (hθ : 0 < θ) (ha : θ ≤ a) (hab : a < b) (hb : b < 1) :
    bv_K a θ < bv_K b θ := by
  rw [bv_K_eq, bv_K_eq]
  have h1 := bu_psi_up θ a b hθ ha hab
  have h2 := bu_psi_down (1 - θ) (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
  linarith

lemma bv_K_down (θ a b : ℝ) (ha0 : 0 < a) (hab : a < b) (hb : b ≤ θ) (hθ : θ < 1) :
    bv_K b θ < bv_K a θ := by
  rw [bv_K_eq, bv_K_eq]
  have h1 := bu_psi_down θ a b ha0 hab hb
  have h2 := bu_psi_up (1 - θ) (1 - b) (1 - a) (by linarith) (by linarith) (by linarith)
  linarith

lemma bv_F_nonneg (t : ℝ × ℝ × ℝ) (hq : 0 < t.2.2 ∧ t.2.2 < 1) (hp : 0 < t.2.1 ∧ t.2.1 < 1) :
    0 ≤ bv_F t :=
  div_nonneg (bv_K_nonneg _ _ (bv_U_mem t).1 hp) (bv_K_nonneg _ _ (bv_U_mem t).1 hq)

lemma bv_Fmono (l l' p q : ℝ) (hl : 0 ≤ l) (hll : l < l') (hl' : l' < 1) (hq : 0 < q)
    (hqp : q < p) (hp1 : p < 1) : bv_F (l, p, q) < bv_F (l', p, q) := by
  have hlg : bv_lg q < bv_lg p := by
    rw [← bv_lg_eq _ ⟨hq, by linarith⟩, ← bv_lg_eq _ ⟨by linarith, hp1⟩]
    apply Real.log_lt_log (div_pos hq (by linarith))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hw : bv_w (l', p, q) < bv_w (l, p, q) := by
    unfold bv_w; dsimp only; nlinarith
  have hwp : bv_w (l, p, q) ≤ bv_lg p := by unfold bv_w; dsimp only; nlinarith
  have hwq : bv_lg q ≤ bv_w (l', p, q) := by unfold bv_w; dsimp only; nlinarith
  obtain ⟨hU, hUl⟩ := bv_U_mem (l, p, q)
  obtain ⟨hU', hUl'⟩ := bv_U_mem (l', p, q)
  set U := bv_U (l, p, q) with hUd
  set U' := bv_U (l', p, q) with hUd'
  have hUU : U' < U := bv_mono U' U hU' hU (by rw [hUl, hUl']; exact hw)
  have hUp : U ≤ p := by
    by_contra h
    push_neg at h
    have := bv_mono p U ⟨by linarith, hp1⟩ hU
    have h2 : Real.log (U / (1 - U)) ≤ Real.log (p / (1 - p)) := by
      rw [hUl, bv_lg_eq _ ⟨by linarith, hp1⟩]; exact hwp
    have h3 : Real.log (p / (1 - p)) < Real.log (U / (1 - U)) := by
      apply Real.log_lt_log (div_pos (by linarith) (by linarith))
      rw [div_lt_div_iff₀ (by linarith) (by linarith [hU.2])]; nlinarith
    linarith
  have hUq : q ≤ U' := by
    by_contra h
    push_neg at h
    have h2 : Real.log (q / (1 - q)) ≤ Real.log (U' / (1 - U')) := by
      rw [hUl', bv_lg_eq _ ⟨hq, by linarith⟩]; exact hwq
    have h3 : Real.log (U' / (1 - U')) < Real.log (q / (1 - q)) := by
      apply Real.log_lt_log (div_pos hU'.1 (by linarith [hU'.2]))
      rw [div_lt_div_iff₀ (by linarith [hU'.2]) (by linarith)]; nlinarith
    linarith
  have hne' : U' ≠ q := bv_ne (l', p, q) hq hqp hp1 hl'
  have hne : U ≠ q := bv_ne (l, p, q) hq hqp hp1 (by linarith)
  have hd' : 0 < bv_K U' q := bv_K_pos _ _ hU' ⟨hq, by linarith⟩ hne'
  have hd : 0 < bv_K U q := bv_K_pos _ _ hU ⟨hq, by linarith⟩ hne
  have hn : 0 ≤ bv_K U p := bv_K_nonneg _ _ hU ⟨by linarith, hp1⟩
  have h1 : bv_K U p < bv_K U' p := bv_K_down p U' U hU'.1 hUU hUp hp1
  have h2 : bv_K U' q < bv_K U q := bv_K_up q U' U hq hUq hUU hU.2
  show bv_K U p / bv_K U q < bv_K U' p / bv_K U' q
  rw [div_lt_div_iff₀ hd hd']
  calc bv_K U p * bv_K U' q ≤ bv_K U p * bv_K U q :=
        mul_le_mul_of_nonneg_left h2.le hn
    _ < bv_K U' p * bv_K U q := mul_lt_mul_of_pos_right h1 hd

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (hμx : μx < 1) (l0 l1 : ℝ)
    (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∀ δ > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ : Fin M → ℝ),
      θ x ∈ Icc (μx - r) (μx + r) → θ y ∈ Icc (μy - r) (μy + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      (N y : ℝ) / (N x + N y) + δ ≤ (N' y : ℝ) / (N' x + N' y) →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) +
          ENNReal.ofReal η ≤
        rateE Fam x (root Fam N' θ x y) (θ x) / rateE Fam y (root Fam N' θ x y) (θ y) := by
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
  refine ⟨r, hr0, fun δ hδ => ?_⟩
  set B : Set (ℝ × ℝ) := Icc (μx - r) (μx + r) ×ˢ Icc (μy - r) (μy + r) with hB
  set S : Set (ℝ × ℝ × ℝ × ℝ) := (Icc l0 l1 ×ˢ (Icc l0 l1 ×ˢ B)) ∩ {s | s.1 + δ ≤ s.2.1} with hS
  have hSc : IsCompact S := by
    apply IsCompact.inter_right (isCompact_Icc.prod (isCompact_Icc.prod
      (isCompact_Icc.prod isCompact_Icc)))
    exact isClosed_le (continuous_fst.add continuous_const) (continuous_fst.comp continuous_snd)
  have hSp : ∀ s ∈ S, 0 < s.2.2.2 ∧ s.2.2.2 < s.2.2.1 ∧ s.2.2.1 < 1 ∧ 0 < s.1 ∧
      s.1 + δ ≤ s.2.1 ∧ s.2.1 < 1 := by
    intro s hs
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hs
    exact ⟨by linarith [h4.1], by linarith [h4.2, h3.1], by linarith [h3.2], by linarith [h1.1],
      h5, by linarith [h2.2]⟩
  set H : ℝ × ℝ × ℝ × ℝ → ℝ := fun s => bv_F s.2 - bv_F (s.1, s.2.2) with hH
  have hHc : ContinuousOn H S := by
    intro s hs
    obtain ⟨a1, a2, a0, a3, a4, a5⟩ := hSp s hs
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.sub
    · exact ContinuousAt.comp (f := fun s : ℝ × ℝ × ℝ × ℝ => s.2)
        (bv_cont s.2 a1 a2 a0 a5) continuous_snd.continuousAt
    · exact ContinuousAt.comp (f := fun s : ℝ × ℝ × ℝ × ℝ => (s.1, s.2.2))
        (bv_cont (s.1, s.2.2) a1 a2 a0 (by dsimp only; linarith))
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt
  have hHpos : ∀ s ∈ S, 0 < H s := by
    intro s hs
    obtain ⟨a1, a2, a0, a3, a4, a5⟩ := hSp s hs
    have := bv_Fmono s.1 s.2.1 s.2.2.1 s.2.2.2 a3.le (by linarith) a5 a1 a2 a0
    simp only [hH]
    linarith
  obtain ⟨η, hη, hηS⟩ : ∃ η > 0, ∀ s ∈ S, η ≤ H s := by
    by_cases hne : S.Nonempty
    · obtain ⟨s0, hs0, hmin⟩ := hSc.exists_isMinOn hne hHc
      exact ⟨H s0, hHpos s0 hs0, fun s hs => hmin hs⟩
    · refine ⟨1, one_pos, fun s hs => absurd ⟨s, hs⟩ hne⟩
  refine ⟨η, hη, fun N N' θ h1 h2 h5 h6 h7 => ?_⟩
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
  have hθx : θ x < 1 := by linarith [h1.2]
  have hθx0 : 0 < θ x := by linarith [h1.1]
  have hθy : 0 < θ y := by linarith [h2.1]
  have hyx : θ y < θ x := by linarith [h2.2, h1.1]
  rw [bv_val Fam hFam N θ x y hθy hyx hθx a1 a2, bv_val Fam hFam N' θ x y hθy hyx hθx b1 b2]
  have hs : ((N y : ℝ) / (N x + N y), (N' y : ℝ) / (N' x + N' y), θ x, θ y) ∈ S :=
    ⟨⟨h5, h6, h1, h2⟩, h7⟩
  have hle := hηS _ hs
  simp only [hH] at hle
  have h0 := bv_F_nonneg ((N y : ℝ) / (N x + N y), θ x, θ y) ⟨hθy, by linarith⟩ ⟨hθx0, hθx⟩
  rw [← ENNReal.ofReal_add h0 hη.le]
  exact ENNReal.ofReal_le_ofReal (by linarith)


