-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_7_informativeness_monotone
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:43.840611+00:00
-- url     : https://prove2.me/submissions/5a14a2d1-bc22-492e-8ebe-32b60e375d29

import Mathlib
import Definitions.hex_cd.hex_a6.Def_AnalystRanking_Revelation_informativeness

open AnalystRanking.Revelation

noncomputable section

namespace RankingProof

-- The two state masses in an observation, its variance contribution, and its posterior.
private def cost (a d : ℝ) := a * d / (a + d)
private def post (a d : ℝ) := a / (a + d)
private def score (p u v : ℝ) := (1 - p)^2 * u + p^2 * v

private lemma post_eq {a d : ℝ} (h : 0 < a + d) :
    (a + d) * post a d = a := by
  unfold post
  field_simp

private lemma cost_deriv {f g : ℝ → ℝ} {x t u v : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f (u / t) x) (hg : HasDerivAt g (v / t) x)
    (h : 0 < f x + g x) :
    HasDerivAt (fun z => cost (f z) (g z)) (score (post (f x) (g x)) u v / t) x := by
  refine ((hf.mul hg).div (hf.add hg) h.ne').congr_deriv ?_
  simp only [Pi.mul_apply, Pi.add_apply, score, post]
  field_simp
  ring

-- The scaled changes in the three cells HH, HL (= LH), LL.
private def da (b a m : ℝ) := 2 * ((1 - b) * a - b * m)
private def dm (b a m c : ℝ) := -(1 - b) * a + m - b * c
private def dc (b m c : ℝ) := 2 * (b * c - (1 - b) * m)

private lemma dissipation (b a m c d n f p r s : ℝ)
    (hp : (a + d) * p = a) (hr : (m + n) * r = m) (hs : (c + f) * s = c) :
    score p (da b a m) (da b d n) + 2 * score r (dm b a m c) (dm b d n f) +
      score s (dc b m c) (dc b n f) =
    -2 * (((1 - b) * (a + d) + b * (m + n)) * (p - r)^2 +
          ((1 - b) * (m + n) + b * (c + f)) * (r - s)^2) := by
  unfold score da dm dc
  linear_combination 4 * (1 - b) * (p - r) * hp +
    4 * (b * (r - p) + (1 - b) * (r - s)) * hr + 4 * b * (s - r) * hs

private lemma slope_neg {b a m c d n f t : ℝ} (hb : 0 ≤ b) (hb' : b < 1)
    (ht : 0 < t) (ha : 0 < a + d) (hm : 0 < m + n) (hc : 0 < c + f)
    (hsep : post c f < post a d) :
    score (post a d) (da b a m) (da b d n) / t +
      2 * (score (post m n) (dm b a m c) (dm b d n f) / t) +
      score (post c f) (dc b m c) (dc b n f) / t < 0 := by
  rw [← mul_div_assoc, ← add_div, ← add_div,
    dissipation _ _ _ _ _ _ _ _ _ _ (post_eq ha) (post_eq hm) (post_eq hc)]
  apply div_neg_of_neg_of_pos _ ht
  apply mul_neg_of_neg_of_pos (by norm_num)
  have hb1 := sub_pos.mpr hb'
  by_cases h : post a d = post m n
  · have h' : 0 < post m n - post c f := sub_pos.mpr (h ▸ hsep)
    positivity
  · have h' := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    positivity

-- u, w, w, v are the signal cell probabilities in a given state,
-- k its prior weight, x and b the two high-report probabilities.
private def A (k u v w b x : ℝ) := k * (u * x^2 + 2 * w * x * b + v * b^2)
private def M (k u v w b x : ℝ) :=
  k * (u * x * (1 - x) + w * x * (1 - b) + w * b * (1 - x) + v * b * (1 - b))
private def C (k u v w b x : ℝ) :=
  k * (u * (1 - x)^2 + 2 * w * (1 - x) * (1 - b) + v * (1 - b)^2)

private lemma cells_deriv (k u v w b x : ℝ) (hx : b < x) :
    HasDerivAt (A k u v w b) (da b (A k u v w b x) (M k u v w b x) / (x - b)) x ∧
    HasDerivAt (M k u v w b) (dm b (A k u v w b x) (M k u v w b x) (C k u v w b x) /
      (x - b)) x ∧
    HasDerivAt (C k u v w b) (dc b (M k u v w b x) (C k u v w b x) / (x - b)) x := by
  have X := hasDerivAt_id' x
  have Y := X.const_sub 1
  have hne := (sub_pos.mpr hx).ne'
  refine ⟨?_, ?_, ?_⟩
  · refine (((((X.pow 2).const_mul u).add ((X.const_mul (2*w)).mul_const b)).add_const
      (v * b^2)).const_mul k).congr_deriv ?_
    rw [eq_div_iff hne]
    simp only [da, A, M]
    ring
  · refine ((((((X.const_mul u).mul Y).add ((X.const_mul w).mul_const (1-b))).add
      (Y.const_mul (w*b))).add_const (v*b*(1-b))).const_mul k).congr_deriv ?_
    rw [eq_div_iff hne]
    simp only [dm, A, M, C]
    ring
  · refine (((((Y.pow 2).const_mul u).add ((Y.const_mul (2*w)).mul_const (1-b))).add_const
      (v * (1-b)^2)).const_mul k).congr_deriv ?_
    rw [eq_div_iff hne]
    simp only [dc, M, C]
    ring

private lemma cells_pos {k u v w b x : ℝ} (hk : 0 < k) (hu : 0 < u) (hv : 0 < v)
    (hw : 0 ≤ w) (hb : 0 ≤ b) (hx : b < x) (hx1 : x ≤ 1) :
    0 < A k u v w b x ∧ 0 ≤ M k u v w b x ∧ 0 < C k u v w b x ∧
      (0 < w ∨ x < 1 ∨ 0 < b → 0 < M k u v w b x) := by
  have hx0 := hb.trans_lt hx
  have hx' := sub_nonneg.mpr hx1
  have hb' := sub_pos.mpr (hx.trans_le hx1)
  unfold A M C
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  rintro (h | h | h)
  · positivity
  · have := sub_pos.mpr h
    positivity
  · positivity

private lemma separation {q u v w b x : ℝ} (hq : 0 < q) (hq' : 0 < 1 - q)
    (huv : v < u) (hb : 0 ≤ b) (hx : b < x) (hx1 : x ≤ 1)
    (ha : 0 < A q u v w b x + A (1-q) v u w b x)
    (hc : 0 < C q u v w b x + C (1-q) v u w b x) :
    post (C q u v w b x) (C (1-q) v u w b x) < post (A q u v w b x) (A (1-q) v u w b x) := by
  have h : 0 < q * (1 - q) * (u - v) * (x - b) :=
    mul_pos (mul_pos (mul_pos hq hq') (sub_pos.mpr huv)) (sub_pos.mpr hx)
  unfold post
  refine lt_trans (b := q) ((div_lt_iff₀ hc).mpr ?_) ((lt_div_iff₀ ha).mpr ?_)
  · unfold C
    have h' := mul_pos h (show 0 < 2 - x - b by linarith)
    linear_combination h'
  · unfold A
    have h' := mul_pos h (show 0 < x + b by linarith)
    linear_combination h'

private def loss (q u v w b x : ℝ) :=
  cost (A q u v w b x) (A (1-q) v u w b x) +
  2 * cost (M q u v w b x) (M (1-q) v u w b x) +
  cost (C q u v w b x) (C (1-q) v u w b x)

private structure Params (q u v w b : ℝ) : Prop where
  hq : 0 < q
  hq' : 0 < 1 - q
  hu : 0 < u
  hv : 0 < v
  huv : v < u
  hw : 0 ≤ w
  hb : 0 ≤ b

private lemma loss_facts {q u v w b x : ℝ} (h : Params q u v w b) (hx : b < x) (hx1 : x ≤ 1) :
    0 < loss q u v w b x ∧
      (0 < w ∨ x < 1 ∨ 0 < b → ∃ d : ℝ, d < 0 ∧ HasDerivAt (loss q u v w b) d x) := by
  obtain ⟨ha, hm, hc, hm'⟩ := cells_pos h.hq h.hu h.hv h.hw h.hb hx hx1
  obtain ⟨hd, hn, hf, _⟩ := cells_pos h.hq' h.hv h.hu h.hw h.hb hx hx1
  constructor
  · unfold loss cost
    positivity
  intro he
  have ha' := add_pos ha hd
  have hc' := add_pos hc hf
  have hm'' := add_pos_of_pos_of_nonneg (hm' he) hn
  have ht := sub_pos.mpr hx
  obtain ⟨da₁, dm₁, dc₁⟩ := cells_deriv q u v w b x hx
  obtain ⟨da₂, dm₂, dc₂⟩ := cells_deriv (1-q) v u w b x hx
  have D₁ := cost_deriv ht da₁ da₂ ha'
  have D₂ := cost_deriv ht dm₁ dm₂ hm''
  have D₃ := cost_deriv ht dc₁ dc₂ hc'
  exact ⟨_, slope_neg h.hb (hx.trans_le hx1) ht ha' hm'' hc'
    (separation h.hq h.hq' h.huv h.hb hx hx1 ha' hc'), (D₁.add (D₂.const_mul 2)).add D₃⟩

-- At a null observation the contribution still tends to zero on the probability cone.
private lemma cost_cont {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s)
    (hf' : ∀ z ∈ s, 0 ≤ f z) (hg' : ∀ z ∈ s, 0 ≤ g z) :
    ContinuousOn (fun z => cost (f z) (g z)) s := by
  intro x hx
  by_cases he : f x + g x = 0
  · have hf0 : f x = 0 := by linarith [hf' x hx, hg' x hx]
    have hlim := (hf x hx).tendsto
    rw [hf0] at hlim
    unfold ContinuousWithinAt
    dsimp only
    rw [show cost (f x) (g x) = 0 by simp [cost, hf0]]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact div_nonneg (mul_nonneg (hf' z hz) (hg' z hz)) (add_nonneg (hf' z hz) (hg' z hz))
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz₁ := hf' z hz
      have hz₂ := hg' z hz
      unfold cost
      rcases (add_nonneg hz₁ hz₂).eq_or_lt with h | h
      · rw [← h, div_zero]
        exact hz₁
      · exact (div_le_iff₀ h).mpr (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hz₁) hz₁)
  · exact ((hf x hx).mul (hg x hx)).div ((hf x hx).add (hg x hx)) he

private lemma loss_cont {q u v w b z : ℝ} (h : Params q u v w b) (hz : b < z) :
    ContinuousOn (loss q u v w b) (Set.Icc z 1) := by
  have h₁ (x : ℝ) (hx : x ∈ Set.Icc z 1) :=
    cells_pos h.hq h.hu h.hv h.hw h.hb (hz.trans_le hx.1) hx.2
  have h₂ (x : ℝ) (hx : x ∈ Set.Icc z 1) :=
    cells_pos h.hq' h.hv h.hu h.hw h.hb (hz.trans_le hx.1) hx.2
  have ca := cost_cont (f := A q u v w b) (g := A (1-q) v u w b)
    (by unfold A; fun_prop) (by unfold A; fun_prop)
    (fun x hx => (h₁ x hx).1.le) (fun x hx => (h₂ x hx).1.le)
  have cm := cost_cont (f := M q u v w b) (g := M (1-q) v u w b)
    (by unfold M; fun_prop) (by unfold M; fun_prop)
    (fun x hx => (h₁ x hx).2.1) (fun x hx => (h₂ x hx).2.1)
  have cc := cost_cont (f := C q u v w b) (g := C (1-q) v u w b)
    (by unfold C; fun_prop) (by unfold C; fun_prop)
    (fun x hx => (h₁ x hx).2.2.1.le) (fun x hx => (h₂ x hx).2.2.1.le)
  exact (ca.add (continuousOn_const.mul cm)).add cc

private def rate (q u v w b x : ℝ) := q * (1 - q) / loss q u v w b x - 1

private lemma rate_deriv {q u v w b x : ℝ} (h : Params q u v w b) (hx : b < x) (hx1 : x ≤ 1)
    (he : 0 < w ∨ x < 1 ∨ 0 < b) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt (rate q u v w b) d x := by
  obtain ⟨hp, hd⟩ := loss_facts h hx hx1
  obtain ⟨d, hd, D⟩ := hd he
  refine ⟨_, ?_, ((hasDerivAt_const x (q * (1-q))).div D hp.ne').sub_const 1⟩
  rw [zero_mul, zero_sub]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg (mul_pos h.hq h.hq') hd)) (pow_pos hp 2)

private lemma rate_strict {q u v w b z : ℝ} (h : Params q u v w b) (hz : b < z) :
    StrictMonoOn (rate q u v w b) (Set.Icc z 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc z 1)
  · have hn : ∀ x ∈ Set.Icc z 1, loss q u v w b x ≠ 0 :=
      fun x hx => (loss_facts h (hz.trans_le hx.1) hx.2).1.ne'
    exact (continuousOn_const.div (loss_cont h hz) hn).sub continuousOn_const
  · rw [interior_Icc]
    intro x hx
    obtain ⟨d, hd, D⟩ := rate_deriv h (hz.trans hx.1) hx.2.le (.inr (.inl hx.2))
    exact D.deriv.symm ▸ hd

private def U (γ ρ : ℝ) := γ^2 + ρ * γ * (1 - γ)
private def V (γ ρ : ℝ) := (1 - γ)^2 + ρ * γ * (1 - γ)
private def W (γ ρ : ℝ) := (1 - ρ) * γ * (1 - γ)

private lemma repr_rate (q γ ρ y : ℝ) :
    (fun x => informativeness q γ ρ (x, y)) =
      rate q (U γ ρ) (V γ ρ) (W γ ρ) (1 - y) := by
  funext x
  unfold informativeness rate
  congr 2
  simp only [expPostVar, Fintype.sum_bool, loss, two_mul, ← add_assoc]
  repeat' apply congrArg₂ (· + ·)
  all_goals apply congrArg₂ cost
  all_goals
    dsimp only [A, M, C]
    congr 1
    simp [fcastJoint, sigProb, sigMarg, fprob, U, V, W]
    ring

private lemma reflected (q γ ρ x y : ℝ) :
    informativeness q γ ρ (x, y) = informativeness (1 - q) γ ρ (y, x) := by
  rw [show informativeness q γ ρ (x, y) = _ from congrFun (repr_rate q γ ρ y) x,
    show informativeness (1 - q) γ ρ (y, x) = _ from congrFun (repr_rate (1-q) γ ρ x) y]
  simp only [rate, loss, cost, A, C, M, sub_sub_cancel]
  ring

private lemma along {γ ρ q : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ x y : ℝ, x ≤ 1 → y ≤ 1 → 1 < x + y → ¬ (ρ = 1 ∧ (x, y) = (1, 1)) →
      ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (fun z => informativeness q γ ρ (z, y)) d
        (Set.Icc 0 1) x) ∧
    (∀ x z y : ℝ, z ≤ 1 → y ≤ 1 → 1 < x + y → x < z →
      informativeness q γ ρ (x, y) < informativeness q γ ρ (z, y)) := by
  have hγ0 : 0 < γ := by linarith
  have hγ := sub_pos.mpr hγ2
  have hρ := sub_nonneg.mpr hρ1
  have hp (y : ℝ) (hy : y ≤ 1) : Params q (U γ ρ) (V γ ρ) (W γ ρ) (1 - y) := by
    refine ⟨hq0, sub_pos.mpr hq1, ?_, ?_, ?_, ?_, sub_nonneg.mpr hy⟩
    · unfold U; positivity
    · unfold V; positivity
    · unfold V U; nlinarith
    · unfold W; positivity
  constructor
  · intro x y hx hy hi he
    have h : 0 < W γ ρ ∨ x < 1 ∨ 0 < 1 - y := by
      rcases hρ1.eq_or_lt with hr | hr
      · rcases hx.eq_or_lt with h₁ | h₁
        · right; right
          exact sub_pos.mpr (hy.lt_of_ne (fun h₂ => he ⟨hr, Prod.ext h₁ h₂⟩))
        · exact .inr (.inl h₁)
      · exact .inl (mul_pos (mul_pos (sub_pos.mpr hr) hγ0) hγ)
    obtain ⟨d, hd, D⟩ := rate_deriv (hp y hy) (by linarith : 1 - y < x) hx h
    rw [repr_rate]
    exact ⟨d, hd, D.hasDerivWithinAt⟩
  · intro x z y hz hy hi hx
    have hs := rate_strict (hp y hy) (by linarith : 1 - y < x)
    rw [← repr_rate] at hs
    exact hs ⟨le_rfl, hx.le.trans hz⟩ ⟨hx.le, hz⟩ hx

end RankingProof

open RankingProof

theorem solution (γ ρ q : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    (∀ σ : ℝ × ℝ, 0 ≤ σ.1 → σ.1 ≤ 1 → 0 ≤ σ.2 → σ.2 ≤ 1 → 1 < σ.1 + σ.2 →
      ¬ (ρ = 1 ∧ σ = (1, 1)) →
      (∃ d : ℝ, 0 < d ∧
        HasDerivWithinAt (fun x => informativeness q γ ρ (x, σ.2)) d (Set.Icc 0 1) σ.1) ∧
      (∃ d : ℝ, 0 < d ∧
        HasDerivWithinAt (fun x => informativeness q γ ρ (σ.1, x)) d (Set.Icc 0 1) σ.2)) ∧
    (∀ σ σ' : ℝ × ℝ, 0 ≤ σ.1 → σ'.1 ≤ 1 → 0 ≤ σ.2 → σ'.2 ≤ 1 → 1 < σ.1 + σ.2 →
      σ.1 ≤ σ'.1 → σ.2 ≤ σ'.2 → σ ≠ σ' →
      informativeness q γ ρ σ < informativeness q γ ρ σ') := by
  obtain ⟨dh, sh⟩ := along hγ1 hγ2 hρ0 hρ1 hq0 hq1
  obtain ⟨dl, sl⟩ := along hγ1 hγ2 hρ0 hρ1 (sub_pos.mpr hq1) (by linarith)
  constructor
  · intro σ _ hx _ hy hi he
    refine ⟨dh σ.1 σ.2 hx hy hi he, ?_⟩
    rw [show (fun x => informativeness q γ ρ (σ.1, x)) =
        (fun x => informativeness (1-q) γ ρ (x, σ.1)) from funext (reflected q γ ρ σ.1)]
    apply dl σ.2 σ.1 hy hx (by linarith)
    rintro ⟨hr, h⟩
    exact he ⟨hr, Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)⟩
  · rintro ⟨x, y⟩ ⟨z, w⟩ _ hz _ hw hi hx hy hne
    dsimp only at *
    have step (h : y < w) : informativeness q γ ρ (z, y) < informativeness q γ ρ (z, w) := by
      rw [reflected q γ ρ z y, reflected q γ ρ z w]
      exact sl y w z hw hz (by linarith) h
    rcases hx.eq_or_lt with rfl | h
    · exact step (hy.lt_of_ne (fun h' => hne (Prod.ext rfl h')))
    · have hs := sh x z y hz (hy.trans hw) hi h
      rcases hy.eq_or_lt with rfl | h'
      · exact hs
      · exact hs.trans (step h')

end
