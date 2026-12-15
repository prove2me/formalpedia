-- Prove2me | solution 1 for NetworkDuopoly.Asymmetry.lemma_ec1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T00:25:07.974436+00:00
-- url     : https://prove2.me/submissions/8e9b36c2-340b-43be-87e2-c508af61d846

import Definitions.hex_a8.hex_66.Def_NetworkDuopoly_Asymmetry_bestResponse
import Definitions.hex_1b.hex_1c.Def_NetworkDuopoly_Asymmetry_stationaryCurve

open NetworkDuopoly.Asymmetry

namespace E35

lemma h_strict : StrictMonoOn h (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) < a := ha
  unfold h
  have := Real.log_lt_log ha' hab
  linarith

lemma h_exists (t : ℝ) : ∃ w : ℝ, 0 < w ∧ h w = t := by
  have ha : (0:ℝ) < Real.exp (t - Real.exp t) := Real.exp_pos _
  have hab : Real.exp (t - Real.exp t) ≤ Real.exp t :=
    Real.exp_le_exp.2 (by linarith [Real.exp_pos t])
  have hc : ContinuousOn h (Set.Icc (Real.exp (t - Real.exp t)) (Real.exp t)) := by
    unfold h
    apply ContinuousOn.add continuousOn_id
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    exact (lt_of_lt_of_le ha hx.1).ne'
  have h1 : h (Real.exp (t - Real.exp t)) ≤ t := by
    unfold h; rw [Real.log_exp]; linarith
  have h2 : t ≤ h (Real.exp t) := by
    unfold h; rw [Real.log_exp]; linarith [Real.exp_pos t]
  obtain ⟨w, hw, hwt⟩ := intermediate_value_Icc hab hc ⟨h1, h2⟩
  exact ⟨w, lt_of_lt_of_le ha hw.1, hwt⟩

lemma H_spec (t : ℝ) : 0 < H t ∧ h (H t) = t := by
  obtain ⟨w₀, hw₀, hh₀⟩ := h_exists t
  have hex : ∃ w : ℝ, -1 ≤ w ∧ w * Real.exp w = Real.exp t := by
    refine ⟨w₀, by linarith, ?_⟩
    rw [← hh₀]; unfold h
    rw [Real.exp_add, Real.exp_log hw₀, mul_comm]
  have hH : H t = Classical.choose hex := by
    unfold H AdvanceSales.Pricing.lambertW
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [← hH] at hs
  have hpos : 0 < H t := by
    by_contra hneg
    push Not at hneg
    have : H t * Real.exp (H t) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg (Real.exp_pos _).le
    linarith [hs.2, Real.exp_pos t]
  refine ⟨hpos, ?_⟩
  have := congrArg Real.log hs.2
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at this
  unfold h; linarith

lemma H_pos (t : ℝ) : 0 < H t := (H_spec t).1
lemma h_H (t : ℝ) : h (H t) = t := (H_spec t).2

lemma H_h (t : ℝ) (ht : 0 < t) : H (h t) = t :=
  h_strict.injOn (H_pos _) ht (h_H _)

lemma H_strict : StrictMono H := by
  intro a b hab
  by_contra hn
  push Not at hn
  have : h (H b) ≤ h (H a) := by
    rcases hn.lt_or_eq with hl | he
    · exact (h_strict (H_pos b) (H_pos a) hl).le
    · rw [he]
  rw [h_H, h_H] at this
  linarith

lemma H_surj_log (u : ℝ) : H (Real.exp u + u) = Real.exp u := by
  have := H_h (Real.exp u) (Real.exp_pos u)
  unfold h at this
  rw [Real.log_exp] at this
  exact this

lemma H_cont : Continuous H := by
  have hK : Continuous (fun t => Real.log (H t)) := by
    have hm : Monotone (fun t => Real.log (H t)) := by
      intro a b hab
      exact Real.log_le_log (H_pos a) (H_strict.monotone hab)
    apply hm.continuous_of_surjective
    intro u
    refine ⟨Real.exp u + u, ?_⟩
    simp only [H_surj_log, Real.log_exp]
  have : H = fun t => Real.exp (Real.log (H t)) := by
    funext t; rw [Real.exp_log (H_pos t)]
  rw [this]
  exact Real.continuous_exp.comp hK

lemma h_deriv (t : ℝ) (ht : 0 < t) : HasDerivAt h (1 / t + 1) t := by
  have := (hasDerivAt_id t).add (Real.hasDerivAt_log ht.ne')
  have e : h = id + Real.log := rfl
  rw [e]
  refine this.congr_deriv ?_
  ring

lemma H_deriv (t : ℝ) : HasDerivAt H (H t / (1 + H t)) t := by
  have hp := H_pos t
  have hf := h_deriv (H t) hp
  have hne : (1 / H t + 1) ≠ 0 := by positivity
  have := HasDerivAt.of_local_left_inverse (g := H) H_cont.continuousAt hf hne
    (Filter.Eventually.of_forall h_H)
  refine this.congr_deriv ?_
  field_simp

lemma H_gt (t : ℝ) (ht : t < 1) : t < H t := by
  by_cases h0 : t ≤ 0
  · exact lt_of_le_of_lt h0 (H_pos t)
  push Not at h0
  have : h t < h (H t) := by
    rw [h_H]; unfold h; linarith [Real.log_neg h0 ht]
  by_contra hn
  push Not at hn
  rcases hn.lt_or_eq with hl | he
  · have := h_strict (H_pos t) h0 hl
    linarith
  · rw [he] at this; exact lt_irrefl _ this

lemma H_lt (t : ℝ) (ht : 1 < t) : H t < t := by
  have h0 : 0 < t := by linarith
  have : h (H t) < h t := by
    rw [h_H]; unfold h; linarith [Real.log_pos ht]
  by_contra hn
  push Not at hn
  rcases hn.lt_or_eq with hl | he
  · have := h_strict h0 (H_pos t) hl
    linarith
  · rw [← he] at this; exact lt_irrefl _ this


noncomputable def Dc (α γ x : ℝ) : ℝ :=
  -1 - (1 - γ * x / (H (α - 1 + γ * x) + 1)) / H (α - 1 + γ * x)

noncomputable def Dc' (α γ x : ℝ) : ℝ :=
  γ / (H (α - 1 + γ * x) * (1 + H (α - 1 + γ * x)) ^ 3) *
    (2 * (1 + H (α - 1 + γ * x)) ^ 2 - γ * x * (1 + 2 * H (α - 1 + γ * x)))

lemma Hcomp (α γ x : ℝ) :
    HasDerivAt (fun x => H (α - 1 + γ * x)) (H (α - 1 + γ * x) / (1 + H (α - 1 + γ * x)) * γ) x := by
  have e : HasDerivAt (fun x : ℝ => α - 1 + γ * x) γ x := by
    simpa using ((hasDerivAt_id x).const_mul γ).const_add (α - 1)
  have := HasDerivAt.comp (h₂ := H) (h := fun x : ℝ => α - 1 + γ * x) x (H_deriv (α - 1 + γ * x)) e
  exact this

lemma s_deriv (α γ x : ℝ) :
    HasDerivAt (stationaryCurve α γ) (Dc α γ x) x := by
  have hw := Hcomp α γ x
  have hp := H_pos (α - 1 + γ * x)
  set w := H (α - 1 + γ * x) with hwdef
  have := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).sub
    ((hasDerivAt_id' x).fun_div hw hp.ne')
  have e : stationaryCurve α γ = fun x => 1 - x - x / H (α - 1 + γ * x) := by
    funext y; rfl
  rw [e]
  refine this.congr_deriv ?_
  unfold Dc
  rw [← hwdef]
  field_simp
  ring

lemma deriv_s (α γ : ℝ) : deriv (stationaryCurve α γ) = Dc α γ := by
  funext x; exact (s_deriv α γ x).deriv

lemma Dc_deriv (α γ x : ℝ) : HasDerivAt (Dc α γ) (Dc' α γ x) x := by
  have hw := Hcomp α γ x
  have hp := H_pos (α - 1 + γ * x)
  set w := H (α - 1 + γ * x) with hwdef
  have h1 : HasDerivAt (fun x => w) 0 x := hasDerivAt_const x _
  have hA : HasDerivAt (fun x => H (α - 1 + γ * x) + 1) (w / (1 + w) * γ) x := hw.add_const 1
  have hB : HasDerivAt (fun x => γ * x / (H (α - 1 + γ * x) + 1))
      ((γ * (w + 1) - γ * x * (w / (1 + w) * γ)) / (w + 1) ^ 2) x := by
    have := ((hasDerivAt_id' x).const_mul γ).fun_div hA (by positivity)
    simpa using this
  have hC : HasDerivAt (fun x => (1 - γ * x / (H (α - 1 + γ * x) + 1)) / H (α - 1 + γ * x))
      ((-((γ * (w + 1) - γ * x * (w / (1 + w) * γ)) / (w + 1) ^ 2) * w
        - (1 - γ * x / (w + 1)) * (w / (1 + w) * γ)) / w ^ 2) x := by
    have := (hB.const_sub 1).fun_div hw hp.ne'
    simpa using this
  have := hC.const_sub (-1 : ℝ)
  refine this.congr_deriv ?_
  unfold Dc'
  rw [← hwdef]
  field_simp
  ring

lemma cmp_lt (α z : ℝ) : z - 1 < H (α - 1 + z) ↔ z < Real.exp α + 1 := by
  have hp := H_pos (α - 1 + z)
  have hh := h_H (α - 1 + z)
  by_cases h0 : z - 1 ≤ 0
  · constructor <;> intro _
    · linarith [Real.exp_pos α]
    · linarith
  · push Not at h0
    rw [← h_strict.lt_iff_lt (show z - 1 ∈ Set.Ioi (0:ℝ) from h0) hp, hh]
    unfold h
    constructor
    · intro hl
      have : Real.log (z - 1) < α := by linarith
      have := (Real.log_lt_iff_lt_exp h0).1 this
      linarith
    · intro hl
      have : z - 1 < Real.exp α := by linarith
      have := (Real.log_lt_iff_lt_exp h0).2 this
      linarith

lemma cmp_gt (α z : ℝ) : H (α - 1 + z) < z - 1 ↔ Real.exp α + 1 < z := by
  have hp := H_pos (α - 1 + z)
  have hh := h_H (α - 1 + z)
  by_cases h0 : z - 1 ≤ 0
  · constructor <;> intro hl
    · linarith
    · linarith [Real.exp_pos α]
  · push Not at h0
    rw [← h_strict.lt_iff_lt hp (show z - 1 ∈ Set.Ioi (0:ℝ) from h0), hh]
    unfold h
    constructor
    · intro hl
      have : α < Real.log (z - 1) := by linarith
      have := (Real.lt_log_iff_exp_lt h0).1 this
      linarith
    · intro hl
      have : Real.exp α < z - 1 := by linarith
      have := (Real.lt_log_iff_exp_lt h0).2 this
      linarith

lemma cmp_eq (α z : ℝ) : z - 1 = H (α - 1 + z) ↔ z = Real.exp α + 1 := by
  have h1 := cmp_lt α z
  have h2 := cmp_gt α z
  constructor
  · intro he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hl
    · have := h1.2 hl; linarith
    · have := h2.2 hl; linarith
  · intro he
    have a1 : ¬ (z - 1 < H (α - 1 + z)) := fun h => by have := h1.1 h; linarith
    have a2 : ¬ (H (α - 1 + z) < z - 1) := fun h => by have := h2.1 h; linarith
    push Not at a1 a2
    exact le_antisymm a2 a1

lemma Dc_cmp (α γ : ℝ) (hγ : 0 < γ) (x : ℝ) :
    Dc α γ x + 1 = -(1 - γ * x / (H (α - 1 + γ * x) + 1)) / H (α - 1 + γ * x) := by
  unfold Dc; ring

lemma Dc_lt_iff (α γ : ℝ) (hγ : 0 < γ) (x : ℝ) :
    Dc α γ x < -1 ↔ x < (Real.exp α + 1) / γ := by
  have hp := H_pos (α - 1 + γ * x)
  have hlt := cmp_lt α (γ * x)
  have e := Dc_cmp α γ hγ x
  rw [lt_div_iff₀ hγ, mul_comm]
  rw [← hlt]
  set w := H (α - 1 + γ * x)
  have hw1 : 0 < w + 1 := by linarith
  have : Dc α γ x < -1 ↔ 0 < (1 - γ * x / (w + 1)) / w := by
    constructor <;> intro hh
    · have : Dc α γ x + 1 < 0 := by linarith
      rw [e] at this
      rw [neg_div, neg_lt_zero] at this; exact this
    · have : Dc α γ x + 1 < 0 := by
        rw [e, neg_div, neg_lt_zero]; exact hh
      linarith
  rw [this, div_pos_iff_of_pos_right hp, sub_pos, div_lt_one hw1]
  constructor <;> intro hh <;> linarith

lemma Dc_eq_iff (α γ : ℝ) (hγ : 0 < γ) (x : ℝ) :
    Dc α γ x = -1 ↔ x = (Real.exp α + 1) / γ := by
  have hp := H_pos (α - 1 + γ * x)
  have heq := cmp_eq α (γ * x)
  have e := Dc_cmp α γ hγ x
  rw [eq_div_iff hγ.ne', mul_comm]
  rw [← heq]
  set w := H (α - 1 + γ * x)
  have hw1 : 0 < w + 1 := by linarith
  have : Dc α γ x = -1 ↔ (1 - γ * x / (w + 1)) = 0 := by
    constructor <;> intro hh
    · have : Dc α γ x + 1 = 0 := by linarith
      rw [e, neg_div, neg_eq_zero, div_eq_zero_iff] at this
      rcases this with h | h
      · exact h
      · exact absurd h hp.ne'
    · have : Dc α γ x + 1 = 0 := by rw [e, hh]; simp
      linarith
  rw [this, sub_eq_zero, eq_comm, div_eq_one_iff_eq hw1.ne']
  constructor <;> intro hh <;> linarith

lemma Dc_gt_iff (α γ : ℝ) (hγ : 0 < γ) (x : ℝ) :
    -1 < Dc α γ x ↔ (Real.exp α + 1) / γ < x := by
  have hp := H_pos (α - 1 + γ * x)
  have hlt := cmp_gt α (γ * x)
  have e := Dc_cmp α γ hγ x
  rw [div_lt_iff₀ hγ, mul_comm]
  rw [← hlt]
  set w := H (α - 1 + γ * x)
  have hw1 : 0 < w + 1 := by linarith
  have : -1 < Dc α γ x ↔ (1 - γ * x / (w + 1)) / w < 0 := by
    constructor <;> intro hh
    · have : 0 < Dc α γ x + 1 := by linarith
      rw [e] at this
      rw [neg_div, Left.neg_pos_iff] at this; exact this
    · have : 0 < Dc α γ x + 1 := by
        rw [e, neg_div]; exact neg_pos.2 hh
      linarith
  rw [this, div_neg_iff]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · linarith
    · have : γ * x / (w + 1) > 1 := by linarith
      rw [gt_iff_lt, lt_div_iff₀ hw1] at this
      linarith
  · intro hh
    right
    refine ⟨?_, hp⟩
    have : 1 < γ * x / (w + 1) := by rw [lt_div_iff₀ hw1]; linarith
    linarith

lemma Dc'_pos (α γ : ℝ) (hγ : 0 < γ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x < (Real.exp α + 1) / γ) :
    0 < Dc' α γ x := by
  have hp := H_pos (α - 1 + γ * x)
  have hlt := (cmp_lt α (γ * x)).2 (by rwa [lt_div_iff₀ hγ, mul_comm] at hx)
  unfold Dc'
  set w := H (α - 1 + γ * x)
  apply mul_pos (by positivity)
  nlinarith


noncomputable def psi (α w : ℝ) : ℝ := 1 / 2 + α - Real.log w + 1 / (2 * (1 + 2 * w))

lemma psi_anti (α : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b) : psi α b < psi α a := by
  unfold psi
  have h1 := Real.log_lt_log ha hab
  have h2 : 1 / (2 * (1 + 2 * b)) < 1 / (2 * (1 + 2 * a)) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  linarith

lemma psi_cont (α : ℝ) : ContinuousOn (psi α) (Set.Icc (Real.exp (α - 1)) (Real.exp (α + 1))) := by
  unfold psi
  have hpos : ∀ x ∈ Set.Icc (Real.exp (α - 1)) (Real.exp (α + 1)), 0 < x :=
    fun x hx => lt_of_lt_of_le (Real.exp_pos _) hx.1
  apply ContinuousOn.add
  · apply ContinuousOn.sub (by fun_prop)
    exact Real.continuousOn_log.mono (fun x hx => (hpos x hx).ne')
  · apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx; have := hpos x hx; positivity

lemma psi_root (α : ℝ) : ∃ w : ℝ, 0 < w ∧ psi α w = 0 := by
  have hab : Real.exp (α - 1) ≤ Real.exp (α + 1) := Real.exp_le_exp.2 (by linarith)
  have hA : 0 < Real.exp (α - 1) := Real.exp_pos _
  have h1 : 0 ≤ psi α (Real.exp (α - 1)) := by
    unfold psi; rw [Real.log_exp]
    have : 0 < 1 / (2 * (1 + 2 * Real.exp (α - 1))) := by positivity
    linarith
  have h2 : psi α (Real.exp (α + 1)) ≤ 0 := by
    unfold psi; rw [Real.log_exp]
    have : 1 / (2 * (1 + 2 * Real.exp (α + 1))) < 1 / 2 := by
      apply one_div_lt_one_div_of_lt (by norm_num)
      linarith [Real.exp_pos (α + 1)]
    linarith
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hab (psi_cont α) ⟨h2, h1⟩
  exact ⟨w, lt_of_lt_of_le hA hw.1, hw0⟩

lemma Dc'_zero_iff (α γ : ℝ) (hγ : 0 < γ) (x : ℝ) :
    Dc' α γ x = 0 ↔
      2 * (1 + H (α - 1 + γ * x)) ^ 2 - γ * x * (1 + 2 * H (α - 1 + γ * x)) = 0 := by
  have hp := H_pos (α - 1 + γ * x)
  unfold Dc'
  set w := H (α - 1 + γ * x)
  have : γ / (w * (1 + w) ^ 3) ≠ 0 := by positivity
  rw [mul_eq_zero]
  simp [this]

lemma g_eq_psi (α z w : ℝ) (hw : 0 < w) (hz : z = w + Real.log w - α + 1) :
    2 * (1 + w) ^ 2 - z * (1 + 2 * w) = (1 + 2 * w) * psi α w := by
  unfold psi
  subst hz
  field_simp
  ring

lemma exists_unique_zero (α γ : ℝ) (hγ : 0 < γ) :
    ∃! x : ℝ, 0 ≤ x ∧ Dc' α γ x = 0 := by
  obtain ⟨w, hw, hpsi⟩ := psi_root α
  set z := w + Real.log w - α + 1 with hz
  have hg := g_eq_psi α z w hw hz
  rw [hpsi, mul_zero] at hg
  have hzpos : 0 < z := by
    by_contra hn
    push Not at hn
    nlinarith [sq_nonneg (1 + w), mul_nonneg (neg_nonneg.2 hn) (by linarith : (0:ℝ) ≤ 1 + 2 * w)]
  have hHw : H (α - 1 + z) = w := by
    have : α - 1 + z = h w := by unfold h; rw [hz]; ring
    rw [this]; exact H_h w hw
  refine ⟨z / γ, ⟨by positivity, ?_⟩, ?_⟩
  · rw [Dc'_zero_iff α γ hγ]
    have : γ * (z / γ) = z := by field_simp
    rw [this, hHw]; exact hg
  · rintro x ⟨hx0, hx⟩
    rw [Dc'_zero_iff α γ hγ] at hx
    have hp := H_pos (α - 1 + γ * x)
    set w' := H (α - 1 + γ * x) with hw'
    have hz' : γ * x = w' + Real.log w' - α + 1 := by
      have := h_H (α - 1 + γ * x)
      unfold h at this; rw [← hw'] at this; linarith
    have := g_eq_psi α (γ * x) w' hp hz'
    rw [hx] at this
    have hps : psi α w' = 0 := by
      have : (1 + 2 * w') * psi α w' = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exfalso; linarith
      · exact h
    have hww : w' = w := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hl | hl
      · have := psi_anti α hp hl; linarith
      · have := psi_anti α hw hl; linarith
    rw [hww] at hz'
    field_simp
    linarith




noncomputable def gg (x : ℝ) : ℝ := x / (1 - 2 * x) + Real.log x - Real.log (1 - 2 * x)
noncomputable def gg1 (x : ℝ) : ℝ := 1 / (1 - 2 * x) ^ 2 + 1 / x + 2 / (1 - 2 * x)
noncomputable def gg2 (x : ℝ) : ℝ := 4 / (1 - 2 * x) ^ 3 - 1 / x ^ 2 + 4 / (1 - 2 * x) ^ 2

lemma gg_d (x : ℝ) (h0 : 0 < x) (h1 : x < 1 / 2) : HasDerivAt gg (gg1 x) x := by
  have hq : 1 - 2 * x ≠ 0 := by intro h; linarith
  have e1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
  have e2 : HasDerivAt (fun x : ℝ => x / (1 - 2 * x)) (1 / (1 - 2 * x) ^ 2) x := by
    have := (hasDerivAt_id' x).fun_div e1 hq
    refine this.congr_deriv ?_
    field_simp; ring
  have e3 := Real.hasDerivAt_log h0.ne'
  have e4 := e1.log hq
  have := (e2.add e3).sub e4
  refine this.congr_deriv ?_
  unfold gg1
  field_simp; ring

lemma gg1_d (x : ℝ) (h0 : 0 < x) (h1 : x < 1 / 2) : HasDerivAt gg1 (gg2 x) x := by
  have hq : 1 - 2 * x ≠ 0 := by intro h; linarith
  have e1 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub 1
  have a1 : HasDerivAt (fun x : ℝ => 1 / (1 - 2 * x) ^ 2) (4 / (1 - 2 * x) ^ 3) x := by
    have := (e1.fun_pow 2)
    have h2 := (hasDerivAt_const x (1:ℝ)).fun_div this (pow_ne_zero 2 hq)
    refine h2.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    field_simp; ring
  have a2 : HasDerivAt (fun x : ℝ => 1 / x) (-(1 / x ^ 2)) x := by
    have := (hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) h0.ne'
    refine this.congr_deriv ?_
    field_simp; ring
  have a3 : HasDerivAt (fun x : ℝ => 2 / (1 - 2 * x)) (4 / (1 - 2 * x) ^ 2) x := by
    have := (hasDerivAt_const x (2:ℝ)).fun_div e1 hq
    refine this.congr_deriv ?_
    field_simp; ring
  have := (a1.add a2).add a3
  refine this.congr_deriv ?_
  unfold gg2
  ring

lemma gg2_sign (x : ℝ) (h0 : 0 < x) (h1 : x < 1 / 2) :
    gg2 x = (-(4 * x ^ 2 - 6 * x + 1)) / (x ^ 2 * (1 - 2 * x) ^ 3) := by
  have hq : 1 - 2 * x ≠ 0 := by intro h; linarith
  unfold gg2
  field_simp; ring

lemma hphi_eq (x : ℝ) (h0 : 0 < x) (h1 : x < 1 / 2) : h (x / (1 - 2 * x)) = gg x := by
  have hq : 0 < 1 - 2 * x := by linarith
  unfold h gg
  rw [Real.log_div h0.ne' hq.ne']; ring

lemma convex_helper (a b : ℝ) (hab : a ≤ b) (f f1 f2 : ℝ → ℝ)
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt f (f1 x) x)
    (hd1 : ∀ x ∈ Set.Ioo a b, HasDerivAt f1 (f2 x) x)
    (hs : ∀ x ∈ Set.Ioo a b, 0 ≤ f2 x) : ConvexOn ℝ (Set.Ioo a b) f := by
  apply convexOn_of_deriv2_nonneg (convex_Ioo a b)
  · intro x hx; exact (hd x hx).continuousAt.continuousWithinAt
  · rw [interior_Ioo]; intro x hx; exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    have : deriv f =ᶠ[nhds x] f1 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hd y hy).deriv
    exact ((hd1 x hx).differentiableAt.congr_of_eventuallyEq this).differentiableWithinAt
  · rw [interior_Ioo]
    intro x hx
    have : deriv f =ᶠ[nhds x] f1 := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using (hd y hy).deriv
    have e : deriv^[2] f x = f2 x := by
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
      rw [this.deriv_eq]
      exact (hd1 x hx).deriv
    rw [e]; exact hs x hx

lemma phi_convex_concave :
    ConcaveOn ℝ (Set.Ioo 0 ((3 - Real.sqrt 5) / 4))
        (fun x : ℝ => h (x / (1 - 2 * x))) ∧
      ConvexOn ℝ (Set.Ioo ((3 - Real.sqrt 5) / 4) (1 / 2))
        (fun x : ℝ => h (x / (1 - 2 * x))) := by
  have s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s2 : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num]; simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s3 : Real.sqrt 5 < 3 := by nlinarith
  set c := (3 - Real.sqrt 5) / 4 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have hc1 : c < 1 / 2 := by rw [hc]; linarith
  have hq : ∀ x : ℝ, 4 * x ^ 2 - 6 * x + 1 = (c - x) * (3 + Real.sqrt 5 - 4 * x) := by
    intro x; rw [hc]; linear_combination (1 / 4) * s5
  constructor
  · have hcv : ConvexOn ℝ (Set.Ioo 0 c) (fun x => - gg x) := by
      apply convex_helper 0 c hc0.le (fun x => - gg x) (fun x => - gg1 x) (fun x => - gg2 x)
      · intro x hx; exact (gg_d x hx.1 (by linarith [hx.2])).neg
      · intro x hx; exact (gg1_d x hx.1 (by linarith [hx.2])).neg
      · intro x hx
        have h0 := hx.1
        have h1 : x < 1 / 2 := by linarith [hx.2]
        have hx2 := hx.2
        have hqpos : 0 < 4 * x ^ 2 - 6 * x + 1 := by
          rw [hq]; apply mul_pos <;> linarith
        have hden : 0 < x ^ 2 * (1 - 2 * x) ^ 3 := by
          apply mul_pos (by positivity); apply pow_pos; linarith
        rw [gg2_sign x h0 h1]
        have : (-(4 * x ^ 2 - 6 * x + 1)) / (x ^ 2 * (1 - 2 * x) ^ 3) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
        linarith
    have := (neg_convexOn_iff (𝕜 := ℝ) (s := Set.Ioo 0 c) (f := gg)).mp hcv
    refine this.congr ?_
    intro x hx
    exact (hphi_eq x hx.1 (by linarith [hx.2])).symm
  · have hcv : ConvexOn ℝ (Set.Ioo c (1 / 2)) gg := by
      apply convex_helper c (1 / 2) hc1.le gg gg1 gg2
      · intro x hx; exact gg_d x (by linarith [hx.1]) hx.2
      · intro x hx; exact gg1_d x (by linarith [hx.1]) hx.2
      · intro x hx
        have h0 : 0 < x := by linarith [hx.1]
        have h1 := hx.2
        have hx1 := hx.1
        have hqneg : 4 * x ^ 2 - 6 * x + 1 < 0 := by
          rw [hq]; nlinarith
        have hden : 0 < x ^ 2 * (1 - 2 * x) ^ 3 := by
          apply mul_pos (by positivity); apply pow_pos; linarith
        rw [gg2_sign x h0 h1]
        exact div_nonneg (by linarith) hden.le
    refine hcv.congr ?_
    intro x hx
    exact (hphi_eq x (by linarith [hx.1]) hx.2).symm




noncomputable def ff (α γ x : ℝ) : ℝ :=
  x * (α + γ * x / 2 + Real.log (1 - x)) - x * Real.log x

lemma revenue_zero (α γ x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) :
    revenue α γ x 0 = ((ff α γ x : ℝ) : EReal) := by
  unfold revenue
  by_cases hx : x = 0
  · subst hx
    simp [ff]
  · have hx0 : 0 < x := lt_of_le_of_ne h0 (Ne.symm hx)
    rw [if_neg hx, if_pos ⟨hx0, by linarith⟩]
    unfold ff
    congr 1
    ring

lemma ff_nonpos_near (α γ : ℝ) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x : ℝ, δ ≤ x → x < 1 → ff α γ x ≤ 0 := by
  set A := α + γ / 2 + Real.log 2 with hA
  refine ⟨max (1 / 2) (1 - Real.exp (-A)), by positivity, ?_, ?_⟩
  · apply max_lt (by norm_num)
    linarith [Real.exp_pos (-A)]
  · intro x hx hx1
    have hx2 : 1 / 2 ≤ x := le_trans (le_max_left _ _) hx
    have hx3 : 1 - Real.exp (-A) ≤ x := le_trans (le_max_right _ _) hx
    have hxpos : 0 < x := by linarith
    have hlog : -Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0:ℝ) < 1 / 2) hx2
      rw [one_div, Real.log_inv] at this
      exact this
    have h1x : 0 < 1 - x := by linarith
    have hl1 : Real.log (1 - x) ≤ -A := by
      have : 1 - x ≤ Real.exp (-A) := by linarith
      have := Real.log_le_log h1x this
      rwa [Real.log_exp] at this
    have hbr : α + γ * x / 2 - Real.log x + Real.log (1 - x) ≤ 0 := by
      have : γ * x / 2 ≤ γ / 2 := by nlinarith
      linarith
    have : ff α γ x = x * (α + γ * x / 2 - Real.log x + Real.log (1 - x)) := by
      unfold ff; ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hxpos.le hbr

lemma ff_cont (α γ δ : ℝ) (hδ : δ < 1) : ContinuousOn (ff α γ) (Set.Icc 0 δ) := by
  unfold ff
  apply ContinuousOn.sub
  · apply ContinuousOn.mul continuousOn_id
    apply ContinuousOn.add (by fun_prop)
    apply ContinuousOn.log (by fun_prop)
    intro x hx; simp only [Set.mem_Icc] at hx; intro h; linarith [hx.2]
  · exact (Real.continuous_mul_log).continuousOn

lemma best_zero_nonempty (α γ : ℝ) (hγ : 0 < γ) : (bestResponse α γ 0).Nonempty := by
  obtain ⟨δ, hδ0, hδ1, hδ⟩ := ff_nonpos_near α γ hγ
  obtain ⟨m, hm, hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := δ)).exists_isMaxOn
    ⟨0, le_refl _, hδ0.le⟩ (ff_cont α γ δ hδ1)
  have hf0 : ff α γ 0 = 0 := by simp [ff]
  have hm0 : 0 ≤ ff α γ m := by
    have := hmax (show (0:ℝ) ∈ Set.Icc 0 δ from ⟨le_refl _, hδ0.le⟩)
    simp only [Set.mem_setOf_eq] at this
    rwa [hf0] at this
  have hmlt : m < 1 := lt_of_le_of_lt hm.2 hδ1
  refine ⟨m, ⟨hm.1, hmlt.le⟩, ?_⟩
  intro u hu
  rw [revenue_zero α γ m hm.1 hmlt]
  rcases hu.2.lt_or_eq with hu1 | hu1
  · rw [revenue_zero α γ u hu.1 hu1]
    apply EReal.coe_le_coe_iff.2
    by_cases hud : u ≤ δ
    · exact hmax ⟨hu.1, hud⟩
    · push Not at hud
      exact le_trans (hδ u hud.le hu1) hm0
  · subst hu1
    unfold revenue
    simp

lemma best_zero_lt (α γ y : ℝ) (hy : y ∈ bestResponse α γ 0) : y < 1 := by
  obtain ⟨⟨h0, h1⟩, hb⟩ := hy
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    have := hb 0 ⟨le_refl _, zero_le_one⟩
    subst h
    unfold revenue at this
    simp at this


end E35

open E35 in
theorem solution (α γ : ℝ) (hγ : 0 < γ) :
    ((∀ t : ℝ, 0 < H t) ∧
      (∀ t : ℝ, h (H t) = t) ∧
      (∀ t : ℝ, 0 < t → H (h t) = t) ∧
      StrictMonoOn h (Set.Ioi 0) ∧ StrictMono H ∧
      (∀ t : ℝ, 0 < t → HasDerivAt h (1 / t + 1) t) ∧
      (∀ t : ℝ, HasDerivAt H (H t / (1 + H t)) t) ∧
      (∀ t : ℝ, t < 1 → t < H t) ∧
      (∀ t : ℝ, 1 < t → H t < t)) ∧
    (ConcaveOn ℝ (Set.Ioo 0 ((3 - Real.sqrt 5) / 4))
        (fun x : ℝ => h (x / (1 - 2 * x))) ∧
      ConvexOn ℝ (Set.Ioo ((3 - Real.sqrt 5) / 4) (1 / 2))
        (fun x : ℝ => h (x / (1 - 2 * x)))) ∧
    (stationaryCurve α γ 0 = 1 ∧
      (bestResponse α γ 0).Nonempty ∧
      ∀ y ∈ bestResponse α γ 0, y < 1) ∧
    ((∀ x : ℝ, 0 ≤ x →
        HasDerivAt (stationaryCurve α γ)
          (-1 - (1 - γ * x / (H (α - 1 + γ * x) + 1)) /
            H (α - 1 + γ * x)) x) ∧
      ∀ x : ℝ, 0 ≤ x →
        (deriv (stationaryCurve α γ) x < -1 ↔ x < (Real.exp α + 1) / γ) ∧
        (deriv (stationaryCurve α γ) x = -1 ↔ x = (Real.exp α + 1) / γ) ∧
        (-1 < deriv (stationaryCurve α γ) x ↔ (Real.exp α + 1) / γ < x)) ∧
    (StrictMonoOn (deriv (stationaryCurve α γ))
        (Set.Ico 0 ((Real.exp α + 1) / γ)) ∧
      (∀ x : ℝ, 0 ≤ x → DifferentiableAt ℝ (deriv (stationaryCurve α γ)) x) ∧
      ∃! x : ℝ, 0 ≤ x ∧ deriv (deriv (stationaryCurve α γ)) x = 0) := by
  have hdd : ∀ x, deriv (deriv (stationaryCurve α γ)) x = Dc' α γ x := by
    intro x; rw [deriv_s]; exact (Dc_deriv α γ x).deriv
  refine ⟨⟨H_pos, h_H, H_h, h_strict, H_strict, h_deriv, H_deriv, H_gt, H_lt⟩,
    phi_convex_concave,
    ⟨by simp [stationaryCurve], best_zero_nonempty α γ hγ, best_zero_lt α γ⟩,
    ⟨fun x _ => s_deriv α γ x, fun x _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [deriv_s]
    exact ⟨Dc_lt_iff α γ hγ x, Dc_eq_iff α γ hγ x, Dc_gt_iff α γ hγ x⟩
  · rw [deriv_s]
    apply strictMonoOn_of_deriv_pos (convex_Ico _ _)
    · exact (continuous_iff_continuousAt.2 fun x => (Dc_deriv α γ x).continuousAt).continuousOn
    · intro x hx
      rw [interior_Ico] at hx
      rw [(Dc_deriv α γ x).deriv]
      exact Dc'_pos α γ hγ x hx.1.le hx.2
  · intro x _
    rw [deriv_s]
    exact (Dc_deriv α γ x).differentiableAt
  · simp_rw [hdd]
    exact exists_unique_zero α γ hγ
