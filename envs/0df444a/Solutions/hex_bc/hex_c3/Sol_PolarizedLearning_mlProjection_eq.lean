-- Prove2me | solution 1 for PolarizedLearning.mlProjection_eq
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T22:45:51.913913+00:00
-- url     : https://prove2.me/submissions/8c39a18c-8e6f-48d6-8808-f3a860ab3191

import Mathlib
import Definitions.hex_c0.hex_7a.Def_PolarizedLearning_Model

namespace PolarizedLearning

/-- Tangent-line bound for `φ(t) = x log t + (1 − x) log(1 − t)` at `c`, strict off `c`. -/
lemma phi_lt (x c t : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hc0 : 0 < c) (hc1 : c < 1)
    (ht0 : 0 < t) (ht1 : t < 1) (hne : t ≠ c) :
    x * Real.log t + (1 - x) * Real.log (1 - t) <
      x * Real.log c + (1 - x) * Real.log (1 - c) + (t - c) * (x - c) / (c * (1 - c)) := by
  have h1c : 0 < 1 - c := by linarith
  have h1t : 0 < 1 - t := by linarith
  have e1 : Real.log t - Real.log c = Real.log (t / c) := by
    rw [Real.log_div ht0.ne' hc0.ne']
  have e2 : Real.log (1 - t) - Real.log (1 - c) = Real.log ((1 - t) / (1 - c)) := by
    rw [Real.log_div h1t.ne' h1c.ne']
  have n1 : t / c ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hc0.ne'] at h; exact hne h
  have n2 : (1 - t) / (1 - c) ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq h1c.ne'] at h; exact hne (by linarith)
  have l1 : Real.log (t / c) < t / c - 1 := Real.log_lt_sub_one_of_pos (div_pos ht0 hc0) n1
  have l2 : Real.log ((1 - t) / (1 - c)) < (1 - t) / (1 - c) - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos h1t h1c) n2
  have key : (t - c) * (x - c) / (c * (1 - c)) =
      x * (t / c - 1) + (1 - x) * ((1 - t) / (1 - c) - 1) := by
    field_simp; ring
  rw [key]
  rcases hx0.lt_or_eq with hx | hx
  · have a1 : x * Real.log (t / c) < x * (t / c - 1) := mul_lt_mul_of_pos_left l1 hx
    have a2 : (1 - x) * Real.log ((1 - t) / (1 - c)) ≤ (1 - x) * ((1 - t) / (1 - c) - 1) :=
      mul_le_mul_of_nonneg_left l2.le (by linarith)
    rw [← e1] at a1
    rw [← e2] at a2
    nlinarith
  · subst hx
    have a2 : (1 - 0) * Real.log ((1 - t) / (1 - c)) < (1 - 0) * ((1 - t) / (1 - c) - 1) := by
      simpa using l2
    rw [← e2] at a2
    nlinarith

/-- Lower end of the feasible consumption probabilities. -/
def thLo (P : Params) : ℝ := P.L + P.p * (2 * (P.u - P.eps) - 1)

/-- Upper end of the feasible consumption probabilities. -/
def thHi (P : Params) : ℝ := P.H + P.p * (2 * (P.u + P.eps) - 1)

/-- The maximizing consumption probability: `x` clamped to `[thLo, thHi]`. -/
noncomputable def thStar (P : Params) (x : ℝ) : ℝ := max (thLo P) (min x (thHi P))

lemma thLo_pos (P : Params) : 0 < thLo P := by
  unfold thLo; have := P.hLp; have := P.hp; have := P.hlo; nlinarith

lemma thHi_lt (P : Params) : thHi P < 1 := by
  unfold thHi; have := P.hHp; have := P.hp; have := P.hhi; nlinarith

lemma thLo_lt_thHi (P : Params) : thLo P < thHi P := by
  unfold thLo thHi; have := P.hLH; have := P.hp; have := P.heps; nlinarith

lemma theta_mem (P : Params) (b : ℝ × ℝ) (hb : b ∈ B0 P) :
    thLo P ≤ theta P b.1 b.2 ∧ theta P b.1 b.2 ≤ thHi P := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hb
  have := P.hLH; have := P.hp
  unfold thLo thHi theta
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 P.hLH.le) h1,
    mul_nonneg (sub_nonneg.2 P.hLH.le) (sub_nonneg.2 h2)]

lemma thStar_mem (P : Params) (x : ℝ) : thLo P ≤ thStar P x ∧ thStar P x ≤ thHi P := by
  have := thLo_lt_thHi P
  unfold thStar
  constructor
  · exact le_max_left _ _
  · exact max_le this.le (min_le_right _ _)

lemma thStar_sign (P : Params) (x t : ℝ) (ht : thLo P ≤ t ∧ t ≤ thHi P) :
    (t - thStar P x) * (x - thStar P x) ≤ 0 := by
  have := thLo_lt_thHi P
  unfold thStar
  rcases le_total x (thHi P) with h | h
  · rw [min_eq_left h]
    rcases le_total (thLo P) x with h' | h'
    · rw [max_eq_right h']; simp
    · rw [max_eq_left h']; nlinarith
  · rw [min_eq_right h, max_eq_right this.le]; nlinarith

lemma normLoglik_eq (P : Params) (x a b : ℝ) :
    normLoglik P x a b = x * Real.log (theta P a b) + (1 - x) * Real.log (1 - theta P a b) := rfl

lemma exists_theta (P : Params) (c : ℝ) (hc : thLo P ≤ c ∧ c ≤ thHi P) :
    ∃ b ∈ B0 P, theta P b.1 b.2 = c := by
  have hlt := thLo_lt_thHi P
  set s := (c - thLo P) / (thHi P - thLo P) with hs
  have hd : 0 < thHi P - thLo P := by linarith
  have s0 : 0 ≤ s := div_nonneg (by linarith) hd.le
  have s1 : s ≤ 1 := (div_le_one hd).2 (by linarith)
  have hss : s * (thHi P - thLo P) = c - thLo P := by rw [hs]; field_simp
  refine ⟨(s, P.u - P.eps + 2 * P.eps * s), ⟨⟨s0, s1⟩, ?_, ?_⟩, ?_⟩
  · have := P.heps; simp; nlinarith
  · have := P.heps; simp; nlinarith
  · simp only [theta]; unfold thLo thHi at hss; nlinarith

lemma mem_mlSet (P : Params) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (b : ℝ × ℝ) :
    b ∈ mlSet P x ↔ b ∈ B0 P ∧ theta P b.1 b.2 = thStar P x := by
  have hlo := thLo_pos P
  have hhi := thHi_lt P
  obtain ⟨cl, ch⟩ := thStar_mem P x
  have hc0 : 0 < thStar P x := by linarith
  have hc1 : thStar P x < 1 := by linarith
  have hcc : 0 < thStar P x * (1 - thStar P x) := mul_pos hc0 (by linarith)
  constructor
  · rintro ⟨hb, hmax⟩
    refine ⟨hb, ?_⟩
    by_contra hne
    obtain ⟨b', hb', hth⟩ := exists_theta P (thStar P x) ⟨cl, ch⟩
    have h1 := hmax b' hb'
    obtain ⟨tl, th⟩ := theta_mem P b hb
    have hlt := phi_lt x (thStar P x) (theta P b.1 b.2) hx.1 hx.2 hc0 hc1 (by linarith)
      (by linarith) hne
    have hs := thStar_sign P x _ ⟨tl, th⟩
    have : (theta P b.1 b.2 - thStar P x) * (x - thStar P x) / (thStar P x * (1 - thStar P x))
        ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hcc.le
    rw [normLoglik_eq, normLoglik_eq, hth] at h1
    linarith
  · rintro ⟨hb, hth⟩
    refine ⟨hb, fun b' hb' => ?_⟩
    rw [normLoglik_eq, normLoglik_eq, hth]
    obtain ⟨tl, th⟩ := theta_mem P b' hb'
    by_cases hne : theta P b'.1 b'.2 = thStar P x
    · rw [hne]
    have hlt := phi_lt x (thStar P x) (theta P b'.1 b'.2) hx.1 hx.2 hc0 hc1 (by linarith)
      (by linarith) hne
    have hs := thStar_sign P x _ ⟨tl, th⟩
    have : (theta P b'.1 b'.2 - thStar P x) * (x - thStar P x) / (thStar P x * (1 - thStar P x))
        ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hcc.le
    linarith

lemma Pi_eq (P : Params) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Pi P x = Set.Icc (proj01 ((x - P.L - P.p * (2 * (P.u + P.eps) - 1)) / (P.H - P.L)))
      (proj01 ((x - P.L - P.p * (2 * (P.u - P.eps) - 1)) / (P.H - P.L))) := by
  have hHL : 0 < P.H - P.L := sub_pos.2 P.hLH
  have hp := P.hp
  have he := P.heps
  have hlt := thLo_lt_thHi P
  set am := (x - P.L - P.p * (2 * (P.u + P.eps) - 1)) / (P.H - P.L) with ham
  set ap := (x - P.L - P.p * (2 * (P.u - P.eps) - 1)) / (P.H - P.L) with hap
  have em : am * (P.H - P.L) = x - P.L - P.p * (2 * (P.u + P.eps) - 1) := by
    rw [ham]; field_simp
  have ep : ap * (P.H - P.L) = x - P.L - P.p * (2 * (P.u - P.eps) - 1) := by
    rw [hap]; field_simp
  unfold thLo thHi at hlt
  ext π
  simp only [Pi, Set.mem_image, mem_mlSet P x hx, Set.mem_Icc, proj01]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, hth⟩, rfl⟩
    simp only [theta, thStar, thLo, thHi] at hth ⊢
    constructor
    · rcases le_total x (P.H + P.p * (2 * (P.u + P.eps) - 1)) with h | h
      · rw [min_eq_left h] at hth
        have hge : am ≤ a := by
          by_contra hc; push Not at hc
          have := mul_lt_mul_of_pos_right hc hHL
          have := le_max_right (P.L + P.p * (2 * (P.u - P.eps) - 1)) x
          nlinarith
        exact min_le_of_left_le (max_le hge h1)
      · rw [min_eq_right h, max_eq_right hlt.le] at hth
        have : a = 1 := by
          by_contra hc
          have hc' : a < 1 := lt_of_le_of_ne h2 hc
          nlinarith [mul_lt_mul_of_pos_right hc' hHL]
        subst this
        exact min_le_right _ _
    · rcases le_total (P.L + P.p * (2 * (P.u - P.eps) - 1)) x with h | h
      · have hle : a ≤ ap := by
          by_contra hc; push Not at hc
          have := mul_lt_mul_of_pos_right hc hHL
          have := min_le_left x (P.H + P.p * (2 * (P.u + P.eps) - 1))
          have hm : max (P.L + P.p * (2 * (P.u - P.eps) - 1))
              (min x (P.H + P.p * (2 * (P.u + P.eps) - 1))) ≤ x :=
            max_le h (min_le_left _ _)
          nlinarith
        exact le_min (le_max_of_le_left hle) h2
      · have hm : min x (P.H + P.p * (2 * (P.u + P.eps) - 1)) ≤ P.L + P.p * (2 * (P.u - P.eps) - 1) :=
          (min_le_left _ _).trans h
        rw [max_eq_left hm] at hth
        have : a = 0 := by
          by_contra hc
          have hc' : 0 < a := lt_of_le_of_ne h1 (Ne.symm hc)
          nlinarith [mul_pos hc' hHL]
        subst this
        exact le_min (le_max_right _ _) zero_le_one
  · rintro ⟨hlo, hhi⟩
    have h0 : 0 ≤ π := le_trans (le_min (le_max_right _ _) zero_le_one) hlo
    have h1 : π ≤ 1 := le_trans hhi (min_le_right _ _)
    simp only [theta, thStar, thLo, thHi]
    rcases le_total x (P.H + P.p * (2 * (P.u + P.eps) - 1)) with h | h
    · rcases le_total (P.L + P.p * (2 * (P.u - P.eps) - 1)) x with h' | h'
      · -- interior: `θ* = x`
        rw [min_eq_left h, max_eq_right h']
        have am1 : am ≤ 1 := by
          by_contra hc; push Not at hc; nlinarith [mul_lt_mul_of_pos_right hc hHL]
        have ap0 : 0 ≤ ap := by
          by_contra hc; push Not at hc; nlinarith [mul_lt_mul_of_pos_right hc hHL]
        rw [min_eq_left (max_le am1 zero_le_one)] at hlo
        rw [max_eq_left ap0] at hhi
        have hlo' : am ≤ π := (le_max_left _ _).trans hlo
        have hhi' : π ≤ ap := hhi.trans (min_le_left _ _)
        refine ⟨(π, (((x - P.L - (P.H - P.L) * π) / P.p) + 1) / 2), ⟨⟨⟨h0, h1⟩, ?_, ?_⟩, ?_⟩, rfl⟩
        · have := mul_le_mul_of_nonneg_right hhi' hHL.le
          simp only
          rw [le_div_iff₀ two_pos]
          set w := (x - P.L - (P.H - P.L) * π) / P.p with hw'
          have hw : w * P.p = x - P.L - (P.H - P.L) * π := by rw [hw']; field_simp
          by_contra hc; push Not at hc
          nlinarith [mul_lt_mul_of_pos_right (show w < 2 * (P.u - P.eps) - 1 by linarith) hp]
        · have := mul_le_mul_of_nonneg_right hlo' hHL.le
          simp only
          rw [div_le_iff₀ two_pos]
          set w := (x - P.L - (P.H - P.L) * π) / P.p with hw'
          have hw : w * P.p = x - P.L - (P.H - P.L) * π := by rw [hw']; field_simp
          by_contra hc; push Not at hc
          nlinarith [mul_lt_mul_of_pos_right (show 2 * (P.u + P.eps) - 1 < w by linarith) hp]
        · simp only; field_simp; ring
      · -- `x ≤ θlo`: `π = 0`
        rw [max_eq_left ((min_le_left _ _).trans h')]
        have ap0 : ap ≤ 0 := by
          by_contra hc; push Not at hc; nlinarith [mul_pos hc hHL]
        rw [max_eq_right ap0, min_eq_left zero_le_one] at hhi
        have : π = 0 := le_antisymm hhi h0
        subst this
        exact ⟨(0, P.u - P.eps), ⟨⟨⟨le_refl _, zero_le_one⟩, le_refl _, by linarith⟩, by ring⟩, rfl⟩
    · -- `θhi ≤ x`: `π = 1`
      rw [min_eq_right h, max_eq_right hlt.le]
      have am1 : 1 ≤ am := by
        by_contra hc; push Not at hc; nlinarith [mul_lt_mul_of_pos_right hc hHL]
      rw [max_eq_left (zero_le_one.trans am1), min_eq_right am1] at hlo
      have : π = 1 := le_antisymm h1 hlo
      subst this
      exact ⟨(1, P.u + P.eps), ⟨⟨⟨zero_le_one, le_refl _⟩, by linarith, le_refl _⟩, by ring⟩, rfl⟩

theorem main (P : Params) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (mlSet P x).Nonempty ∧
    Pi P x = Set.Icc (proj01 ((x - P.L - P.p * (2 * (P.u + P.eps) - 1)) / (P.H - P.L)))
      (proj01 ((x - P.L - P.p * (2 * (P.u - P.eps) - 1)) / (P.H - P.L))) ∧
    piMinus P x = proj01 ((x - P.L - P.p * (2 * (P.u + P.eps) - 1)) / (P.H - P.L)) ∧
    piPlus P x = proj01 ((x - P.L - P.p * (2 * (P.u - P.eps) - 1)) / (P.H - P.L)) := by
  have hPi := Pi_eq P x hx
  have hmono : proj01 ((x - P.L - P.p * (2 * (P.u + P.eps) - 1)) / (P.H - P.L)) ≤
      proj01 ((x - P.L - P.p * (2 * (P.u - P.eps) - 1)) / (P.H - P.L)) := by
    unfold proj01
    apply min_le_min_right
    apply max_le_max_right
    apply div_le_div_of_nonneg_right _ (sub_pos.2 P.hLH).le
    have := P.hp; have := P.heps; nlinarith
  refine ⟨?_, hPi, ?_, ?_⟩
  · have hne : (Pi P x).Nonempty := by rw [hPi]; exact Set.nonempty_Icc.2 hmono
    obtain ⟨_, b, hb, _⟩ := hne
    exact ⟨b, hb⟩
  · unfold piMinus; rw [hPi, csInf_Icc hmono]
  · unfold piPlus; rw [hPi, csSup_Icc hmono]

end PolarizedLearning

theorem solution (P : PolarizedLearning.Params) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (PolarizedLearning.mlSet P x).Nonempty ∧
    PolarizedLearning.Pi P x = Set.Icc
      (PolarizedLearning.proj01 ((x - P.L - P.p * (2 * (P.u + P.eps) - 1)) / (P.H - P.L)))
      (PolarizedLearning.proj01 ((x - P.L - P.p * (2 * (P.u - P.eps) - 1)) / (P.H - P.L))) ∧
    PolarizedLearning.piMinus P x =
      PolarizedLearning.proj01 ((x - P.L - P.p * (2 * (P.u + P.eps) - 1)) / (P.H - P.L)) ∧
    PolarizedLearning.piPlus P x =
      PolarizedLearning.proj01 ((x - P.L - P.p * (2 * (P.u - P.eps) - 1)) / (P.H - P.L)) :=
  PolarizedLearning.main P x hx
