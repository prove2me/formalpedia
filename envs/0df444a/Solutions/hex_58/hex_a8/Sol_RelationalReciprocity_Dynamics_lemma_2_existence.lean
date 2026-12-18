-- Prove2me | solution 1 for RelationalReciprocity.Dynamics.lemma_2_existence
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:08:28.153197+00:00
-- url     : https://prove2.me/submissions/f7d62a6b-0b57-4f4b-b8a2-f2739679fba9

import Mathlib
import Definitions.hex_01.hex_ad.Def_RelationalReciprocity_Dynamics_Model

open RelationalReciprocity.Dynamics Set

namespace RelRecSolB

lemma bonus_eq (P : Params) (e w : ℝ) (hw : 0 ≤ w) (hP : P.Standing) :
    bonus P e w = e ^ 3 / 3 - (Real.sqrt (P.η * w * P.θ)) ^ 2 * e
      + 2 / 3 * Real.sqrt (P.η * w * P.θ) ^ 3 := by
  unfold bonus
  rw [Real.sq_sqrt (by have := hP.2.1; have := hP.1; positivity)]

lemma cube_nonneg (e r : ℝ) (he : 0 ≤ e) (hr : 0 ≤ r) :
    0 ≤ e ^ 3 / 3 - r ^ 2 * e + 2 / 3 * r ^ 3 := by
  have : e ^ 3 / 3 - r ^ 2 * e + 2 / 3 * r ^ 3 = (e - r) ^ 2 * (e + 2 * r) / 3 := by ring
  rw [this]; positivity

lemma bounds (θ η e w r : ℝ) (hθ : 0 < θ) (hη : 0 ≤ η) (he : 0 ≤ e) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (hr2 : r ^ 2 = η * w * θ)
    (hp : 0 ≤ e * θ - (e ^ 3 / 3 - r ^ 2 * e + 2 / 3 * r ^ 3) - w) :
    e ≤ 12 * θ + 1 + 4 * η * θ ^ 2 ∧ w ≤ (12 * θ + 1) * θ + 4 * η * θ ^ 3 := by
  have hb := cube_nonneg e r he hr
  by_cases hc : 2 * r ≤ e
  · -- bonus ≥ e³/12
    have hb2 : e ^ 3 / 12 ≤ e ^ 3 / 3 - r ^ 2 * e + 2 / 3 * r ^ 3 := by
      have : r ^ 2 * e ≤ e ^ 3 / 4 := by nlinarith [mul_le_mul hc hc (by positivity) he]
      nlinarith [pow_nonneg hr 3]
    have h1 : e ^ 3 ≤ 12 * e * θ := by nlinarith
    have he2 : e ≤ 12 * θ + 1 := by
      by_cases h : e ≤ 1
      · linarith
      · push Not at h
        have : e ^ 2 ≤ 12 * θ := by nlinarith
        nlinarith
    have hw1 : w ≤ e * θ := by linarith
    constructor
    · nlinarith [mul_nonneg hη (sq_nonneg θ)]
    · nlinarith [mul_nonneg hη (pow_nonneg hθ.le 3)]
  · push Not at hc
    have hw1 : w ≤ e * θ := by linarith
    have hw2 : w ≤ 2 * r * θ := by nlinarith
    have hw3 : w ^ 2 ≤ 4 * r ^ 2 * θ ^ 2 := by nlinarith
    rw [hr2] at hw3
    have hw4 : w ≤ 4 * η * θ ^ 3 := by
      rcases eq_or_lt_of_le hw with h | h
      · rw [← h]; positivity
      · nlinarith
    have hr3 : r ^ 2 ≤ (2 * η * θ ^ 2) ^ 2 := by
      rw [hr2]; nlinarith [mul_le_mul_of_nonneg_left hw4 (mul_nonneg hη hθ.le)]
    have hr4 : r ≤ 2 * η * θ ^ 2 := by
      exact pow_le_pow_iff_left₀ hr (by positivity) (two_ne_zero) |>.1 hr3
    constructor
    · nlinarith
    · nlinarith [mul_pos hθ hθ]

lemma profit_cont (P : Params) : Continuous (fun x : ℝ × ℝ => profit P x.1 x.2) := by
  unfold profit bonus
  fun_prop

lemma bonus_cont (P : Params) : Continuous (fun x : ℝ × ℝ => bonus P x.1 x.2) := by
  unfold bonus
  fun_prop

lemma exists_opt (P : Params) (hP : P.Standing) (K : ℝ) (hK : 0 ≤ K) :
    ∃ e w, IsOptimal P K e w := by
  have hθ := hP.1
  have hη := hP.2.1
  set E := 12 * P.θ + 1 + 4 * P.η * P.θ ^ 2
  set W := (12 * P.θ + 1) * P.θ + 4 * P.η * P.θ ^ 3
  set S := Feasible P K ∩ {x | 0 ≤ profit P x.1 x.2}
  have h00 : bonus P 0 0 = 0 := by simp [bonus]
  have hp00 : profit P 0 0 = 0 := by simp [profit, h00]
  have hS0 : ((0:ℝ), (0:ℝ)) ∈ S := ⟨⟨le_refl _, le_refl _, by simp [h00, hK]⟩, by simp [hp00]⟩
  have hSsub : S ⊆ Icc (0:ℝ) E ×ˢ Icc (0:ℝ) W := by
    rintro ⟨e, w⟩ ⟨⟨he, hw, _⟩, hp⟩
    simp only [mem_setOf_eq] at hp
    unfold profit at hp
    rw [bonus_eq P e w hw hP] at hp
    have hr := Real.sqrt_nonneg (P.η * w * P.θ)
    have hr2 := Real.sq_sqrt (show 0 ≤ P.η * w * P.θ by positivity)
    obtain ⟨h1, h2⟩ := bounds P.θ P.η e w _ hθ hη he hw hr hr2 hp
    exact ⟨⟨he, h1⟩, ⟨hw, h2⟩⟩
  have hSclosed : IsClosed S := by
    apply IsClosed.inter
    · show IsClosed {x : ℝ × ℝ | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ bonus P x.1 x.2 ≤ K}
      apply IsClosed.inter (isClosed_le continuous_const continuous_fst)
      apply IsClosed.inter (isClosed_le continuous_const continuous_snd)
      exact isClosed_le (bonus_cont P) continuous_const
    · exact isClosed_le continuous_const (profit_cont P)
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hSclosed hSsub
  obtain ⟨x, hxS, hxmax⟩ := hSc.exists_isMaxOn ⟨_, hS0⟩ (profit_cont P).continuousOn
  refine ⟨x.1, x.2, hxS.1, fun y hy => ?_⟩
  by_cases hyp : 0 ≤ profit P y.1 y.2
  · exact hxmax ⟨hy, hyp⟩
  · push Not at hyp
    have := hxS.2
    simp only [mem_setOf_eq] at this
    linarith

end RelRecSolB

open RelRecSolB in
theorem solution (P : Params) (hP : P.Standing) :
    ∃ e w Pi : ℕ → ℝ, IsOptimalPath P e w Pi := by
  classical
  -- optimal choice for each K (junk for K < 0)
  have hopt : ∀ K : ℝ, ∃ x : ℝ × ℝ, 0 ≤ K → IsOptimal P K x.1 x.2 := by
    intro K
    by_cases hK : 0 ≤ K
    · obtain ⟨e, w, h⟩ := exists_opt P hP K hK
      exact ⟨(e, w), fun _ => h⟩
    · exact ⟨(0, 0), fun h => absurd h hK⟩
  choose opt hoptspec using hopt
  -- value from the end: V k is Π at period T + 1 - k
  let V : ℕ → ℝ := fun k => Nat.rec (0 : ℝ) (fun _ v => profit P (opt (P.δ * v)).1
    (opt (P.δ * v)).2 + P.δ * v) k
  have hV0 : V 0 = 0 := rfl
  have hVs : ∀ k, V (k + 1) = profit P (opt (P.δ * V k)).1 (opt (P.δ * V k)).2
      + P.δ * V k := fun k => rfl
  have hδ := hP.2.2.1
  have hVnn : ∀ k, 0 ≤ V k := by
    intro k
    induction k with
    | zero => simp [hV0]
    | succ k ih =>
      rw [hVs]
      have hK : 0 ≤ P.δ * V k := mul_nonneg hδ.le ih
      have h := (hoptspec _ hK).2 (0, 0) ⟨le_refl _, le_refl _, by simp [bonus, hK]⟩
      have : profit P 0 0 = 0 := by simp [profit, bonus]
      simp only at h
      linarith
  refine ⟨fun t => (opt (P.δ * V (P.T - t))).1, fun t => (opt (P.δ * V (P.T - t))).2,
    fun t => V (P.T + 1 - t), ?_, ?_⟩
  · simp [hV0]
  · intro t ht1 htT
    have e1 : P.T + 1 - (t + 1) = P.T - t := by omega
    have e2 : P.T + 1 - t = (P.T - t) + 1 := by omega
    simp only [e1, e2]
    exact ⟨hoptspec _ (mul_nonneg hδ.le (hVnn _)), hVs _⟩
