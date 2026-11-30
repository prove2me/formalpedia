-- Prove2me | solution 1 for PutermanMDP.TotalReward.value_iteration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T23:06:52.663224+00:00
-- url     : https://prove2.me/submissions/ceb44623-09f8-4ae3-9531-8d72881a584b

import Mathlib
import Definitions.hex_c0.hex_5f.Def_PutermanMDP_TotalReward_Bellman
import Theorems.hex_e6.hex_36.Thm_PutermanMDP_TotalReward_minimal_solution
import Theorems.hex_de.hex_e3.Thm_PutermanMDP_TotalReward_supersolution_bound

open scoped ENNReal NNReal
open PutermanMDP.TotalReward

namespace VIaux

theorem ereal_add_le_iff (r : ℝ) (X Y : ℝ≥0∞) :
    (r : EReal) + (X : EReal) ≤ (Y : EReal) ↔
      ENNReal.ofReal r + X ≤ Y + ENNReal.ofReal (-r) := by
  by_cases hY : Y = ⊤
  · subst hY; simp
  by_cases hX : X = ⊤
  · subst hX
    have h1 : (r : EReal) + ((⊤ : ℝ≥0∞) : EReal) = ⊤ := by
      rw [EReal.coe_ennreal_top]; exact EReal.add_top_of_ne_bot (EReal.coe_ne_bot r)
    rw [h1, top_le_iff, EReal.coe_ennreal_eq_top_iff]
    simp [hY, ENNReal.add_eq_top]
  lift X to ℝ≥0 using hX with x
  lift Y to ℝ≥0 using hY with y
  have ex : ((x : ℝ≥0∞) : EReal) = ((x : ℝ) : EReal) := rfl
  have ey : ((y : ℝ≥0∞) : EReal) = ((y : ℝ) : EReal) := rfl
  rw [ex, ey, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [← ENNReal.toReal_le_toReal (by simp) (by simp)]
  rw [ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_add (by simp) (by simp)]
  simp only [ENNReal.coe_toReal, ENNReal.toReal_ofReal']
  constructor
  · intro h
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, max_eq_left (by linarith)]; linarith
    · rw [max_eq_left hr, max_eq_right (by linarith)]; linarith
  · intro h
    rcases le_total r 0 with hr | hr
    · rw [max_eq_right hr, max_eq_left (by linarith)] at h; linarith
    · rw [max_eq_left hr, max_eq_right (by linarith)] at h; linarith

theorem neg_coe_toENNReal (x : ℝ≥0∞) : (-(x : EReal)).toENNReal = 0 :=
  EReal.toENNReal_of_nonpos (by rw [EReal.neg_le, neg_zero]; exact EReal.coe_ennreal_nonneg _)

theorem tv_coe {S : Type*} (p : PMF S) (w : S → ℝ≥0∞) :
    transitionValue p (fun t => (w t : EReal)) = ((∑' t, p t * w t : ℝ≥0∞) : EReal) := by
  unfold transitionValue
  simp only [EReal.toENNReal_coe, neg_coe_toENNReal, mul_zero, tsum_zero,
    EReal.coe_ennreal_zero, sub_zero]

variable {S : Type*} {A : S → Type*}

theorem bellman_coe (M : Model S A) (w : S → ℝ≥0∞) (s : S) :
    bellman M (fun t => (w t : EReal)) s =
      ⨆ a : A s, (M.reward s a : EReal) + ((∑' t, M.transition s a t * w t : ℝ≥0∞) : EReal) := by
  unfold bellman
  simp only [tv_coe]

theorem bellman_le_coe (M : Model S A) (w : S → ℝ≥0∞) (s : S) (c : ℝ≥0∞) :
    bellman M (fun t => (w t : EReal)) s ≤ (c : EReal) ↔
      ∀ a : A s, ENNReal.ofReal (M.reward s a) + ∑' t, M.transition s a t * w t ≤
        c + ENNReal.ofReal (-M.reward s a) := by
  rw [bellman_coe, iSup_le_iff]
  simp only [ereal_add_le_iff]

theorem bellman_mono (M : Model S A) (w w' : S → ℝ≥0∞) (h : w ≤ w') :
    bellman M (fun t => (w t : EReal)) ≤ bellman M (fun t => (w' t : EReal)) := by
  intro s
  rw [bellman_coe, bellman_coe]
  apply iSup_mono
  intro a
  gcongr
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (ENNReal.tsum_le_tsum fun t => mul_le_mul' le_rfl (h t))

theorem bellman_nonneg (M : Model S A) (h0 : ∀ s : S, ∃ a : A s, 0 ≤ M.reward s a)
    (w : S → ℝ≥0∞) (s : S) : 0 ≤ bellman M (fun t => (w t : EReal)) s := by
  rw [bellman_coe]
  obtain ⟨a, ha⟩ := h0 s
  refine le_trans ?_ (le_iSup _ a)
  exact add_nonneg (EReal.coe_nonneg.mpr ha) (EReal.coe_ennreal_nonneg _)

theorem coe_toENNReal_fun (v : S → EReal) (hv : ∀ s, 0 ≤ v s) :
    v = fun t => ((v t).toENNReal : EReal) := by
  funext t; exact (EReal.coe_toENNReal (hv t)).symm

theorem vi_nonneg (M : Model S A) (h0 : ∀ s : S, ∃ a : A s, 0 ≤ M.reward s a) :
    ∀ n s, 0 ≤ valueIterate M n s := by
  intro n
  induction n with
  | zero => intro s; exact le_refl _
  | succ n ih =>
    intro s
    show 0 ≤ bellman M (valueIterate M n) s
    rw [coe_toENNReal_fun _ ih]
    exact bellman_nonneg M h0 _ s

theorem tsum_iSup_mono {T : Type*} (f : ℕ → T → ℝ≥0∞) (hf : ∀ t, Monotone (fun n => f n t)) :
    ∑' t, ⨆ n, f n t = ⨆ n, ∑' t, f n t := by
  rw [ENNReal.tsum_eq_iSup_sum]
  simp_rw [ENNReal.tsum_eq_iSup_sum]
  rw [iSup_comm]
  congr 1; funext F
  exact ENNReal.finsetSum_iSup_of_monotone hf

/-- Reduction of value iteration to the minimal-solution property and the
supersolution comparison. -/
theorem vi_of_minimal [Countable S] [Nonempty S] [∀ s, Countable (A s)] [∀ s, Nonempty (A s)]
    (M : Model S A) (hM : PositiveBounded M)
    (hfix : InVPlus (optimalValue M) ∧ bellman M (optimalValue M) = optimalValue M)
    (hsup : ∀ v : S → EReal, InVPlus v → bellman M v ≤ v → optimalValue M ≤ v) :
    (∀ n : ℕ, InVPlus (valueIterate M n)) ∧
    ∀ s : S, ∃ l : ℝ, optimalValue M s = (l : EReal) ∧
      Monotone (fun n : ℕ => valueIterate M n s) ∧
      Filter.Tendsto (fun n : ℕ => valueIterate M n s) Filter.atTop (nhds (l : EReal)) := by
  obtain ⟨hV, hfixeq⟩ := hfix
  set V : S → ℝ≥0∞ := fun s => (optimalValue M s).toENNReal with hVdef
  have hVe : optimalValue M = fun t => (V t : EReal) := coe_toENNReal_fun _ (fun s => (hV s).1)
  have hVtop : ∀ s, V s ≠ ⊤ := fun s => EReal.toENNReal_ne_top_iff.mpr (hV s).2.ne
  have hnn := vi_nonneg M hM.2
  set u : ℕ → S → ℝ≥0∞ := fun n s => (valueIterate M n s).toENNReal with hudef
  have hue : ∀ n, valueIterate M n = fun t => (u n t : EReal) :=
    fun n => coe_toENNReal_fun _ (hnn n)
  have hsucc : ∀ n, valueIterate M (n + 1) = bellman M (fun t => (u n t : EReal)) := by
    intro n; rw [← hue n]; rfl
  -- iterates below the optimum
  have hle : ∀ n, u n ≤ V := by
    intro n
    induction n with
    | zero => intro s; simp [hudef, valueIterate]
    | succ n ih =>
      intro s
      have h1 : (u (n + 1) s : EReal) ≤ (V s : EReal) := by
        have := bellman_mono M _ _ ih s
        rw [← hsucc n, ← hVe, hfixeq, hue (n + 1)] at this
        rw [hVe] at this
        exact this
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h1
  -- monotone
  have hmono : ∀ s, Monotone (fun n => u n s) := by
    have : ∀ n, u n ≤ u (n + 1) := by
      intro n
      induction n with
      | zero => intro s; simp [hudef, valueIterate]
      | succ n ih =>
        intro s
        have := bellman_mono M _ _ ih s
        rw [← hsucc n, ← hsucc (n + 1), hue (n + 1), hue (n + 2)] at this
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp this
    intro s
    exact monotone_nat_of_le_succ (fun n => this n s)
  set U : S → ℝ≥0∞ := fun s => ⨆ n, u n s with hUdef
  have hUV : U ≤ V := fun s => iSup_le (fun n => hle n s)
  -- U is a supersolution
  have hsuper : bellman M (fun t => (U t : EReal)) ≤ fun t => (U t : EReal) := by
    intro s
    rw [bellman_le_coe]
    intro a
    have hT : ∑' t, M.transition s a t * U t = ⨆ n, ∑' t, M.transition s a t * u n t := by
      simp only [hUdef, ENNReal.mul_iSup]
      apply tsum_iSup_mono
      intro t i j hij
      exact mul_le_mul' le_rfl (hmono t hij)
    rw [hT, ENNReal.add_iSup]
    apply iSup_le
    intro n
    have h1 : bellman M (fun t => (u n t : EReal)) s ≤ (u (n + 1) s : EReal) := by
      rw [← hsucc n, hue (n + 1)]
    rw [bellman_le_coe] at h1
    refine le_trans (h1 a) ?_
    gcongr
    exact le_iSup (fun n => u n s) (n + 1)
  have hUin : InVPlus (fun t => (U t : EReal)) := by
    intro s
    refine ⟨EReal.coe_ennreal_nonneg _, ?_⟩
    exact lt_top_iff_ne_top.mpr (fun h => (lt_of_le_of_lt (hUV s) (hVtop s).lt_top).ne (EReal.coe_ennreal_eq_top_iff.mp h))
  have hVU : V ≤ U := by
    intro s
    have := hsup _ hUin hsuper s
    rw [hVe] at this
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp this
  refine ⟨?_, ?_⟩
  · intro n s
    rw [hue n]
    refine ⟨EReal.coe_ennreal_nonneg _, ?_⟩
    exact lt_top_iff_ne_top.mpr (fun h => (lt_of_le_of_lt (hle n s) (hVtop s).lt_top).ne (EReal.coe_ennreal_eq_top_iff.mp h))
  · intro s
    refine ⟨(V s).toReal, ?_, ?_, ?_⟩
    · rw [hVe]; exact (EReal.coe_ennreal_toReal (hVtop s)).symm
    · intro i j hij
      simp only [hue]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (hmono s hij)
    · have h1 : Filter.Tendsto (fun n => u n s) Filter.atTop (nhds (U s)) :=
        tendsto_atTop_iSup (hmono s)
      have h2 := (continuous_coe_ennreal_ereal.tendsto _).comp h1
      have h3 : ((V s).toReal : EReal) = ((U s : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_toReal (hVtop s), le_antisymm (hVU s) (hUV s)]
      rw [h3]
      convert h2 using 1
      funext n
      simp only [Function.comp_apply, hue]

end VIaux

theorem solution {S : Type*} {A : S → Type*}
    [Countable S] [Nonempty S] [∀ s, Countable (A s)] [∀ s, Nonempty (A s)]
    (M : Model S A) (hM : PositiveBounded M) :
    (∀ n : ℕ, InVPlus (valueIterate M n)) ∧
    ∀ s : S, ∃ l : ℝ, optimalValue M s = (l : EReal) ∧
      Monotone (fun n : ℕ => valueIterate M n s) ∧
      Filter.Tendsto (fun n : ℕ => valueIterate M n s) Filter.atTop (nhds (l : EReal)) := by
  have h := minimal_solution M hM
  exact VIaux.vi_of_minimal M hM ⟨h.1, h.2.1⟩
    (fun v hv hb => supersolution_bound M hM v hv hb)

