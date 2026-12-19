-- Prove2me | solution 1 for HumanAIProd.proposition_3_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:50.290503+00:00
-- url     : https://prove2.me/submissions/3cbbb49e-ce29-4c83-992d-d5f48a1abd99

import Mathlib
import Definitions.hex_b5.hex_e4.Def_HumanAIProd_Model

open HumanAIProd Set Filter

private lemma optimizer (f : ℝ → ℝ) (hf : Continuous f) (tail : ∀ᶠ x in atTop, f x < f 0) :
    IsGreatest {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x} (largestMaximizer f) := by
  obtain ⟨R, hR⟩ := eventually_atTop.1 tail
  let S := {x : ℝ | 0 ≤ x ∧ ∀ y, 0 ≤ y → f y ≤ f x}
  have h0 : 0 ≤ max R 0 := le_max_right _ _
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 h0) hf.continuousOn
  have hne : S.Nonempty := by
    refine ⟨x, hx.1, fun y hy => ?_⟩
    rcases le_total y (max R 0) with h | h
    · exact hmax ⟨hy, h⟩
    · exact (hR y ((le_max_left _ _).trans h)).le.trans (hmax ⟨le_rfl, h0⟩)
  have hb : BddAbove S := by
    refine ⟨R, fun x hx => ?_⟩
    exact le_of_not_gt fun h => (hR x h.le).not_ge (hx.2 0 le_rfl)
  have hc : IsClosed S := by
    change IsClosed (Ici (0 : ℝ) ∩ {x | ∀ y, 0 ≤ y → f y ≤ f x})
    simp only [ofPred_forall]
    exact isClosed_Ici.inter (isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const hf)
  exact ⟨hc.csSup_mem hne hb, fun _ hx => le_csSup hb hx⟩

private lemma identify (f : ℝ → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hm : ∀ y, 0 ≤ y → f y ≤ f x) (hs : ∀ y, x < y → f y < f x) :
    largestMaximizer f = x := by
  apply IsGreatest.csSup_eq
  exact ⟨⟨hx, hm⟩, fun y hy => le_of_not_gt fun h => (hs y h).not_ge (hy.2 x hx)⟩

private lemma growthTail {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ) (a b : ℝ) :
    ∀ᶠ e in atTop, p (e + a) - γ * e < b := by
  obtain ⟨c, hc, hh⟩ := hp.growth
  obtain ⟨R, hR⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (R - a),
    eventually_gt_atTop ((c * a - b) / (γ - c))] with e he he'
  have ht := (div_lt_iff₀ (sub_pos.mpr hc)).mp he'
  nlinarith [hR (e+a) (by linarith)]

private lemma shift {p : ℝ → ℝ} {γ : ℝ} (hp : IsProductionFn p γ)
    (h : ℝ → ℝ → ℝ) (s a : ℝ) (ha : 0 ≤ h s a) :
    effort1 p h γ s a = max (xstar p γ - h s a) 0 ∧
      pstar1 p h γ s a = p (max (xstar p γ) (h s a)) := by
  let x := xstar p γ
  have H : IsGreatest {t : ℝ | 0 ≤ t ∧ ∀ y, 0 ≤ y → p y - γ*y ≤ p t - γ*t} x := by
    apply optimizer
    · exact hp.diff.continuous.sub (continuous_const.mul continuous_id)
    · simpa using growthTail hp 0 (p 0)
  have strict : ∀ y, x < y → p y - γ*y < p x - γ*x := by
    intro y hy
    by_contra! hn
    exact hy.not_ge (H.2 (show y ∈ _ from ⟨H.1.1.trans hy.le, fun z hz => (H.1.2 z hz).trans hn⟩))
  have E : effort1 p h γ s a = max (x - h s a) 0 := by
    rcases le_or_gt (h s a) x with hl | hl
    · rw [max_eq_left (by linarith : 0 ≤ x - h s a)]
      apply identify _ _ (by linarith)
      · intro y hy
        rw [sub_add_cancel]
        linarith [H.1.2 (y+h s a) (add_nonneg hy ha)]
      · intro y hy
        rw [sub_add_cancel]
        linarith [strict (y+h s a) (by linarith)]
    · rw [max_eq_right (by linarith : x - h s a ≤ 0)]
      have dec : ∀ y, 0 < y → p (y+h s a) - γ*y < p (0+h s a) - γ*0 := by
        intro y hy
        have hi := hp.concave.slope_anti_adjacent H.1.1 (show y+h s a ∈ Ici 0 from add_nonneg hy.le ha)
          hl (by linarith)
        have hd : (p (h s a) - p x) / (h s a - x) < γ :=
          (div_lt_iff₀ (sub_pos.mpr hl)).2 (by linarith [strict _ hl])
        have hlt := (div_lt_iff₀ (by linarith : 0 < y+h s a-h s a)).1 (hi.trans_lt hd)
        rw [zero_add]
        linarith
      apply identify _ _ le_rfl _ dec
      intro y hy
      rcases hy.eq_or_lt with rfl | hy
      · exact le_rfl
      · exact (dec y hy).le
  refine ⟨E, ?_⟩
  unfold pstar1
  rw [E, ← max_add_add_right, sub_add_cancel, zero_add]

private lemma sorted {N : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ i → i < N → s i ≤ s (i+1))
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N) : s i ≤ s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hs k (by omega) (by omega))

private lemma ratio {N k : ℕ} {X Y : ℕ → ℝ} (hk : k ≤ N)
    (hx : 0 < ∑ i ∈ Finset.Icc 1 N, X i) (hy : 0 < ∑ i ∈ Finset.Icc 1 N, Y i)
    (h : ∀ i j, 1 ≤ i → i ≤ k → k < j → j ≤ N → X i * Y j ≤ Y i * X j) :
    (∑ i ∈ Finset.Icc 1 k, X i) / (∑ i ∈ Finset.Icc 1 N, X i) ≤
    (∑ i ∈ Finset.Icc 1 k, Y i) / (∑ i ∈ Finset.Icc 1 N, Y i) := by
  let S := Finset.Icc 1 k
  let T := Finset.Icc 1 N
  have sub : S ⊆ T := fun i hi => Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hi).1, (Finset.mem_Icc.mp hi).2.trans hk⟩
  have aux : (∑ i ∈ S, X i) * (∑ j ∈ T \ S, Y j) ≤ (∑ i ∈ S, Y i) * (∑ j ∈ T \ S, X j) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    simp only [S,T,Finset.mem_sdiff, Finset.mem_Icc] at hi hj
    exact h i j hi.1 hi.2 (by omega) hj.1.2
  apply (div_le_div_iff₀ hx hy).2
  rw [← Finset.sum_sdiff sub, ← Finset.sum_sdiff sub]
  dsimp [S,T] at aux
  linarith only [aux]

private lemma productCross {x y : ℕ → ℝ} {S T : Finset ℕ} (hs : S ⊆ T)
    (h : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ x i) :
    (∏ i ∈ S, x i) * (∏ j ∈ T, y j) ≤ (∏ i ∈ S, y i) * (∏ j ∈ T, x j) := by
  have px := Finset.prod_nonneg (s := S) (f := x) fun i hi => (h i (hs hi)).1.trans (h i (hs hi)).2
  have py := Finset.prod_nonneg (s := S) (f := y) fun i hi => (h i (hs hi)).1
  have hle : (∏ i ∈ T \ S, y i) ≤ ∏ i ∈ T \ S, x i :=
    Finset.prod_le_prod (fun i hi => (h i (Finset.mem_sdiff.mp hi).1).1)
      (fun i hi => (h i (Finset.mem_sdiff.mp hi).1).2)
  rw [← Finset.prod_sdiff hs, ← Finset.prod_sdiff hs]
  linarith only [mul_le_mul_of_nonneg_left hle (mul_nonneg px py)]

theorem solution (p : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (γ : ℝ) (lam : ℝ → ℝ) (μ : ℝ) (N : ℕ)
    (s : ℕ → ℝ) (hγ : 0 < γ) (hp : IsProductionFn p γ) (hh : IsInteraction h)
    (hlam : IsTransition lam) (hμ : 0 < μ) (hS : IsSkillSet N s)
    (al ah : ℝ) (hal : 0 ≤ al) (hlh : al < ah) (k : ℕ) (hk : k ∈ Finset.Icc 1 N) :
    ∑ i ∈ Finset.Icc 1 k, piSS p h γ lam μ N s al i ≤
      ∑ i ∈ Finset.Icc 1 k, piSS p h γ lam μ N s ah i := by
  let r (a : ℝ) (i : ℕ) := lam (effort1 p h γ (s i) a) / μ
  let X (a : ℝ) (j : ℕ) := ∏ i ∈ Finset.Ico 1 j, r a i
  have hs (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : 0 ≤ s i := hS.2.1.trans
    (sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) le_rfl (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have he (a : ℝ) (ha : 0 ≤ a) (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :=
    (shift hp h (s i) a (hh.nonneg _ _ (hs i hi) ha)).1
  have hpos (a : ℝ) (ha : 0 ≤ a) (i : ℕ) (hi : i ∈ Finset.Icc 1 N) : 0 < r a i := by
    unfold r
    rw [he a ha i hi]
    exact div_pos (hlam.pos _ (le_max_right _ _)) hμ
  have ht (a : ℝ) (ha : 0 ≤ a) : 0 < ∑ j ∈ Finset.Icc 1 N, X a j := by
    apply Finset.sum_pos _ ⟨k,hk⟩
    intro j hj
    apply Finset.prod_pos
    intro i hi
    exact hpos a ha i (by simp only [Finset.mem_Icc, Finset.mem_Ico] at *; omega)
  unfold piSS stationary
  rw [← Finset.sum_div, ← Finset.sum_div]
  apply ratio (Finset.mem_Icc.mp hk).2 (ht al hal) (ht ah (hal.trans hlh.le))
  intro i j hi hik hkj hj
  apply productCross
  · intro t ht'
    simp only [Finset.mem_Ico] at *
    omega
  · intro t ht'
    have htN : t ∈ Finset.Icc 1 N := by simp only [Finset.mem_Icc, Finset.mem_Ico] at *; omega
    refine ⟨(hpos ah (hal.trans hlh.le) t htN).le, ?_⟩
    unfold r
    rw [he al hal t htN, he ah (hal.trans hlh.le) t htN]
    apply div_le_div_of_nonneg_right _ hμ.le
    apply hlam.mono.monotoneOn (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _))
    exact max_le_max (sub_le_sub_left (hh.mono_a _ (hs t htN) hal (hal.trans hlh.le) hlh).le _) le_rfl
