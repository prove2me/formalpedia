-- Prove2me | solution 1 for HumanAIProd.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T18:56:56.700214+00:00
-- url     : https://prove2.me/submissions/84e0ae9c-0e46-4917-8269-44603749f701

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

private lemma weightPos {N : ℕ} {r : ℕ → ℝ} {μ : ℝ} (hr : ∀ i ∈ Finset.Icc 1 N, 0 < r i)
    (hμ : 0 < μ) {i : ℕ} (hi : i ∈ Finset.Icc 1 N) : 0 < stationary N r μ i := by
  have pos (k : ℕ) (hk : k ∈ Finset.Icc 1 N) : 0 < ∏ j ∈ Finset.Ico 1 k, r j / μ := by
    apply Finset.prod_pos
    intro j hj
    exact div_pos (hr j (by simp only [Finset.mem_Ico, Finset.mem_Icc] at *; omega)) hμ
  exact div_pos (pos i hi) (Finset.sum_pos pos ⟨i, hi⟩)

private lemma sorted {N : ℕ} {s : ℕ → ℝ} (hs : ∀ i, 1 ≤ i → i < N → s i ≤ s (i+1))
    {i k : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) (hk : k ≤ N) : s i ≤ s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hs k (by omega) (by omega))

theorem solution (p lam : ℝ → ℝ) (γ μ : ℝ) (N : ℕ) (s : ℕ → ℝ) (z : ℝ) (hγ : 0 < γ)
    (hp : IsProductionFn p γ) (hlam : IsTransition lam) (hμ : 0 < μ) (hN : 2 ≤ N)
    (hS : IsSkillSet N s) (hs1 : s 1 = 0) (hz0 : 0 ≤ z) (hz : z ≤ min (xstar p γ) (s 2))
    (hl : lam 0 < μ) :
    prodSS p (fun s a => s + a) γ lam μ N s (xstar p γ) *
        (1 / (1 + lam z / μ) * (p (xstar p γ) + lam z / μ * p (xstar p γ + s 2 - z))) ≤
      (p (xstar p γ) + ((N : ℝ) - 1) * (lam 0 / μ) * p (xstar p γ + s N)) *
        prodSS p (fun s a => s + a) γ lam μ N s (xstar p γ - z) := by
  let h := fun s a : ℝ => s+a
  let x := xstar p γ
  let r (a : ℝ) (i : ℕ) := lam (effort1 p h γ (s i) a)
  let W (a : ℝ) := stationary N (r a) μ
  let I := Finset.Icc 1 N
  have h1 : 1 ∈ I := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have h2 : 2 ∈ I := Finset.mem_Icc.mpr ⟨by omega,hN⟩
  have hs (i : ℕ) (hi : i ∈ I) : 0 ≤ s i := hS.2.1.trans
    (sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) le_rfl (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  obtain ⟨hzx,hzs⟩ := le_min_iff.mp hz
  have hx := hz0.trans hzx
  have hxz := sub_nonneg.mpr hzx
  have form (a : ℝ) (ha : 0 ≤ a) (i : ℕ) (hi : i ∈ I) := shift hp h (s i) a (add_nonneg (hs i hi) ha)
  have pos (a : ℝ) (ha : 0 ≤ a) (i : ℕ) (hi : i ∈ I) : 0 < r a i := by
    unfold r
    rw [(form a ha i hi).1]
    exact hlam.pos _ (le_max_right _ _)
  have wp (a : ℝ) (ha : 0 ≤ a) (i : ℕ) (hi : i ∈ I) : 0 < W a i := weightPos (pos a ha) hμ hi
  have total (a : ℝ) (ha : 0 ≤ a) : ∑ i ∈ I, W a i = 1 := by
    have hd : 0 < ∑ j ∈ I, ∏ k ∈ Finset.Ico 1 j, r a k / μ := by
      apply Finset.sum_pos _ ⟨1,h1⟩
      intro j hj
      apply Finset.prod_pos
      intro i hi
      exact div_pos (pos a ha i (by simp only [I,Finset.mem_Icc,Finset.mem_Ico] at hj hi ⊢; omega)) hμ
    unfold W stationary
    rw [← Finset.sum_div, div_self hd.ne']
  have recu (a : ℝ) (i : ℕ) (hi : 1 ≤ i) : W a (i+1) = W a i * (r a i / μ) := by
    unfold W stationary
    rw [Finset.prod_Ico_succ_top hi]
    ring
  let A := p x
  let B := p (x+s N)
  let C := p (x+s 2-z)
  have hA : 0 ≤ A := hp.nonneg _ hx
  have hB : 0 ≤ B := hp.nonneg _ (add_nonneg hx (hs N (Finset.mem_Icc.mpr ⟨hS.1,le_rfl⟩)))
  have hAC : A ≤ C := hp.mono hx (by exact show 0 ≤ x+s 2-z by linarith) (by linarith)
  have hC := hA.trans hAC
  let l := lam 0 / μ
  let u := lam z / μ
  have hl0 : 0 < l := div_pos (hlam.pos 0 le_rfl) hμ
  have hu : 0 < u := div_pos (hlam.pos z hz0) hμ
  have hW (i : ℕ) (hi : i ∈ I) : W x i ≤ 1 := by
    rw [← total x hx]
    exact Finset.single_le_sum (fun j hj => (wp x hx j hj).le) hi
  have ul : prodSS p h γ lam μ N s x ≤ A + ((N:ℝ)-1)*l*B := by
    change ∑ i ∈ I, W x i * pstar1 p h γ (s i) x ≤ _
    rw [← Finset.sum_erase_add _ _ h1, add_comm]
    apply add_le_add
    · rw [(form x hx 1 h1).2]
      simp only [h,hs1,zero_add,x,max_self]
      exact mul_le_of_le_one_left hA (hW 1 h1)
    · calc
        _ ≤ ∑ _i ∈ I.erase 1, l*B := by
          apply Finset.sum_le_sum
          intro i hi
          obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
          obtain ⟨hi1,hiN⟩ := Finset.mem_Icc.mp hi
          have hj : i-1 ∈ I := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
          have hr : r x (i-1) = lam 0 := by
            unfold r
            rw [(form x hx _ hj).1]
            exact congrArg lam (max_eq_right (show x-(s (i-1)+x) ≤ 0 by linarith [hs _ hj]))
          have hwi := recu x (i-1) (by omega)
          rw [Nat.sub_add_cancel hi1,hr] at hwi
          have hw : W x i ≤ l := hwi.le.trans (mul_le_of_le_one_left hl0.le (hW _ hj))
          have hsi := sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) hi1 hiN le_rfl
          rw [(form x hx i hi).2]
          have hmax : max x (h (s i) x) ≤ x+s N := by
            unfold h
            exact max_le (by linarith [hs i hi]) (by linarith)
          have hn := hx.trans (le_max_left x (h (s i) x))
          exact mul_le_mul hw (hp.mono hn (hn.trans hmax) hmax) (hp.nonneg _ hn) hl0.le
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem h1]
          have hI : I.card = N := by simp [I,Nat.card_Icc]
          rw [hI,Nat.cast_sub hS.1,Nat.cast_one]
          ring
  have low : 1/(1+u)*(A+u*C) ≤ prodSS p h γ lam μ N s (x-z) := by
    let a := x-z
    have hrec : W a 2 = W a 1 * u := by
      rw [recu a 1 le_rfl]
      unfold r u
      rw [(form a hxz 1 h1).1]
      simp [h,hs1,a,show xstar p γ = x from rfl,max_eq_left hz0]
    have hpair : W a 1 + W a 2 ≤ 1 := by
      rw [← total a hxz]
      rw [← Finset.sum_erase_add _ _ h1,add_comm]
      exact add_le_add_left (Finset.single_le_sum (fun j hj => (wp a hxz j (Finset.mem_erase.mp hj).2).le)
        (Finset.mem_erase.mpr ⟨show (2:ℕ) ≠ 1 by decide,h2⟩)) _
    have hw : W a 1 ≤ 1/(1+u) := (le_div_iff₀ (by positivity)).2 (by linarith)
    change _ ≤ ∑ i ∈ I, W a i * pstar1 p h γ (s i) a
    have ht := total a hxz
    rw [← Finset.sum_erase_add _ _ h1] at ht ⊢
    rw [(form a hxz 1 h1).2]
    have hmax : max x (h (s 1) a) = x := max_eq_left (by simp [h,hs1,a,hz0])
    change _ ≤ _ + W a 1 * p (max x (h (s 1) a))
    rw [hmax]
    calc
      _ ≤ (∑ i ∈ I.erase 1, W a i * C) + W a 1 * A := by
        rw [← Finset.sum_mul,show (∑ i ∈ I.erase 1, W a i) = 1-W a 1 by linarith]
        have ht' : 1/(1+u)*(A+u*C) = C - 1/(1+u)*(C-A) := by field_simp; ring
        rw [ht']
        linarith only [mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hAC)]
      _ ≤ _ := by
        apply add_le_add_left
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hne,hi⟩ := Finset.mem_erase.mp hi
        obtain ⟨hi1,hiN⟩ := Finset.mem_Icc.mp hi
        have hsi := sorted (fun j h1 h2 => (hS.2.2 j h1 h2).le) (by decide : 1 ≤ 2) (by omega : 2 ≤ i) hiN
        rw [(form a hxz i hi).2]
        apply mul_le_mul_of_nonneg_left _ (wp a hxz i hi).le
        exact hp.mono (show 0 ≤ x+s 2-z by linarith) (hx.trans (le_max_left _ _))
          ((show x+s 2-z ≤ s i + (x-z) by linarith).trans (le_max_right _ _))
  have hn : 0 ≤ 1/(1+u)*(A+u*C) := by positivity
  have hn' : 0 ≤ A + ((N:ℝ)-1)*l*B := by
    have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast hS.1
    exact add_nonneg hA (mul_nonneg (mul_nonneg (sub_nonneg.2 hN') hl0.le) hB)
  exact mul_le_mul ul low hn hn'
