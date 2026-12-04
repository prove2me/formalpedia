-- Prove2me | solution 1 for DelayedGamesMAO.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T02:55:37.963338+00:00
-- url     : https://prove2.me/submissions/63697dbf-cdbb-48c3-a198-0e7ed42805fa

import Mathlib
import Definitions.hex_a4.hex_d8.Def_DelayedGamesMAO_observed
import Definitions.hex_75.hex_64.Def_DelayedGamesMAO_newObs
import Definitions.hex_ad.hex_65.Def_DelayedGamesMAO_q

set_option autoImplicit false

open DelayedGamesMAO

theorem solution (T : ℕ) (hT : 1 ≤ T) (d : ℕ → ℕ) (hd : ∀ t ∈ Finset.Icc 1 T, t + d t ≤ T)
    (lam : ℕ → ℝ) (hlam : ∀ t ∈ Finset.Icc 1 T, 0 ≤ lam t)
    (γ : ℝ) (hγ : 0 < γ) (hγlam : ∀ t ∈ Finset.Icc 1 T, lam t ≤ γ ^ 2)
    (α : ℕ → ℝ) (hα : ∀ t ∈ Finset.Icc 1 T, 0 < α t ∧ α t ≤ 1 / (q d t : ℝ))
    (η : ℕ → ℝ) (hη1 : η 1 = 0)
    (hη : ∀ t ∈ Finset.Icc 1 T,
      η (t + 1) = η t + ∑ s ∈ newObs d t, lam s / (γ + η s * α s)) :
    (∀ t ∈ Finset.Icc 1 T, η t ≤ η (t + 1)) ∧
      (∀ t ∈ Finset.Icc 1 T, η (t + 1) = ∑ s ∈ observed d (t + 1), lam s / (γ + η s * α s)) ∧
      η (T + 1) = ∑ t ∈ Finset.Icc 1 T, lam t / (γ + η t * α t) ∧
      η (T + 1) ≤ Real.sqrt (2 * ∑ t ∈ Finset.Icc 1 T, lam t / α t) := by
  have hη0 : ∀ t, t ≤ T → ∀ r, 1 ≤ r → r ≤ t + 1 → 0 ≤ η r := by
    intro t
    induction t with
    | zero =>
      intro _ r h1 h2
      have : r = 1 := by omega
      rw [this, hη1]
    | succ t ih =>
      intro ht r h1 h2
      rcases Nat.lt_or_ge r (t + 2) with h | h
      · exact ih (by omega) r h1 (by omega)
      · have hr : r = t + 1 + 1 := by omega
        rw [hr, hη (t + 1) (Finset.mem_Icc.mpr ⟨by omega, ht⟩)]
        refine add_nonneg (ih (by omega) (t + 1) (by omega) le_rfl)
          (Finset.sum_nonneg fun s hs => ?_)
        simp only [newObs, Finset.mem_filter, Finset.mem_Icc] at hs
        have hs0 := ih (by omega) s hs.1.1 (by omega)
        have hαs := (hα s (Finset.mem_Icc.mpr ⟨hs.1.1, by omega⟩)).1
        have hl := hlam s (Finset.mem_Icc.mpr ⟨hs.1.1, by omega⟩)
        exact div_nonneg hl (by positivity)
  have hηnn : ∀ r ∈ Finset.Icc 1 T, 0 ≤ η r := fun r hr => by
    rw [Finset.mem_Icc] at hr
    exact hη0 T le_rfl r hr.1 (by omega)
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℝ, ∀ r, x r = lam r / (γ + η r * α r) := ⟨_, fun _ => rfl⟩
  have hden : ∀ r ∈ Finset.Icc 1 T, 0 < γ + η r * α r := fun r hr => by
    have h1 := hηnn r hr
    have h2 := (hα r hr).1
    positivity
  have hx0 : ∀ r ∈ Finset.Icc 1 T, 0 ≤ x r := fun r hr => by
    rw [hx]; exact div_nonneg (hlam r hr) (hden r hr).le
  have hxγ : ∀ r ∈ Finset.Icc 1 T, x r ≤ γ := fun r hr => by
    rw [hx, div_le_iff₀ (hden r hr)]
    have h1 := hηnn r hr
    have h2 := (hα r hr).1.le
    nlinarith [hγlam r hr, mul_nonneg hγ.le (mul_nonneg h1 h2)]
  have hη' : ∀ t ∈ Finset.Icc 1 T, η (t + 1) = η t + ∑ s ∈ newObs d t, x s := fun t ht => by
    rw [hη t ht]; simp_rw [hx]
  have p1 : ∀ t ∈ Finset.Icc 1 T, η t ≤ η (t + 1) := fun t ht => by
    rw [hη' t ht]
    have : 0 ≤ ∑ s ∈ newObs d t, x s := Finset.sum_nonneg fun s hs => hx0 s (by
      simp only [newObs, Finset.mem_filter, Finset.mem_Icc] at hs
      rw [Finset.mem_Icc] at ht ⊢
      omega)
    linarith
  have hobs : ∀ t, 1 ≤ t → t ≤ T + 1 → η t = ∑ s ∈ observed d t, x s := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base => intro _; rw [hη1]; simp [observed]
    | succ t h1 ih =>
      intro ht
      rw [hη' t (Finset.mem_Icc.mpr ⟨h1, by omega⟩), ih (by omega)]
      have hU : observed d (t + 1) = observed d t ∪ newObs d t := by
        ext s
        simp only [observed, newObs, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        omega
      have hD : Disjoint (observed d t) (newObs d t) := by
        rw [Finset.disjoint_left]
        intro s h1 h2
        simp only [observed, newObs, Finset.mem_filter, Finset.mem_Icc] at h1 h2
        omega
      rw [hU, Finset.sum_union hD]
  have p2 : ∀ t ∈ Finset.Icc 1 T,
      η (t + 1) = ∑ s ∈ observed d (t + 1), lam s / (γ + η s * α s) := fun t ht => by
    rw [Finset.mem_Icc] at ht
    rw [hobs (t + 1) (by omega) (by omega)]
    simp_rw [hx]
  have hall : observed d (T + 1) = Finset.Icc 1 T := by
    unfold observed
    rw [Nat.add_sub_cancel]
    exact Finset.filter_true_of_mem fun s hs => Nat.lt_succ_of_le (hd s hs)
  have p3 : η (T + 1) = ∑ t ∈ Finset.Icc 1 T, lam t / (γ + η t * α t) := by
    rw [hobs (T + 1) (by omega) le_rfl, hall]
    simp_rw [hx]
  refine ⟨p1, p2, p3, ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℝ, ∀ t, G t = ∑ r ∈ Finset.Icc 1 t, x r := ⟨_, fun _ => rfl⟩
  have hG0 : ∀ t, t ≤ T → 0 ≤ G t := fun t ht => by
    rw [hG]
    exact Finset.sum_nonneg fun r hr => hx0 r (by rw [Finset.mem_Icc] at hr ⊢; omega)
  have hGs : ∀ t, G (t + 1) = G t + x (t + 1) := fun t => by
    rw [hG, hG, Finset.sum_Icc_succ_top (by omega)]
  have hstep : ∀ t, t < T → x (t + 1) * (G t + γ) ≤ lam (t + 1) / α (t + 1) := by
    intro t ht
    have hmem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, ht⟩
    obtain ⟨hα0, hα1⟩ := hα (t + 1) hmem
    have hsplit : G t = η (t + 1) + ∑ r ∈ pending d (t + 1), x r := by
      rw [hG, hobs (t + 1) (by omega) (by omega)]
      unfold observed pending
      rw [Nat.add_sub_cancel,
        ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 t) (fun s => s + d s < t + 1)]
      congr 2
      apply Finset.filter_congr
      intro s _
      omega
    have hpend : ∑ r ∈ pending d (t + 1), x r ≤ (pending d (t + 1)).card * γ := by
      rw [← nsmul_eq_mul]
      apply Finset.sum_le_card_nsmul
      intro r hr
      apply hxγ
      simp only [pending, Finset.mem_filter, Finset.mem_Icc] at hr
      rw [Finset.mem_Icc]
      omega
    have hq : (q d (t + 1) : ℝ) = (pending d (t + 1)).card + 1 := by
      unfold q active
      rw [Finset.card_insert_of_notMem (by simp [pending])]
      push_cast
      ring
    rw [hq] at hα1
    have hP : α (t + 1) * ((pending d (t + 1)).card + 1) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hα1
      exact hα1
    have hxdef : x (t + 1) * (γ + η (t + 1) * α (t + 1)) = lam (t + 1) := by
      rw [hx, div_mul_cancel₀ _ (hden (t + 1) hmem).ne']
    have hx0' := hx0 (t + 1) hmem
    have key : α (t + 1) * (G t + γ) ≤ γ + η (t + 1) * α (t + 1) := by
      rw [hsplit]
      have h1 := mul_le_mul_of_nonneg_left hpend hα0.le
      have h2 := mul_le_mul_of_nonneg_right hP hγ.le
      linarith
    rw [le_div_iff₀ hα0]
    calc x (t + 1) * (G t + γ) * α (t + 1) = x (t + 1) * (α (t + 1) * (G t + γ)) := by ring
      _ ≤ x (t + 1) * (γ + η (t + 1) * α (t + 1)) := mul_le_mul_of_nonneg_left key hx0'
      _ = lam (t + 1) := hxdef
  have hpot : ∀ t, t ≤ T → G t ^ 2 ≤ 2 * ∑ s ∈ Finset.Icc 1 t, lam s / α s := by
    intro t
    induction t with
    | zero => intro _; rw [hG]; simp
    | succ t ih =>
      intro ht
      rw [Finset.sum_Icc_succ_top (by omega), hGs]
      have h1 := ih (by omega)
      have h2 := hstep t (by omega)
      have hmem : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨by omega, ht⟩
      have h3 := hx0 (t + 1) hmem
      have h4 := hxγ (t + 1) hmem
      have h5 := hG0 t (by omega)
      nlinarith [mul_le_mul_of_nonneg_left h4 h3, mul_nonneg h3 hγ.le]
  have hfin : ∑ t ∈ Finset.Icc 1 T, lam t / (γ + η t * α t) = G T := by
    rw [hG]; simp_rw [hx]
  rw [p3, hfin]
  exact le_trans (le_of_eq (Real.sqrt_sq (hG0 T le_rfl)).symm) (Real.sqrt_le_sqrt (hpot T le_rfl))
