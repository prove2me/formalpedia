-- Prove2me | solution 1 for SmallLossGraph.proof_thm_3_6_item_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T11:18:57.208151+00:00
-- url     : https://prove2.me/submissions/cc8a475d-04d3-472e-a5b9-cc226cfb7161

import Mathlib
import Definitions.hex_dc.hex_fb.Def_SmallLossGraph_Protocol
import Definitions.hex_7b.hex_15.Def_SmallLossGraph_Freezing
import Definitions.hex_79.hex_ee.Def_SmallLossGraph_Run

open scoped BigOperators

namespace SmallLossGraph

theorem pathSum_le_one {d : ℕ} (G : List (Fin d) → Fin d → ℝ) (hG0 : ∀ h i, 0 ≤ G h i)
    (hG1 : ∀ h, ∑ i, G h i ≤ 1) :
    ∀ T : ℕ, ∑ s : Fin T → Fin d, ∏ t : Fin T, G ((List.ofFn s).take t) (s t) ≤ 1 := by
  intro T
  induction T with
  | zero => simp
  | succ T ih =>
    rw [← (Fin.snocEquiv (fun _ => Fin d)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine le_trans (Finset.sum_le_sum fun s' _ => ?_) ih
    have key : ∀ a : Fin d, ∏ t : Fin (T+1),
        G ((List.ofFn ((Fin.snocEquiv fun _ => Fin d) (a, s'))).take t)
          ((Fin.snocEquiv fun _ => Fin d) (a, s') t)
        = (∏ t : Fin T, G ((List.ofFn s').take t) (s' t)) * G (List.ofFn s') a := by
      intro a
      rw [Fin.prod_univ_castSucc]
      have hL : List.ofFn ((Fin.snocEquiv fun _ => Fin d) (a, s')) = List.ofFn s' ++ [a] := by
        rw [List.ofFn_succ']
        simp [Fin.snocEquiv, List.concat_eq_append]
      simp only [hL]
      congr 1
      · refine Finset.prod_congr rfl fun t _ => ?_
        rw [List.take_append_of_le_length (by simp)]
        simp [Fin.snocEquiv]
      · simp [Fin.snocEquiv]
    simp only [key, ← Finset.mul_sum]
    have h0 : 0 ≤ ∏ t : Fin T, G ((List.ofFn s').take t) (s' t) :=
      Finset.prod_nonneg fun _ _ => hG0 _ _
    calc _ ≤ (∏ t : Fin T, G ((List.ofFn s').take t) (s' t)) * 1 :=
          mul_le_mul_of_nonneg_left (hG1 _) h0
      _ = _ := mul_one _

theorem sampling_nonneg {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (hp : ∀ i, 0 ≤ p i)
    (γ γ' : ℝ) (i : Fin d) : 0 ≤ sampling G p γ γ' i := by
  unfold sampling
  split_ifs with h1 h2
  · exact hp i
  · exact le_refl 0
  · exact div_nonneg (hp i) (by linarith)

theorem sampling_sum {d : ℕ} (G : SimpleGraph (Fin d)) (p : Fin d → ℝ) (hp1 : ∑ i, p i = 1)
    (γ γ' : ℝ) : ∑ i, sampling G p γ γ' i = 1 := by
  classical
  unfold sampling
  by_cases h1 : 1 - ∑ j ∈ frozen G p γ γ', p j ≤ 0
  · simp only [h1, if_true]; convert hp1
  · simp only [h1, if_false]
    push Not at h1
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, ← Finset.sum_div]
    have : ∑ x ∈ Finset.univ.filter (fun x => x ∉ frozen G p γ γ'), p x
        = 1 - ∑ j ∈ frozen G p γ γ', p j := by
      rw [← hp1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x ∈ frozen G p γ γ')]
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    convert div_self h1.ne' using 2

theorem exp_mul_le {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp (Real.log (1 + ε) * x) ≤ 1 + ε * x := by
  have h := convexOn_exp.2 (Set.mem_univ (Real.log (1 + ε))) (Set.mem_univ 0) hx0
    (sub_nonneg.2 hx1) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  rw [Real.exp_log (by linarith)] at h
  calc _ = Real.exp (x * Real.log (1 + ε)) := by ring_nf
    _ ≤ _ := h
    _ = _ := by ring

end SmallLossGraph

open SmallLossGraph in
theorem solution {d : ℕ} (T : ℕ) (A : FullInfoAlg d) (adv : Adversary d) (α : ℕ)
    (ε' δ' : ℝ) (hε' : 0 < ε') (hδ' : 0 < δ') :
    probEvent T A adv ε' α (fun s => (1 + ε') * Real.log (1 / δ') / ε' <
        ∑ t, runLoss adv s t (s t) - (1 + ε') * ∑ t, ∑ i, runW A adv ε' α s t i * runLoss adv s t i)
      ≤ δ' := by
  classical
  set wH : List (Fin d) → Fin d → ℝ := fun h =>
    sampling (adv.graph h) (A.dist (estHist A adv ε' α h)) (gamma ε' α) (gammaPrime ε' α) with hwH
  have hw0 : ∀ h i, 0 ≤ wH h i := fun h i =>
    sampling_nonneg _ _ (A.dist_nonneg _) _ _ _
  have hw1 : ∀ h, ∑ i, wH h i = 1 := fun h => sampling_sum _ _ (A.dist_sum _) _ _
  have hrunW : ∀ (s : Fin T → Fin d) t, runW A adv ε' α s t = wH ((List.ofFn s).take t) :=
    fun _ _ => rfl
  have hrunL : ∀ (s : Fin T → Fin d) t, runLoss adv s t = adv.loss ((List.ofFn s).take t) :=
    fun _ _ => rfl
  have hpp : ∀ s : Fin T → Fin d, pathProb A adv ε' α s = ∏ t : Fin T, wH ((List.ofFn s).take t) (s t) :=
    fun _ => rfl
  have hl0 : ∀ h i, 0 ≤ adv.loss h i := fun h i => (adv.loss_mem h i).1
  have hl1 : ∀ h i, adv.loss h i ≤ 1 := fun h i => (adv.loss_mem h i).2
  have hpp0 : ∀ s : Fin T → Fin d, 0 ≤ pathProb A adv ε' α s := fun s =>
    Finset.prod_nonneg fun _ _ => hw0 _ _
  have hsum1 : ∑ s : Fin T → Fin d, pathProb A adv ε' α s ≤ 1 := by
    simpa only [hpp] using pathSum_le_one wH hw0 (fun h => (hw1 h).le) T
  rcases le_or_gt 1 δ' with hδ1 | hδ1
  · calc _ ≤ ∑ s : Fin T → Fin d, pathProb A adv ε' α s :=
          Finset.sum_le_sum fun s _ => by split_ifs <;> simp [hpp0 s]
      _ ≤ 1 := hsum1
      _ ≤ δ' := hδ1
  set lam := Real.log (1 + ε') with hlam
  have hlam0 : 0 < lam := Real.log_pos (by linarith)
  have hlam1 : ε' ≤ lam * (1 + ε') := by
    have := Real.log_le_sub_one_of_pos (x := 1 / (1 + ε')) (by positivity)
    rw [one_div, Real.log_inv] at this
    have h2 : (1 + ε')⁻¹ - 1 = -ε' / (1 + ε') := by field_simp; ring
    rw [h2, neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)] at this
    linarith
  set mH : List (Fin d) → ℝ := fun h => ∑ j, wH h j * adv.loss h j with hmH
  have hm0 : ∀ h, 0 ≤ mH h := fun h => Finset.sum_nonneg fun j _ => mul_nonneg (hw0 _ _) (hl0 _ _)
  set G : List (Fin d) → Fin d → ℝ := fun h i =>
    wH h i * Real.exp (lam * adv.loss h i - ε' * mH h) with hG
  have hG0 : ∀ h i, 0 ≤ G h i := fun h i => mul_nonneg (hw0 _ _) (Real.exp_pos _).le
  have hG1 : ∀ h, ∑ i, G h i ≤ 1 := by
    intro h
    have e1 : ∑ i, G h i = Real.exp (-(ε' * mH h)) * ∑ i, wH h i * Real.exp (lam * adv.loss h i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hG, sub_eq_add_neg, Real.exp_add]
      ring
    have e2 : ∑ i, wH h i * Real.exp (lam * adv.loss h i) ≤ 1 + ε' * mH h := by
      calc _ ≤ ∑ i, wH h i * (1 + ε' * adv.loss h i) :=
            Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (exp_mul_le hε' (hl0 _ _) (hl1 _ _)) (hw0 _ _)
        _ = ∑ i, wH h i + ε' * mH h := by
            simp only [hmH, mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
        _ = _ := by rw [hw1]
    rw [e1]
    have e3 := Real.add_one_le_exp (ε' * mH h)
    calc _ ≤ Real.exp (-(ε' * mH h)) * Real.exp (ε' * mH h) :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have hmain := pathSum_le_one G hG0 hG1 T
  have hprod : ∀ s : Fin T → Fin d, ∏ t : Fin T, G ((List.ofFn s).take t) (s t)
      = pathProb A adv ε' α s * Real.exp (lam * ∑ t, runLoss adv s t (s t)
          - ε' * ∑ t, ∑ i, runW A adv ε' α s t i * runLoss adv s t i) := by
    intro s
    simp only [hG, Finset.prod_mul_distrib, ← Real.exp_sum, hpp, hrunW, hrunL, hmH,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
  unfold probEvent
  calc _ ≤ ∑ s : Fin T → Fin d, δ' * ∏ t : Fin T, G ((List.ofFn s).take t) (s t) := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [hprod]
        set X := ∑ t, runLoss adv s t (s t)
        set M := ∑ t, ∑ i, runW A adv ε' α s t i * runLoss adv s t i
        have hM : 0 ≤ M := Finset.sum_nonneg fun t _ => by rw [hrunW, hrunL]; exact hm0 _
        have hE : 0 ≤ δ' * (pathProb A adv ε' α s * Real.exp (lam * X - ε' * M)) :=
          mul_nonneg hδ'.le (mul_nonneg (hpp0 s) (Real.exp_pos _).le)
        split_ifs with hev
        · have hlog : 0 ≤ Real.log (1 / δ') := Real.log_nonneg (by rw [le_div_iff₀ hδ']; linarith)
          have hc : Real.log (1 / δ') ≤ lam * ((1 + ε') * Real.log (1 / δ') / ε') := by
            rw [mul_div_assoc', le_div_iff₀ hε']
            nlinarith
          have hZ : Real.log (1 / δ') ≤ lam * X - ε' * M := by
            have := mul_lt_mul_of_pos_left hev hlam0
            nlinarith
          have hexp : 1 / δ' ≤ Real.exp (lam * X - ε' * M) := by
            rw [← Real.exp_log (by positivity : (0:ℝ) < 1 / δ')]
            exact Real.exp_le_exp.2 hZ
          have : 1 ≤ δ' * Real.exp (lam * X - ε' * M) := by
            rw [div_le_iff₀ hδ'] at hexp; linarith
          nlinarith [hpp0 s]
        · exact hE
    _ = δ' * ∑ s : Fin T → Fin d, ∏ t : Fin T, G ((List.ofFn s).take t) (s t) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ δ' * 1 := mul_le_mul_of_nonneg_left hmain hδ'.le
    _ = δ' := mul_one _
