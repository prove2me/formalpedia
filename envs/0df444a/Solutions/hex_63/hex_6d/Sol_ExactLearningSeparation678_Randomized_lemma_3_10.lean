-- Prove2me | solution 1 for ExactLearningSeparation678.Randomized.lemma_3_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:01:58.454252+00:00
-- url     : https://prove2.me/submissions/df9fc238-aa1a-4424-93df-a66a049aa10d

import Definitions.hex_50.hex_ba.Def_ExactLearningSeparation678_Randomized_Experiments
import Theorems.hex_e0.hex_6c.Thm_ExactLearningSeparation678_Randomized_lemma_3_9
import Theorems.hex_ca.hex_6b.Thm_ExactLearningSeparation678_Randomized_fact_3_5

open Classical
set_option autoImplicit false

namespace ExactLearningSeparation678.Randomized.L310

open ExactLearningSeparation678.Randomized

/-- Simulation of the learner (sheets answered by zero) by an equality-query tree for slope `s`. -/
noncomputable def simTree (m : Size) (s : F m) (D : ℕ) :
    List (Domain m × Bool) → Learner m →
      QAlgorithms.DecisionTree (F m × Label m) Bool (LearningTranscript m D)
  | h, .leaf o => .leaf ((fun i => h[i.val]?), o)
  | h, .node (.inl (x, c, z)) next =>
      .node (c + x * s, z) (fun b => simTree m s D (h ++ [(.inl (x, c, z), b)]) (next b))
  | h, .node (.inr q) next => simTree m s D (h ++ [(.inr q, false)]) (next false)

noncomputable def fE (m : Size) (s : F m) (e : F m × Label m → Bool) : Domain m → Bool
  | .inl (x, c, z) => e (c + x * s, z)
  | .inr _ => false

theorem trace_sim (m : Size) (s : F m) (D : ℕ) (e : F m × Label m → Bool) (A : Learner m) :
    ∀ h : List (Domain m × Bool), (queryTrace (simTree m s D h A) e).2 =
      ((fun i => (h ++ (queryTrace A (fE m s e)).1)[i.val]?), (queryTrace A (fE m s e)).2) := by
  induction A with
  | leaf o => intro h; simp [simTree, queryTrace]
  | node q next ih =>
    intro h
    rcases q with ⟨x, c, z⟩ | q
    · simp only [simTree, queryTrace, fE]
      rw [ih (e (c + x * s, z))]
      simp [List.append_assoc]
    · simp only [simTree, queryTrace, fE]
      rw [ih false]
      simp [List.append_assoc]

theorem queries_sim (m : Size) (s : F m) (D : ℕ) (e : F m × Label m → Bool) (A : Learner m) :
    ∀ h : List (Domain m × Bool),
      (simTree m s D h A).queries e ≤ A.queries (fE m s e) := by
  induction A with
  | leaf o => intro h; simp [simTree, QAlgorithms.DecisionTree.queries]
  | node q next ih =>
    intro h
    rcases q with ⟨x, c, z⟩ | q
    · simp only [simTree, QAlgorithms.DecisionTree.queries, fE]
      have := ih (e (c + x * s, z)) (h ++ [(Sum.inl (x, c, z), e (c + x * s, z))])
      omega
    · simp only [simTree, QAlgorithms.DecisionTree.queries, fE]
      have := ih false (h ++ [(Sum.inr q, false)])
      omega

theorem makes_sim (m : Size) (s : F m) (D : ℕ) (A : Learner m) (hA : A.MakesAtMost D) :
    (simTree m s D [] A).MakesAtMost D :=
  fun e => (queries_sim m s D e A []).trans (hA _)

theorem oracleH1_eq (m : Size) (a : Coeff m) (s : F m) :
    oracleH1 m (a, s) = fE m s (equalityOracle (pTrunc m a)) := by
  funext q
  rcases q with ⟨x, c, z⟩ | q
  · simp only [oracleH1, fE, equalityOracle]
    exact decide_eq_decide.mpr eq_comm
  · rfl

theorem oracleH2_eq (m : Size) (s : F m) (g : F m → Label m) :
    oracleH2 m s g = fE m s (equalityOracle g) := by
  funext q
  rcases q with ⟨x, c, z⟩ | q
  · rfl
  · rfl

theorem record_sim (m : Size) (s : F m) (D : ℕ) (A : Learner m) (e : F m × Label m → Bool) :
    (record D (simTree m s D [] A) e).2 = record D A (fE m s e) := by
  simp only [record]
  rw [trace_sim]
  simp

/-! Generic finite-law lemmas. -/

lemma map_apply_real {α β : Type} [Fintype α] [Fintype β] (p : PMF α) (g : α → β) (y : β) :
    ((p.map g) y).toReal = ∑ x, if y = g x then (p x).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  congr 1; funext x; split_ifs <;> simp

lemma tv_map_le {α β : Type} [Fintype α] [Fintype β] (p q : PMF α) (g : α → β) :
    tv (p.map g) (q.map g) ≤ tv p q := by
  unfold tv PureDPQR.tvDist
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simp only [map_apply_real]
  calc ∑ y, |(∑ x, if y = g x then (p x).toReal else 0) -
          ∑ x, if y = g x then (q x).toReal else 0|
      ≤ ∑ y, ∑ x, if y = g x then |(p x).toReal - (q x).toReal| else 0 := by
        apply Finset.sum_le_sum; intro y _
        rw [← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        congr 1; funext x; split_ifs <;> simp
    _ = ∑ x, |(p x).toReal - (q x).toReal| := by
        rw [Finset.sum_comm]; congr 1; funext x; simp

lemma sum_toReal_eq_one {α : Type} [Fintype α] (p : PMF α) : ∑ x, (p x).toReal = 1 := by
  have h := PMF.tsum_coe p
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top p x), h]
  simp

lemma prob_le {α : Type} [Fintype α] (p q : PMF α) (E : α → Prop) :
    probability p E ≤ probability q E + tv p q := by
  unfold probability tv PureDPQR.tvDist
  have hp := sum_toReal_eq_one p
  have hq := sum_toReal_eq_one q
  have key : ∀ y, (if E y then (p y).toReal else 0) - (if E y then (q y).toReal else 0) ≤
      (|(p y).toReal - (q y).toReal| + ((p y).toReal - (q y).toReal)) / 2 := by
    intro y; split_ifs
    · have := le_abs_self ((p y).toReal - (q y).toReal); linarith
    · have := neg_abs_le ((p y).toReal - (q y).toReal); linarith
  have hs := Finset.sum_le_sum (fun y (_ : y ∈ Finset.univ) => key y)
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hp, hq] at hs
  linarith

lemma mix1_apply {A S Y : Type} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S] [Fintype Y]
    (f : A → S → Y) (s : S) (y : Y) :
    (((PMF.uniformOfFintype (A × S)).map (fun p => (p.2, f p.1 p.2))) (s, y)).toReal =
      (Fintype.card S : ℝ)⁻¹ * (((PMF.uniformOfFintype A).map (fun a => f a s)) y).toReal := by
  rw [map_apply_real, map_apply_real, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1; funext a
  simp only [Prod.mk.injEq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul]
  rw [Finset.sum_eq_single s]
  · by_cases hy : y = f a s
    · simp [hy, mul_comm]
    · simp [hy]
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma mix2_apply {B S Y : Type} [Fintype B] [Nonempty B] [Fintype S] [Nonempty S] [Fintype Y]
    (g : B → S → Y) (s : S) (y : Y) :
    (((PMF.uniformOfFintype (S × B)).map (fun p => (p.1, g p.2 p.1))) (s, y)).toReal =
      (Fintype.card S : ℝ)⁻¹ * (((PMF.uniformOfFintype B).map (fun b => g b s)) y).toReal := by
  rw [map_apply_real, map_apply_real, Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_eq_single s]
  · congr 1; funext b
    simp only [Prod.mk.injEq, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul, true_and]
    by_cases hy : y = g b s
    · simp [hy, mul_comm]
    · simp [hy]
  · intro b _ hb
    apply Finset.sum_eq_zero; intro c _; simp [Ne.symm hb]
  · simp

lemma tv_mix {A S B Y : Type} [Fintype A] [Nonempty A] [Fintype S] [Nonempty S] [Fintype B]
    [Nonempty B] [Fintype Y] (f : A → S → Y) (g : B → S → Y) (ε : ℝ)
    (h : ∀ s, tv ((PMF.uniformOfFintype A).map (fun a => f a s))
      ((PMF.uniformOfFintype B).map (fun b => g b s)) ≤ ε) :
    tv ((PMF.uniformOfFintype (A × S)).map (fun p => (p.2, f p.1 p.2)))
      ((PMF.uniformOfFintype (S × B)).map (fun p => (p.1, g p.2 p.1))) ≤ ε := by
  unfold tv PureDPQR.tvDist at *
  rw [Fintype.sum_prod_type]
  simp only [mix1_apply, mix2_apply]
  have hc : (0:ℝ) < (Fintype.card S : ℝ)⁻¹ := by
    have : (0:ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
    positivity
  calc (1/2 : ℝ) * ∑ s, ∑ y,
        |(Fintype.card S : ℝ)⁻¹ * (((PMF.uniformOfFintype A).map (fun a => f a s)) y).toReal -
          (Fintype.card S : ℝ)⁻¹ * (((PMF.uniformOfFintype B).map (fun b => g b s)) y).toReal|
      = ∑ s, (Fintype.card S : ℝ)⁻¹ * ((1/2 : ℝ) * ∑ y,
          |(((PMF.uniformOfFintype A).map (fun a => f a s)) y).toReal -
            (((PMF.uniformOfFintype B).map (fun b => g b s)) y).toReal|) := by
        rw [Finset.mul_sum]; congr 1; funext s
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; congr 1; funext y
        rw [← mul_sub, abs_mul, abs_of_pos hc]; ring
    _ ≤ ∑ s : S, (Fintype.card S : ℝ)⁻¹ * ε :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h s) hc.le)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

/-! Specific facts. -/

lemma card_label (m : Size) : (Fintype.card (Label m) : ℝ) = (t m : ℝ) ^ 2 := by
  have : Fintype.card (Label m) = (t m) ^ 2 := by
    simp only [Label, Fintype.card_fun, ZMod.card, Fintype.card_fin, t, ← pow_mul, mul_comm]
  rw [this]; push_cast; rfl

lemma kwise (m : Size) :
    KWiseUniform (t m) ((PMF.uniformOfFintype (Coeff m)).map (pTrunc m)) := by
  intro r hr ys hys
  rw [PMF.map_comp]
  exact fact_3_5 m r hr ys hys

theorem nu1_eq (m : Size) (s : F m) (D : ℕ) (A : Learner m) :
    (PMF.uniformOfFintype (Coeff m)).map (fun a => record D A (oracleH1 m (a, s))) =
      (equalityLaw D (simTree m s D [] A)
        ((PMF.uniformOfFintype (Coeff m)).map (pTrunc m))).map Prod.snd := by
  unfold equalityLaw
  rw [PMF.map_comp, PMF.map_comp]
  congr 1
  funext a
  simp only [Function.comp]
  rw [record_sim, oracleH1_eq]

theorem nu2_eq (m : Size) (s : F m) (D : ℕ) (A : Learner m) :
    (PMF.uniformOfFintype (F m → Label m)).map (fun g => record D A (oracleH2 m s g)) =
      (equalityLaw D (simTree m s D [] A)
        (PMF.uniformOfFintype (F m → Label m))).map Prod.snd := by
  unfold equalityLaw
  rw [PMF.map_comp]
  congr 1
  funext g
  simp only [Function.comp]
  rw [record_sim, oracleH2_eq]

end ExactLearningSeparation678.Randomized.L310

open ExactLearningSeparation678.Randomized ExactLearningSeparation678.Randomized.L310

theorem solution (m : Size) (D : ℕ) (A : Learner m) (hA : A.MakesAtMost D) :
    tv (lawH1 m D A) (lawH2 m D A) ≤ epsilon m D ∧
    probability (lawH1 m D A) (eventA m D) ≤
      probability (lawH2 m D A) (eventA m D) + epsilon m D := by
  have hε : ∀ s : F m,
      tv ((PMF.uniformOfFintype (Coeff m)).map (fun a => record D A (oracleH1 m (a, s))))
        ((PMF.uniformOfFintype (F m → Label m)).map (fun g => record D A (oracleH2 m s g))) ≤
        epsilon m D := by
    intro s
    rw [nu1_eq, nu2_eq]
    refine (tv_map_le _ _ _).trans ?_
    have ht1 : 1 ≤ t m := Nat.one_le_two_pow
    have := lemma_3_9 (X := F m) (Z := Label m) (O := LearningTranscript m D) (t m) D ht1
      ((PMF.uniformOfFintype (Coeff m)).map (pTrunc m)) (kwise m) (simTree m s D [] A)
      (makes_sim m s D A hA)
    rw [card_label] at this
    exact this
  have htv : tv (lawH1 m D A) (lawH2 m D A) ≤ epsilon m D :=
    tv_mix (fun a s => record D A (oracleH1 m (a, s))) (fun g s => record D A (oracleH2 m s g))
      _ hε
  exact ⟨htv, (prob_le _ _ _).trans (by linarith)⟩
