-- Prove2me | solution 1 for RankAssort.SimpleLearn.Supplement.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:17:22.340158+00:00
-- url     : https://prove2.me/submissions/05afd1c3-2df0-40ad-925a-a2406ab7af81

import Mathlib
import Definitions.hex_da.hex_16.Def_RankAssort_SimpleLearn_Model
import Definitions.hex_87.hex_d6.Def_RankAssort_SimpleLearn_Algorithm

open RankAssort
open RankAssort.SimpleLearn

open MeasureTheory ProbabilityTheory

/-- Theorem 2 (p. 19). Under OffAR with Independence (`p`, `f` and `k` pairwise independent
under `D`), every output `l` of the Greedy Algorithm for OffAR (Algorithm 1, every tie-breaking of
its arg max: at each 0-based rank `r` the product `l[r]` is unranked and has maximum marginal
benefit among the unranked products) satisfies `E[H(l)] ≥ (1 − 1/e) E[H(π∗)]` for every full
ranking `π∗`. -/
theorem solution {n : ℕ} {Θ : Type*} [MeasurableSpace Θ] (D : Measure Θ)
    [IsProbabilityMeasure D] (τ : Θ → CustomerType n) (hτ : TypeMeasurable τ)
    (hpf : IndepFun (fun θ => (τ θ).p) (fun θ => (τ θ).f) D)
    (hpk : IndepFun (fun θ => (τ θ).p) (fun θ => (τ θ).k) D)
    (hfk : IndepFun (fun θ => (τ θ).f) (fun θ => (τ θ).k) D)
    (l : List (Fin n)) (hl : l.Nodup) (hllen : l.length = n)
    (hgreedy : ∀ r < n, ∃ i, l[r]? = some i ∧ IsApproxBest D τ (l.take r) i 0)
    (piStar : List (Fin n)) (hs : piStar.Nodup) (hslen : piStar.length = n) :
    (1 - Real.exp (-1)) * expHook D τ piStar ≤ expHook D τ l := by
      classical
      have hseq : ∀ (m : ℕ) (g : Fin m → (Fin m → Bool) → ℝ),
          (∀ j c c', (∀ i < j, c i = c' i) → g j c = g j c') →
          ∑ c : Fin m → Bool, ∏ j, bern (g j c) (c j) = 1 := by
        intro m
        induction m with
        | zero => intro g _; simp
        | succ m ih =>
          intro g hg
          rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Bool)).sum_comp, Fintype.sum_prod_type]
          have h1 : ∀ (b : Bool) (c : Fin m → Bool),
              ∏ j, bern (g j ((Fin.consEquiv (fun _ : Fin (m+1) => Bool)) (b, c)))
                ((Fin.consEquiv (fun _ : Fin (m+1) => Bool)) (b, c) j) =
              bern (g 0 (fun _ => false)) b *
                ∏ j : Fin m, bern (g j.succ (Fin.cons b c : Fin (m+1) → Bool)) (c j) := by
            intro b c
            rw [Fin.prod_univ_succ]
            have e : g 0 ((Fin.consEquiv (fun _ : Fin (m+1) => Bool)) (b, c)) =
                g 0 (fun _ => false) := hg _ _ _ (fun i hi => absurd hi (Fin.not_lt_zero i))
            rw [e]
            rfl
          simp only [h1, ← Finset.mul_sum]
          have h2 : ∀ b : Bool, ∑ c : Fin m → Bool,
              ∏ j : Fin m, bern (g j.succ (Fin.cons b c : Fin (m+1) → Bool)) (c j) = 1 := by
            intro b
            refine ih (fun j c => g j.succ (Fin.cons b c : Fin (m+1) → Bool)) ?_
            intro j c c' h
            refine hg _ _ _ ?_
            intro i
            refine Fin.cases ?_ (fun i' => ?_) i
            · intro _; simp
            · intro hi; simpa using h i' (Fin.succ_lt_succ_iff.1 hi)
          simp only [h2]
          simp [bern]
      let Q : (Fin n → ℝ) → List (Fin n) → ℝ := fun p l => (l.map (fun i => 1 - p i)).prod
      have hhook : ∀ (θ : CustomerType n) (l : List (Fin n)),
          hookProb θ l = 1 - Q θ.p (l.take θ.k) := by
        intro θ l
        have htake : l.take θ.k = List.ofFn (windowGet θ l) := by
          apply List.ext_getElem
          · rw [List.length_take, List.length_ofFn]; rfl
          · intro i h1 h2
            simp [windowGet]
        have htot := hseq (window θ l)
          (fun j c => θ.p (windowGet θ l j) + θ.f (windowGet θ l j) (clickedBefore θ l c j)) (by
            intro j c c' h
            have : clickedBefore θ l c j = clickedBefore θ l c' j := by
              unfold clickedBefore
              congr 1
              apply Finset.filter_congr
              intro x _
              constructor
              · rintro ⟨a, b⟩; exact ⟨a, by rw [← h x a]; exact b⟩
              · rintro ⟨a, b⟩; exact ⟨a, by rw [h x a]; exact b⟩
            simp only [this])
        have hfilt : Finset.univ.filter (fun c : Fin (window θ l) → Bool => ¬ ∃ j, c j = true)
            = {fun _ => false} := by
          ext c; simp [funext_iff]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun c : Fin (window θ l) → Bool => ∃ j, c j = true)] at htot
        rw [hfilt, Finset.sum_singleton] at htot
        have hcb : ∀ j, clickedBefore θ l (fun _ => false) j = ∅ := by
          intro j; simp [clickedBefore]
        have hQ : Q θ.p (l.take θ.k) = ∏ j, (1 - θ.p (windowGet θ l j)) := by
          simp only [Q, htake, List.map_ofFn, List.prod_ofFn, Function.comp]
        simp only [hcb, θ.f_empty, add_zero] at htot
        rw [hQ]
        unfold hookProb clickWeight
        have e : ∏ j, bern (θ.p (windowGet θ l j)) false = ∏ j, (1 - θ.p (windowGet θ l j)) := by
          simp [bern]
        rw [e] at htot
        linarith
      have hq : ∀ θ i, 0 ≤ 1 - (τ θ).p i ∧ 1 - (τ θ).p i ≤ 1 := fun θ i =>
        ⟨by linarith [(τ θ).p_le_one i], by linarith [(τ θ).p_nonneg i]⟩
      have hQ01 : ∀ θ (l : List (Fin n)), 0 ≤ Q (τ θ).p l ∧ Q (τ θ).p l ≤ 1 := by
        intro θ l
        induction l with
        | nil => simp [Q]
        | cons a l ih =>
          have e : Q (τ θ).p (a :: l) = (1 - (τ θ).p a) * Q (τ θ).p l := by simp [Q]
          rw [e]
          exact ⟨mul_nonneg (hq θ a).1 ih.1, mul_le_one₀ (hq θ a).2 ih.1 ih.2⟩
      have hQm : ∀ l : List (Fin n), Measurable (fun p : Fin n → ℝ => Q p l) := by
        intro l
        induction l with
        | nil => simp [Q]
        | cons a l ih =>
          have e : (fun p : Fin n → ℝ => Q p (a :: l)) = fun p => (1 - p a) * Q p l := by
            funext p; simp [Q]
          rw [e]
          exact ((measurable_pi_apply a).const_sub 1).mul ih
      have hpm : Measurable (fun θ => (τ θ).p) := measurable_pi_iff.2 hτ.1
      have hint : ∀ g : Θ → ℝ, Measurable g → (∀ θ, 0 ≤ g θ ∧ g θ ≤ 1) → Integrable g D := by
        intro g hg h
        refine Integrable.mono' (integrable_const (1:ℝ)) hg.aestronglyMeasurable
          (ae_of_all _ (fun θ => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (h θ).1]
        exact (h θ).2
      let F : List (Fin n) → ℝ := fun l => ∫ θ, (1 - Q (τ θ).p l) ∂D
      let w : ℕ → ℝ := fun m => ∫ θ, (if (τ θ).k = m then (1:ℝ) else 0) ∂D
      have hQmθ : ∀ l, Measurable (fun θ => Q (τ θ).p l) := fun l => (hQm l).comp hpm
      have hFi : ∀ l, Integrable (fun θ => 1 - Q (τ θ).p l) D := fun l =>
        hint _ ((hQmθ l).const_sub 1) (fun θ => ⟨by linarith [(hQ01 θ l).2], by linarith [(hQ01 θ l).1]⟩)
      have hQi : ∀ l, Integrable (fun θ => Q (τ θ).p l) D := fun l => hint _ (hQmθ l) (fun θ => hQ01 θ l)
      have hw0 : ∀ m, 0 ≤ w m := fun m => integral_nonneg (fun θ => by
        dsimp only; split_ifs <;> norm_num)
      have hkm : ∀ m, Measurable (fun k : ℕ => if k = m then (1:ℝ) else 0) := fun m =>
        measurable_from_nat
      have hE : ∀ l, expHook D τ l = ∑ m ∈ Finset.range (n+1), w m * F (l.take m) := by
        intro l
        have h1 : ∀ m, w m * F (l.take m) =
            ∫ θ, (1 - Q (τ θ).p (l.take m)) * (if (τ θ).k = m then (1:ℝ) else 0) ∂D := by
          intro m
          have hi : IndepFun (fun θ => 1 - Q (τ θ).p (l.take m))
              (fun θ => if (τ θ).k = m then (1:ℝ) else 0) D :=
            hpk.comp ((hQm (l.take m)).const_sub 1) (hkm m)
          have := hi.integral_fun_mul_eq_mul_integral
            ((hQmθ (l.take m)).const_sub 1).aestronglyMeasurable
            ((hkm m).comp hτ.2.2).aestronglyMeasurable
          rw [this, mul_comm]
        simp only [h1]
        rw [← integral_finsetSum]
        · unfold expHook
          congr 1
          funext θ
          rw [hhook]
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq, if_pos]
          exact Finset.mem_range.2 (Nat.lt_succ_of_le (τ θ).k_le)
        · intro m _
          refine hint _ (((hQmθ (l.take m)).const_sub 1).mul ((hkm m).comp hτ.2.2)) (fun θ => ?_)
          have := hQ01 θ (l.take m)
          split_ifs
          · constructor <;> linarith
          · constructor <;> simp
      -- gain of appending
      have hmarg : ∀ (σ : List (Fin n)) (j : Fin n), margBenefit D τ σ j =
          (∑ m ∈ Finset.range (n+1), if σ.length < m then w m else 0) * (F (σ ++ [j]) - F σ) := by
        intro σ j
        unfold margBenefit
        rw [hE, hE, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun m _ => ?_)
        by_cases h : σ.length < m
        · rw [if_pos h, List.take_of_length_le (by simp; omega), List.take_of_length_le (by omega)]
          ring
        · rw [if_neg h, List.take_append_of_le_length (by omega)]
          ring
      have hF1 : ∀ σ j, F (σ ++ [j]) - F σ = ∫ θ, Q (τ θ).p σ * (τ θ).p j ∂D := by
        intro σ j
        simp only [F]
        rw [← integral_sub (hFi _) (hFi _)]
        congr 1
        funext θ
        simp [Q]
        ring
      -- submodularity
      have hsub : ∀ (σ O : List (Fin n)), σ.Nodup → O.Nodup →
          F O - F σ ≤ ∑ j ∈ O.toFinset \ σ.toFinset, (F (σ ++ [j]) - F σ) := by
        intro σ O hσ hO
        simp only [hF1]
        have hii : ∀ j, Integrable (fun θ => Q (τ θ).p σ * (τ θ).p j) D := by
          intro j
          refine hint _ ((hQmθ σ).mul (hτ.1 j)) (fun θ => ?_)
          exact ⟨mul_nonneg (hQ01 θ σ).1 ((τ θ).p_nonneg j),
            mul_le_one₀ (hQ01 θ σ).2 ((τ θ).p_nonneg j) ((τ θ).p_le_one j)⟩
        rw [← integral_finsetSum _ (fun j _ => hii j)]
        simp only [F]
        rw [← integral_sub (hFi _) (hFi _)]
        refine integral_mono ((hFi _).sub (hFi _)) (integrable_finsetSum _ (fun j _ => hii j)) ?_
        intro θ
        dsimp only
        rw [← Finset.mul_sum]
        have eσ : Q (τ θ).p σ = ∏ i ∈ σ.toFinset, (1 - (τ θ).p i) := by
          simp only [Q]; rw [List.prod_toFinset _ hσ]
        have eO : Q (τ θ).p O = ∏ i ∈ O.toFinset, (1 - (τ θ).p i) := by
          simp only [Q]; rw [List.prod_toFinset _ hO]
        have hb : ∀ S : Finset (Fin n), 1 - ∑ i ∈ S, (τ θ).p i ≤ ∏ i ∈ S, (1 - (τ θ).p i) ∧
            0 ≤ ∏ i ∈ S, (1 - (τ θ).p i) ∧ ∏ i ∈ S, (1 - (τ θ).p i) ≤ 1 := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha]
            have h1 := (τ θ).p_nonneg a
            have h2 := (τ θ).p_le_one a
            obtain ⟨h3, h4, h5⟩ := ih
            refine ⟨?_, mul_nonneg (by linarith) h4, mul_le_one₀ (by linarith) h4 h5⟩
            nlinarith
        have hsplitO : ∏ i ∈ O.toFinset, (1 - (τ θ).p i) =
            (∏ i ∈ O.toFinset \ σ.toFinset, (1 - (τ θ).p i)) *
              ∏ i ∈ O.toFinset ∩ σ.toFinset, (1 - (τ θ).p i) := by
          rw [mul_comm]; exact (Finset.prod_inter_mul_prod_sdiff _ _ _).symm
        have hcap : ∏ i ∈ σ.toFinset, (1 - (τ θ).p i) ≤
            ∏ i ∈ O.toFinset ∩ σ.toFinset, (1 - (τ θ).p i) := by
          rw [← Finset.prod_inter_mul_prod_sdiff σ.toFinset O.toFinset, Finset.inter_comm]
          exact mul_le_of_le_one_right (hb _).2.1 (hb _).2.2
        have h1 := hb (O.toFinset \ σ.toFinset)
        have h2 := hb σ.toFinset
        have h3 := mul_le_mul_of_nonneg_left hcap h1.2.1
        have h4 := mul_le_mul_of_nonneg_left h1.1 h2.2.1
        rw [eσ, eO, hsplitO]
        nlinarith
      have hFnil : F [] = 0 := by simp [F, Q]
      have hFmono : ∀ σ j, 0 ≤ F (σ ++ [j]) - F σ := by
        intro σ j
        rw [hF1]
        exact integral_nonneg (fun θ => mul_nonneg (hQ01 θ σ).1 ((τ θ).p_nonneg j))
      have hF0 : ∀ l, 0 ≤ F l := fun l => integral_nonneg (fun θ => by
        have := (hQ01 θ l).2
        simp only [Pi.zero_apply]; linarith)
      -- greedy step
      have hstep : ∀ m ≤ n, 0 < w m → ∀ r < m,
          F (piStar.take m) - F (l.take r) ≤ m * (F (l.take (r+1)) - F (l.take r)) := by
        intro m hm hwm r hr
        obtain ⟨i, hi, hbest⟩ := hgreedy r (by omega)
        have hlen : (l.take r).length = r := by simp; omega
        have htk : l.take (r+1) = l.take r ++ [i] := by
          rw [List.take_add_one, hi]; rfl
        rw [htk]
        set σ := l.take r with hσ
        have hpos : 0 < ∑ m ∈ Finset.range (n+1), if σ.length < m then w m else 0 := by
          refine lt_of_lt_of_le hwm ?_
          have := Finset.single_le_sum (f := fun m => if σ.length < m then w m else 0)
            (s := Finset.range (n+1)) (fun m _ => by split_ifs; exacts [hw0 m, le_rfl])
            (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
          rw [if_pos (by omega)] at this
          exact this
        have hmax : ∀ j, j ∉ σ → F (σ ++ [j]) - F σ ≤ F (σ ++ [i]) - F σ := by
          intro j hj
          have := hbest.2 j hj
          rw [hmarg, hmarg, sub_zero] at this
          exact le_of_mul_le_mul_left this hpos
        refine le_trans (hsub σ (piStar.take m) (hl.sublist (List.take_sublist _ _))
          (hs.sublist (List.take_sublist _ _))) ?_
        refine le_trans (Finset.sum_le_card_nsmul _ _ (F (σ ++ [i]) - F σ) ?_) ?_
        · intro j hj
          apply hmax
          simp only [Finset.mem_sdiff, List.mem_toFinset] at hj
          exact hj.2
        · rw [nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (hFmono σ i)
          have : (((piStar.take m).toFinset \ σ.toFinset).card) ≤ m := by
            refine le_trans (Finset.card_le_card Finset.sdiff_subset) ?_
            refine le_trans (List.toFinset_card_le _) ?_
            simp
          exact_mod_cast this
      have hfin : ∀ m ≤ n, 0 < w m →
          (1 - Real.exp (-1)) * F (piStar.take m) ≤ F (l.take m) := by
        intro m hm hwm
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · subst h0; simp [hFnil]
        have hm0 : (0:ℝ) < m := by exact_mod_cast h0
        have hm1 : (1:ℝ) ≤ m := by exact_mod_cast h0
        have hc0 : (0:ℝ) ≤ 1 - 1 / m := by
          rw [sub_nonneg, div_le_one hm0]; exact hm1
        have hind : ∀ r ≤ m, F (piStar.take m) - F (l.take r) ≤
            (1 - 1 / (m:ℝ)) ^ r * F (piStar.take m) := by
          intro r
          induction r with
          | zero => intro _; simp [hFnil]
          | succ r ih =>
            intro hr
            have h1 := ih (by omega)
            have h2 := hstep m hm hwm r (by omega)
            have h3 : (F (piStar.take m) - F (l.take r)) / m ≤ F (l.take (r+1)) - F (l.take r) := by
              rw [div_le_iff₀ hm0]; linarith
            have h4 := mul_le_mul_of_nonneg_left h1 hc0
            have h5 : F (piStar.take m) - F (l.take (r+1)) ≤
                (1 - 1 / (m:ℝ)) * (F (piStar.take m) - F (l.take r)) := by
              have : (1 - 1 / (m:ℝ)) * (F (piStar.take m) - F (l.take r)) =
                (F (piStar.take m) - F (l.take r)) - (F (piStar.take m) - F (l.take r)) / m := by ring
              rw [this]; linarith
            refine le_trans h5 (le_trans h4 (le_of_eq ?_))
            ring
        have h1 := hind m le_rfl
        have h2 : (1 - 1 / (m:ℝ)) ^ m ≤ Real.exp (-1) := by
          have h3 : 1 - 1 / (m:ℝ) ≤ Real.exp (-(1 / (m:ℝ))) := by
            have := Real.add_one_le_exp (-(1 / (m:ℝ))); linarith
          refine le_trans (pow_le_pow_left₀ hc0 h3 m) (le_of_eq ?_)
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
        have h3 := mul_le_mul_of_nonneg_right h2 (hF0 (piStar.take m))
        linarith
      rw [hE, hE, Finset.mul_sum]
      refine Finset.sum_le_sum (fun m hm => ?_)
      have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
      rcases (hw0 m).eq_or_lt with h | h
      · rw [← h]; simp
      · have := mul_le_mul_of_nonneg_left (hfin m hmn h) (hw0 m)
        linarith
