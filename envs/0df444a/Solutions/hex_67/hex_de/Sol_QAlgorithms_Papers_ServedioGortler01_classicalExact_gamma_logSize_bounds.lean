-- Prove2me | solution 1 for QAlgorithms.Papers.ServedioGortler01.classicalExact_gamma_logSize_bounds
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:30:43.712666+00:00
-- url     : https://prove2.me/submissions/56e5314a-1efd-4b1e-b159-a3d21d91cb4a

import Definitions.hex_76.hex_90.Def_QAlgorithms_Defs_LearningSeparation
set_option autoImplicit false
set_option linter.all false

open QAlgorithms.Learning QAlgorithms

namespace SGAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem leaf_card (a : ι → Bool) (P : (ι → Bool) → Prop) [DecidablePred P] (S : Finset (ι → Bool)) :
    (S.filter fun c => P c ∧ (DecisionTree.leaf a : DecisionTree ι Bool (ι → Bool)).eval c = c).card ≤ 1 := by
  calc _ ≤ ({a} : Finset (ι → Bool)).card := by
        apply Finset.card_le_card
        intro c hc
        rw [Finset.mem_filter] at hc
        have := hc.2.2
        simp only [DecisionTree.eval] at this
        simpa using this.symm
    _ = 1 := by simp

theorem cnt_pow : ∀ (t : DecisionTree ι Bool (ι → Bool)) (T : ℕ) (S : Finset (ι → Bool)),
    (S.filter fun c => t.queries c ≤ T ∧ t.eval c = c).card ≤ 2 ^ T := by
  intro t
  induction t with
  | leaf a =>
    intro T S
    exact (leaf_card a _ S).trans Nat.one_le_two_pow
  | node i next ih =>
    intro T S
    cases T with
    | zero =>
      have : (S.filter fun c => (DecisionTree.node i next).queries c ≤ 0 ∧
          (DecisionTree.node i next).eval c = c) = ∅ := by
        apply Finset.filter_false_of_mem
        intro c _ h
        have := h.1
        simp [DecisionTree.queries] at this
      rw [this]; simp
    | succ T =>
      have hsub : (S.filter fun c => (DecisionTree.node i next).queries c ≤ T + 1 ∧
          (DecisionTree.node i next).eval c = c) ⊆
          ((S.filter fun c => c i = false).filter fun c =>
              (next false).queries c ≤ T ∧ (next false).eval c = c) ∪
          ((S.filter fun c => c i = true).filter fun c =>
              (next true).queries c ≤ T ∧ (next true).eval c = c) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        obtain ⟨hcS, hq, he⟩ := hc
        simp only [DecisionTree.queries, DecisionTree.eval] at hq he
        rw [Finset.mem_union]
        cases h : c i
        · left; rw [h] at hq he
          simp only [Finset.mem_filter]; exact ⟨⟨hcS, h⟩, by omega, he⟩
        · right; rw [h] at hq he
          simp only [Finset.mem_filter]; exact ⟨⟨hcS, h⟩, by omega, he⟩
      calc _ ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ 2 ^ T + 2 ^ T := Nat.add_le_add (ih false T _) (ih true T _)
        _ = 2 ^ (T + 1) := by ring

theorem cnt_gamma (S0 : Finset (ι → Bool)) (m : ℝ) (hm : 0 ≤ m) (b : ι → Bool)
    (hb : ∀ i, ((S0.filter fun c => c i = b i).card : ℝ) ≤ m) :
    ∀ (t : DecisionTree ι Bool (ι → Bool)) (T : ℕ) (S : Finset (ι → Bool)), S ⊆ S0 →
    ((S.filter fun c => t.queries c ≤ T ∧ t.eval c = c).card : ℝ) ≤ T * m + 1 := by
  intro t
  induction t with
  | leaf a =>
    intro T S _
    have h2 := leaf_card a (fun c => (DecisionTree.leaf a : DecisionTree ι Bool (ι → Bool)).queries c ≤ T) S
    have h3 : (((S.filter fun c => (DecisionTree.leaf a : DecisionTree ι Bool (ι → Bool)).queries c ≤ T ∧
        (DecisionTree.leaf a).eval c = c).card : ℕ) : ℝ) ≤ 1 := by exact_mod_cast h2
    have : (0:ℝ) ≤ T * m := by positivity
    linarith
  | node i next ih =>
    intro T S hS
    cases T with
    | zero =>
      have : (S.filter fun c => (DecisionTree.node i next).queries c ≤ 0 ∧
          (DecisionTree.node i next).eval c = c) = ∅ := by
        apply Finset.filter_false_of_mem
        intro c _ h
        have := h.1
        simp [DecisionTree.queries] at this
      rw [this]; simp
    | succ T =>
      have hsub : (S.filter fun c => (DecisionTree.node i next).queries c ≤ T + 1 ∧
          (DecisionTree.node i next).eval c = c) ⊆
          (S0.filter fun c => c i = b i) ∪
          (S.filter fun c => (next (!b i)).queries c ≤ T ∧ (next (!b i)).eval c = c) := by
        intro c hc
        rw [Finset.mem_filter] at hc
        obtain ⟨hcS, hq, he⟩ := hc
        simp only [DecisionTree.queries, DecisionTree.eval] at hq he
        rw [Finset.mem_union]
        by_cases h : c i = b i
        · left; exact Finset.mem_filter.2 ⟨hS hcS, h⟩
        · right
          have h' : c i = !b i := by cases hc : c i <;> cases hb' : b i <;> simp_all
          rw [h'] at hq he
          exact Finset.mem_filter.2 ⟨hcS, by omega, he⟩
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (S0.filter fun c => c i = b i)
        (S.filter fun c => (next (!b i)).queries c ≤ T ∧ (next (!b i)).eval c = c)
      have h3 := ih (!b i) T S hS
      have h4 := hb i
      have h5 : (((S.filter fun c => (DecisionTree.node i next).queries c ≤ T + 1 ∧
          (DecisionTree.node i next).eval c = c).card : ℕ) : ℝ) ≤
          ((S0.filter fun c => c i = b i).card : ℝ) +
          ((S.filter fun c => (next (!b i)).queries c ≤ T ∧ (next (!b i)).eval c = c).card : ℝ) := by
        exact_mod_cast h1.trans h2
      push_cast
      nlinarith

theorem sum_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : RandDecisionTree ι Bool (ι → Bool)) (S : Finset (ι → Bool)) (B : ℝ)
    (h : ∀ t ∈ R.support, ((S.filter fun c => t.eval c = c).card : ℝ) ≤ B) :
    ∑ c ∈ S, successProb R c c ≤ B := by
  have hB : 0 ≤ B := by
    by_contra hneg
    push_neg at hneg
    obtain ⟨t, ht⟩ := R.support_nonempty
    have := h t ht
    have : (0:ℝ) ≤ ((S.filter fun c => t.eval c = c).card : ℝ) := by positivity
    linarith
  unfold successProb
  have hne : ∀ c ∈ S, ((R.map fun t => t.eval c) c) ≠ ⊤ := fun c _ => PMF.apply_ne_top _ _
  rw [← ENNReal.toReal_sum hne]
  have key : ∑ c ∈ S, ((R.map fun t => t.eval c) c) ≤ ENNReal.ofReal B := by
    simp only [PMF.map_apply]
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    have step : ∀ (t : DecisionTree ι Bool (ι → Bool)) (inst : DecidablePred fun c => c = t.eval c),
        (∑ c ∈ S, @ite _ (c = t.eval c) (inst c) (R t) 0) ≤ ENNReal.ofReal B * R t := by
      intro t inst
      by_cases ht : t ∈ R.support
      · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have e : (S.filter fun c => c = t.eval c) = S.filter fun c => t.eval c = c := by
          ext c; simp [eq_comm]
        rw [e]
        have := h t ht
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal this
      · rw [PMF.mem_support_iff, not_not] at ht
        simp [ht]
    calc _ ≤ ∑' t, ENNReal.ofReal B * R t := ENNReal.tsum_le_tsum (fun t => step t _)
      _ = ENNReal.ofReal B := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
  rw [ENNReal.toReal_ofReal hB] at this
  exact this

/-! gamma facts -/

theorem exists_split (S : Finset (ι → Bool)) (h : 2 ≤ S.card) :
    ∃ i, 0 < gammaFrac S i false ∧ 0 < gammaFrac S i true := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hab
  have hpos : (0:ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  refine ⟨i, ?_, ?_⟩ <;> unfold gammaFrac <;> apply div_pos _ hpos <;>
    norm_cast <;> apply Finset.card_pos.2
  · cases ha' : a i
    · exact ⟨a, Finset.mem_filter.2 ⟨ha, ha'⟩⟩
    · refine ⟨b, Finset.mem_filter.2 ⟨hb, ?_⟩⟩
      rw [ha'] at hi; simpa using hi.symm
  · cases ha' : a i
    · refine ⟨b, Finset.mem_filter.2 ⟨hb, ?_⟩⟩
      rw [ha'] at hi; simpa using hi.symm
    · exact ⟨a, Finset.mem_filter.2 ⟨ha, ha'⟩⟩

theorem gammaPrime_pos (S : Finset (ι → Bool)) (h : 2 ≤ S.card) : 0 < gammaPrime S := by
  obtain ⟨i, h1, h2⟩ := exists_split S h
  unfold gammaPrime
  exact lt_of_lt_of_le (lt_min h1 h2) (le_ciSup (f := fun i => min (gammaFrac S i false) (gammaFrac S i true)) (Set.finite_range _).bddAbove i)

theorem gammaFrac_le_one (S : Finset (ι → Bool)) (i : ι) (b : Bool) : gammaFrac S i b ≤ 1 := by
  unfold gammaFrac
  apply div_le_one_of_le₀
  · exact_mod_cast Finset.card_filter_le _ _
  · positivity

theorem gammaPrime_le_one (S : Finset (ι → Bool)) : gammaPrime S ≤ 1 := by
  unfold gammaPrime
  exact Real.iSup_le (fun i => (min_le_left _ _).trans (gammaFrac_le_one S i false)) zero_le_one

theorem gammaPrime_attained (S : Finset (ι → Bool)) (h : 2 ≤ S.card) :
    ∃ i, gammaPrime S = min (gammaFrac S i false) (gammaFrac S i true) := by
  obtain ⟨i, _, _⟩ := exists_split S h
  haveI : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun i => min (gammaFrac S i false) (gammaFrac S i true))
  exact ⟨j, by unfold gammaPrime; exact hj.symm⟩

theorem gammaParam_attained (C : Finset (ι → Bool)) (h : 2 ≤ C.card) :
    ∃ C0 : Finset (ι → Bool), C0 ⊆ C ∧ 2 ≤ C0.card ∧ gammaPrime C0 = gammaParam C := by
  haveI : Nonempty {C' : Finset (ι → Bool) // C' ⊆ C ∧ 2 ≤ C'.card} := ⟨⟨C, subset_rfl, h⟩⟩
  obtain ⟨⟨C0, h1, h2⟩, h3⟩ := exists_eq_ciInf_of_finite
    (f := fun C' : {C' : Finset (ι → Bool) // C' ⊆ C ∧ 2 ≤ C'.card} => gammaPrime C'.1)
  exact ⟨C0, h1, h2, h3⟩

theorem gammaParam_le (C S : Finset (ι → Bool)) (hS : S ⊆ C) (h : 2 ≤ S.card) :
    gammaParam C ≤ gammaPrime S := by
  unfold gammaParam
  exact ciInf_le (f := fun C' : {C' : Finset (ι → Bool) // C' ⊆ C ∧ 2 ≤ C'.card} => gammaPrime C'.1)
    (Set.finite_range _).bddBelow ⟨S, hS, h⟩

theorem gammaParam_pos (C : Finset (ι → Bool)) (h : 2 ≤ C.card) : 0 < gammaParam C := by
  obtain ⟨C0, _, h2, h3⟩ := gammaParam_attained C h
  rw [← h3]; exact gammaPrime_pos C0 h2

theorem gammaParam_le_one (C : Finset (ι → Bool)) (h : 2 ≤ C.card) : gammaParam C ≤ 1 :=
  (gammaParam_le C C subset_rfl h).trans (gammaPrime_le_one C)

theorem filter_card_split (S : Finset (ι → Bool)) (i : ι) (b : Bool) :
    (S.filter fun c => c i = b).card + (S.filter fun c => c i = !b).card = S.card := by
  have := Finset.card_filter_add_card_filter_not (s := S) (fun c => c i = b)
  rw [← this]
  congr 2
  apply Finset.filter_congr
  intro c _
  cases hc : c i <;> cases b <;> simp


open Classical in
noncomputable def leafOf (S : Finset (ι → Bool)) : ι → Bool :=
  if h : S.Nonempty then h.choose else fun _ => false

open Classical in
noncomputable def build : ℕ → Finset (ι → Bool) → DecisionTree ι Bool (ι → Bool)
  | 0, S => .leaf (leafOf S)
  | k + 1, S =>
    if h : ∃ i, 2 ≤ S.card ∧ gammaPrime S = min (gammaFrac S i false) (gammaFrac S i true) then
      .node h.choose (fun b => build k (S.filter fun c => c h.choose = b))
    else .leaf (leafOf S)

theorem build_queries : ∀ (k : ℕ) (S : Finset (ι → Bool)) (x : ι → Bool),
    (build k S).queries x ≤ k := by
  intro k
  induction k with
  | zero => intro S x; simp [build, DecisionTree.queries]
  | succ k ih =>
    intro S x
    unfold build
    split_ifs with h
    · simp only [DecisionTree.queries]
      have := ih (S.filter fun c => c h.choose = x h.choose) x
      omega
    · simp [DecisionTree.queries]

theorem leafOf_eq (S : Finset (ι → Bool)) (hS : S.card ≤ 1) (c : ι → Bool) (hc : c ∈ S) :
    leafOf S = c := by
  have hne : S.Nonempty := ⟨c, hc⟩
  unfold leafOf
  rw [dif_pos hne]
  exact Finset.card_le_one.1 hS _ hne.choose_spec _ hc

theorem build_correct (C : Finset (ι → Bool)) (γ : ℝ) (hγ1 : γ ≤ 1)
    (hγ : ∀ S ⊆ C, 2 ≤ S.card → γ ≤ gammaPrime S) :
    ∀ (k : ℕ) (S : Finset (ι → Bool)), S ⊆ C → (S.card : ℝ) * (1 - γ) ^ k < 2 →
      ∀ c ∈ S, (build k S).eval c = c := by
  intro k
  induction k with
  | zero =>
    intro S _ hlt c hc
    have : S.card ≤ 1 := by
      have h1 : (S.card : ℝ) < 2 := by simpa using hlt
      have h2 : S.card < 2 := by exact_mod_cast h1
      omega
    simp [build, DecisionTree.eval, leafOf_eq S this c hc]
  | succ k ih =>
    intro S hSC hlt c hc
    by_cases hcard : S.card ≤ 1
    · have : ¬ ∃ i, 2 ≤ S.card ∧ gammaPrime S = min (gammaFrac S i false) (gammaFrac S i true) := by
        rintro ⟨i, h, _⟩; omega
      unfold build
      rw [dif_neg this]
      simp [DecisionTree.eval, leafOf_eq S hcard c hc]
    · have h2 : 2 ≤ S.card := by omega
      obtain ⟨i, hi⟩ := gammaPrime_attained S h2
      have hex : ∃ i, 2 ≤ S.card ∧ gammaPrime S = min (gammaFrac S i false) (gammaFrac S i true) :=
        ⟨i, h2, hi⟩
      unfold build
      rw [dif_pos hex]
      simp only [DecisionTree.eval]
      set j := hex.choose with hj
      have hjs : gammaPrime S = min (gammaFrac S j false) (gammaFrac S j true) := hex.choose_spec.2
      have hg := hγ S hSC h2
      have hpos : (0:ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
      have hsplit := filter_card_split S j (c j)
      have hsplit' : ((S.filter fun c' => c' j = c j).card : ℝ) +
          ((S.filter fun c' => c' j = !c j).card : ℝ) = S.card := by exact_mod_cast hsplit
      -- fraction of the other side is ≥ γ
      have hother : γ ≤ gammaFrac S j (!c j) := by
        rw [hjs] at hg
        refine hg.trans ?_
        cases hb : c j
        · simpa using min_le_right (gammaFrac S j false) (gammaFrac S j true)
        · simpa using min_le_left (gammaFrac S j false) (gammaFrac S j true)
      have hother' : γ * S.card ≤ ((S.filter fun c' => c' j = !c j).card : ℝ) := by
        unfold gammaFrac at hother
        rw [le_div_iff₀ hpos] at hother; exact hother
      have hsmall : ((S.filter fun c' => c' j = c j).card : ℝ) ≤ (1 - γ) * S.card := by
        linarith
      have hsubC : (S.filter fun c' => c' j = c j) ⊆ C := (Finset.filter_subset _ _).trans hSC
      have hpow : (0:ℝ) ≤ (1 - γ) ^ k := pow_nonneg (by linarith) _
      apply ih _ hsubC _ c (Finset.mem_filter.2 ⟨hc, rfl⟩)
      calc _ ≤ (1 - γ) * S.card * (1 - γ) ^ k := by gcongr
        _ = S.card * (1 - γ) ^ (k + 1) := by ring
        _ < 2 := hlt

theorem mem_build (C : Finset (ι → Bool)) (k : ℕ)
    (hk : ∀ c ∈ C, (build k C).eval c = c) :
    k ∈ {T : ℕ | ∃ R : RandDecisionTree ι Bool (ι → Bool), RandMakesAtMost R T ∧
      ∀ c ∈ C, successProb R c c ≥ 2 / 3} := by
  refine ⟨PMF.pure (build k C), ?_, ?_⟩
  · intro t ht
    rw [PMF.support_pure, Set.mem_singleton_iff] at ht
    subst ht
    exact fun x => build_queries k C x
  · intro c hc
    simp [successProb, PMF.pure_map, hk c hc]
    norm_num

theorem upper (C : Finset (ι → Bool)) (h2 : 2 ≤ C.card) :
    ∃ k : ℕ, (k : ℝ) ≤ 3 * Real.logb 2 (C.card : ℝ) / gammaParam C ∧
      k ∈ {T : ℕ | ∃ R : RandDecisionTree ι Bool (ι → Bool), RandMakesAtMost R T ∧
        ∀ c ∈ C, successProb R c c ≥ 2 / 3} := by
  have hγ := gammaParam_pos C h2
  have hγ1 := gammaParam_le_one C h2
  set γ := gammaParam C with hγdef
  have hCpos : (0:ℝ) < C.card := by exact_mod_cast (by omega : 0 < C.card)
  have hC2 : (2:ℝ) ≤ C.card := by exact_mod_cast h2
  set x := Real.log C.card / γ with hx
  have hlog2 : Real.log 2 ≤ Real.log C.card := Real.log_le_log (by norm_num) hC2
  have hl2lo : (1:ℝ)/2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hl2hi : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : (1:ℝ)/2 ≤ x := by
    rw [hx, le_div_iff₀ hγ]
    nlinarith
  refine ⟨⌈x⌉₊, ?_, ?_⟩
  · have h1 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0
    have h3 : 3 * Real.logb 2 (C.card : ℝ) / γ = 3 * x / Real.log 2 := by
      rw [hx, Real.logb]; field_simp
    rw [h3, le_div_iff₀ (by linarith)]
    nlinarith
  · apply mem_build
    refine build_correct C γ hγ1 (fun S hS h => gammaParam_le C S hS h) ⌈x⌉₊ C subset_rfl ?_
    have hk : γ * (⌈x⌉₊ : ℝ) ≥ Real.log C.card := by
      have : x ≤ ⌈x⌉₊ := Nat.le_ceil x
      rw [hx, div_le_iff₀ hγ] at this
      linarith
    have h1 : (1 - γ) ^ ⌈x⌉₊ ≤ Real.exp (-(γ * ⌈x⌉₊)) := by
      calc (1 - γ) ^ ⌈x⌉₊ ≤ (Real.exp (-γ)) ^ ⌈x⌉₊ := by
            apply pow_le_pow_left₀ (by linarith)
            linarith [Real.add_one_le_exp (-γ)]
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp (-(γ * ⌈x⌉₊)) ≤ (C.card : ℝ)⁻¹ := by
      rw [← Real.exp_log hCpos, ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    calc (C.card : ℝ) * (1 - γ) ^ ⌈x⌉₊ ≤ C.card * (C.card : ℝ)⁻¹ := by gcongr; exact h1.trans h2
      _ = 1 := mul_inv_cancel₀ hCpos.ne'
      _ < 2 := by norm_num

end SGAux

namespace SGAux
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem exists_tree (C : Finset (ι → Bool)) (h2 : 2 ≤ C.card) :
    ∃ R : RandDecisionTree ι Bool (ι → Bool), RandMakesAtMost R (classicalExactComplexity C) ∧
      ∀ c ∈ C, successProb R c c ≥ 2 / 3 := by
  obtain ⟨k, _, hk⟩ := upper C h2
  exact Nat.sInf_mem (s := {T : ℕ | ∃ R : RandDecisionTree ι Bool (ι → Bool), RandMakesAtMost R T ∧
      ∀ c ∈ C, successProb R c c ≥ 2 / 3}) ⟨k, hk⟩

theorem part1 (C : Finset (ι → Bool)) (h2 : 2 ≤ C.card) :
    (1 / 6 : ℝ) / gammaParam C ≤ (classicalExactComplexity C : ℝ) := by
  have hγ := gammaParam_pos C h2
  obtain ⟨R, hR, hS⟩ := exists_tree C h2
  obtain ⟨C0, hC0, hC02, hC0γ⟩ := gammaParam_attained C h2
  set γ := gammaParam C
  set T0 := classicalExactComplexity C
  have hpos : (0:ℝ) < C0.card := by exact_mod_cast (by omega : 0 < C0.card)
  have hbi : ∀ i, ∃ b : Bool, ((C0.filter fun c => c i = b).card : ℝ) ≤ γ * C0.card := by
    intro i
    have hle : min (gammaFrac C0 i false) (gammaFrac C0 i true) ≤ γ := by
      rw [← hC0γ]; unfold gammaPrime
      exact le_ciSup (f := fun i => min (gammaFrac C0 i false) (gammaFrac C0 i true))
        (Set.finite_range _).bddAbove i
    rcases min_le_iff.1 hle with h | h
    · refine ⟨false, ?_⟩
      unfold gammaFrac at h; rw [div_le_iff₀ hpos] at h; exact h
    · refine ⟨true, ?_⟩
      unfold gammaFrac at h; rw [div_le_iff₀ hpos] at h; exact h
  choose b hb using hbi
  have hm : 0 ≤ γ * C0.card := by positivity
  have hsum := sum_le R C0 (T0 * (γ * C0.card) + 1) (by
    intro t ht
    have := cnt_gamma C0 (γ * C0.card) hm b hb t T0 C0 subset_rfl
    have e : (C0.filter fun c => t.eval c = c) = C0.filter fun c => t.queries c ≤ T0 ∧ t.eval c = c := by
      apply Finset.filter_congr
      intro c _
      exact ⟨fun h => ⟨hR t ht c, h⟩, fun h => h.2⟩
    rw [e]; exact this)
  have hlow : ∑ c ∈ C0, (2/3 : ℝ) ≤ ∑ c ∈ C0, successProb R c c :=
    Finset.sum_le_sum fun c hc => hS c (hC0 hc)
  rw [Finset.sum_const, nsmul_eq_mul] at hlow
  have hc2 : (2:ℝ) ≤ C0.card := by exact_mod_cast hC02
  have hTγ : (1/6 : ℝ) ≤ T0 * γ := by
    by_contra hcon
    push_neg at hcon
    nlinarith
  rw [div_le_iff₀ hγ]
  linarith

theorem part2 (C : Finset (ι → Bool)) :
    (1 / 2 : ℝ) * Real.logb 2 (C.card : ℝ) ≤ (classicalExactComplexity C : ℝ) := by
  by_cases h2 : 2 ≤ C.card
  · obtain ⟨R, hR, hS⟩ := exists_tree C h2
    set T0 := classicalExactComplexity C
    have hsum := sum_le R C ((2:ℝ) ^ T0) (by
      intro t ht
      have := cnt_pow t T0 C
      have e : (C.filter fun c => t.eval c = c) = C.filter fun c => t.queries c ≤ T0 ∧ t.eval c = c := by
        apply Finset.filter_congr
        intro c _
        exact ⟨fun h => ⟨hR t ht c, h⟩, fun h => h.2⟩
      rw [e]; exact_mod_cast this)
    have hlow : ∑ c ∈ C, (2/3 : ℝ) ≤ ∑ c ∈ C, successProb R c c :=
      Finset.sum_le_sum fun c hc => hS c hc
    rw [Finset.sum_const, nsmul_eq_mul] at hlow
    have hc2 : (2:ℝ) ≤ C.card := by exact_mod_cast h2
    have hT1 : 1 ≤ T0 := by
      by_contra hcon
      have : T0 = 0 := by omega
      have h1 : (2:ℝ) ^ T0 = 1 := by rw [this]; norm_num
      linarith
    have h2T : (2:ℝ) ≤ 2 ^ T0 := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ T0 := pow_le_pow_right₀ (by norm_num) hT1
    have hCle : (C.card : ℝ) ≤ 2 ^ (2 * T0) := by
      have : (C.card : ℝ) ≤ 3 / 2 * 2 ^ T0 := by linarith
      calc (C.card : ℝ) ≤ 3 / 2 * 2 ^ T0 := this
        _ ≤ 2 ^ T0 * 2 ^ T0 := by nlinarith
        _ = 2 ^ (2 * T0) := by rw [two_mul, pow_add]
    have hl : Real.logb 2 (C.card : ℝ) ≤ 2 * T0 := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by linarith) hCle
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
      simpa using this
    linarith
  · have : C.card ≤ 1 := by omega
    have : Real.logb 2 (C.card : ℝ) = 0 := by
      interval_cases h : C.card <;> simp
    rw [this]; simp

theorem part3 (C : Finset (ι → Bool)) (h2 : 2 ≤ C.card) :
    (classicalExactComplexity C : ℝ) ≤ 3 * Real.logb 2 (C.card : ℝ) / gammaParam C := by
  obtain ⟨k, hk1, hk2⟩ := upper C h2
  have := Nat.sInf_le hk2
  have h3 : (classicalExactComplexity C : ℝ) ≤ k := by exact_mod_cast this
  linarith

end SGAux

open SGAux in
theorem solution :
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Finset (Qubits n → Bool)), 2 ≤ C.card →
        K / gammaParam C ≤ (classicalExactComplexity C : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Finset (Qubits n → Bool)),
        K * Real.logb 2 (C.card : ℝ) ≤ (classicalExactComplexity C : ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (C : Finset (Qubits n → Bool)), 2 ≤ C.card →
        (classicalExactComplexity C : ℝ) ≤ K * Real.logb 2 (C.card : ℝ) / gammaParam C) :=
  ⟨⟨1/6, by norm_num, fun n C h => part1 C h⟩, ⟨1/2, by norm_num, fun n C => part2 C⟩,
    ⟨3, by norm_num, fun n C h => part3 C h⟩⟩
