-- Prove2me | solution 1 for DynStrings.Supplement.theorem_1_2_whp_grammar_size
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T19:43:43.302036+00:00
-- url     : https://prove2.me/submissions/3dde027c-cf50-46d4-9722-ae9a4bc46a60

import Theorems.hex_fa.hex_da.Thm_DynStrings_theorem_1_3_size_tail_bound

open DynStrings MeasureTheory ProbabilityTheory

private theorem member_subs {α : Type} [DecidableEq α] {m : ℕ}
    {S W : List α} (h : W ∈ subs m S) :
    ∃ i, i + m ≤ S.length ∧ W = (S.drop i).take m := by
  simp only [subs, List.mem_toFinset, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by omega, by simp [frag]⟩

private theorem sigma_eq_card {α : Type} [DecidableEq α] (S : List α) :
    sigma S = S.toFinset.card := by
  have hset : subs 1 S = S.toFinset.image (fun a => [a]) := by
    ext W
    constructor
    · intro hW
      obtain ⟨i, hi, rfl⟩ := member_subs hW
      have hi' : i < S.length := by omega
      rw [List.take_one_drop_eq_of_lt_length hi']
      exact Finset.mem_image.mpr ⟨S[i], List.mem_toFinset.mpr (List.getElem_mem hi'), rfl⟩
    · intro hW
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hW
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp ha)
      simp only [subs, List.mem_toFinset, List.mem_map, List.mem_range]
      refine ⟨i, by omega, ?_⟩
      simpa [frag, List.take_one_drop_eq_of_lt_length hi] using congrArg (fun a => [a]) heq
  rw [sigma, dsub, hset]
  exact Finset.card_image_of_injective _ (by intro a b h; simpa using h)

private theorem sigma_le_delta {α : Type} [DecidableEq α] (S : List α) :
    (sigma S : ℝ) ≤ delta S := by
  have h := Finset.le_sup' (s := Finset.Icc 1 (max 1 S.length))
    (fun m => (dsub m S : ℝ) / m)
    (b := 1) (Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩)
  simpa [sigma, delta, maxRatio] using h

private theorem one_le_logb_two {x : ℝ} (hx : 2 ≤ x) : 1 ≤ Real.logb 2 x := by
  rw [← Real.logb_self_eq_one (b := 2) (by norm_num)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx

private theorem lg_le_logb_two {x y : ℝ} (hy : 2 ≤ y) (hxy : x ≤ y) :
    lg x ≤ Real.logb 2 y := by
  exact Real.logb_le_logb_of_le (by norm_num) (by positivity : 0 < max 2 x)
    (max_le hy hxy)

private theorem Dspace_upper {α : Type} [DecidableEq α] (S : List α)
    (hn : 2 ≤ S.length) (hs : 2 ≤ sigma S) :
    Dspace S ≤ delta S * Real.logb 2 S.length := by
  have hn' : (2 : ℝ) ≤ S.length := by exact_mod_cast hn
  have hs' : (2 : ℝ) ≤ sigma S := by exact_mod_cast hs
  have hsig : sigma S ≤ S.length := by rw [sigma_eq_card]; exact List.toFinset_card_le _
  have hsig' : (sigma S : ℝ) ≤ S.length := by exact_mod_cast hsig
  have hlog : Real.logb 2 (sigma S) ≤ Real.logb 2 S.length :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hsig'
  have hlog₀ : 1 ≤ Real.logb 2 S.length := one_le_logb_two hn'
  have hδ : 1 ≤ delta S := (by linarith : (1 : ℝ) ≤ sigma S).trans (sigma_le_delta S)
  have hδ₀ : 0 < delta S := by linarith
  have hmul : Real.logb 2 S.length ≤ delta S * Real.logb 2 S.length :=
    le_mul_of_one_le_left (by linarith) hδ
  have hratio : (S.length : ℝ) * Real.logb 2 (sigma S) / (delta S * Real.logb 2 S.length) ≤
      S.length := by
    apply (div_le_iff₀ (by positivity : 0 < delta S * Real.logb 2 S.length)).2
    exact mul_le_mul_of_nonneg_left (hlog.trans hmul) (Nat.cast_nonneg _)
  unfold Dspace
  exact mul_le_mul_of_nonneg_left (lg_le_logb_two hn' hratio) hδ₀.le

private theorem lg_inverse_failure {n c : ℝ} (hn : 2 ≤ n) (hc : 0 < c) :
    lg (1 / n ^ (-c)) ≤ (1 + c) * Real.logb 2 n := by
  have hn₀ : 0 < n := by linarith
  have hl := one_le_logb_two hn
  rw [Real.rpow_neg hn₀.le, one_div, inv_inv, lg]
  by_cases h : 2 ≤ n ^ c
  · rw [max_eq_right h, Real.logb_rpow_eq_mul_logb_of_pos hn₀]
    nlinarith only [hl]
  · rw [max_eq_left (le_of_not_ge h), Real.logb_self_eq_one (by norm_num)]
    have hmul : Real.logb 2 n ≤ (1 + c) * Real.logb 2 n :=
      le_mul_of_one_le_left (by linarith) (by linarith)
    exact hl.trans hmul

private theorem singleton_round {α : Type} [DecidableEq α] (lt : ℕ → StrSym α → StrSym α → Prop)
    (k : ℕ) (A : StrSym α) : DynStrings.round lt k [A] = [A] := by
  classical
  have hc : cuts lt k [A] = [0, 1] := by
    simp [cuts, List.range_succ, IsCut]
  by_cases hk : k % 2 = 1
  · simp [DynStrings.round, hk, runRound, List.splitBy, List.splitBy.loop]
  · simp [DynStrings.round, hk, blockRound, blockIntervals, hc, frag]

open Classical in
private theorem splitBy_replicate_eq {β : Type} [DecidableEq β] (a : β) {n : ℕ} (hn : 0 < n) :
    (List.replicate n a).splitBy (fun x y => decide (x = y)) = [List.replicate n a] := by
  apply List.splitBy_eq_iff.mpr
  refine ⟨by simp, ?_, ?_, by simp⟩
  · simp [Nat.ne_of_gt hn]
  · intro l hl
    obtain rfl : l = List.replicate n a := by simpa using hl
    exact List.isChain_replicate_of_rel n (by simp)

private theorem unary_run {α : Type} [DecidableEq α] (a : α) {n : ℕ} (hn : 2 ≤ n) :
    runRound 1 (List.replicate n (.term a)) = [.run (.term a) n] := by
  have ha : Active 1 (StrSym.term a) := by norm_num [Active, StrSym.len, StrSym.val, ell]
  unfold runRound
  rw [splitBy_replicate_eq _ (by omega)]
  cases n with
  | zero => omega
  | succ n =>
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.replicate_succ,
      List.length_cons, List.length_replicate]
    have hh : 2 ≤ (List.replicate n (StrSym.term a)).length + 1 ∧ Active 1 (.term a) :=
      ⟨by simpa using hn, ha⟩
    rw [if_pos hh]

private theorem size_unary {α : Type} [DecidableEq α] (lt : ℕ → StrSym α → StrSym α → Prop)
    (a : α) {n : ℕ} (hn : 2 ≤ n) : size lt (List.replicate n a) = 2 := by
  classical
  let S := List.replicate n a
  let A := StrSym.run (.term a) n
  have h₁ : level lt S 1 = [A] := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, level, DynStrings.round, if_pos (by decide), level,
      List.map_replicate]
    exact unary_run a hn
  have hlevel (k : ℕ) (hk : 1 ≤ k) : level lt S k = [A] := by
    induction k, hk using Nat.le_induction with
    | base => exact h₁
    | succ k _ ih => rw [level, ih, singleton_round]
  have hκ : 1 ≤ kappa S.length := by
    have harg : (1 : ℝ) < 4 * max 2 (S.length : ℝ) := by
      have h : (2 : ℝ) ≤ max 2 (S.length : ℝ) := le_max_left _ _
      linarith
    have hl : 0 < Real.logb (4 / 3) (4 * max 2 (S.length : ℝ)) :=
      Real.logb_pos (by norm_num) harg
    have hc : 0 < ⌈Real.logb (4 / 3) (4 * max 2 (S.length : ℝ))⌉₊ :=
      Nat.lt_ceil.mpr (by simpa only [Nat.cast_zero] using hl)
    unfold kappa
    omega
  unfold size grammar
  rw [hlevel _ hκ]
  simp [A, StrSym.symsL, StrSym.syms, StrSym.weight]

private theorem unary_description {α : Type} [DecidableEq α] (S : List α) (hn : 2 ≤ S.length)
    (hσ : ¬ 2 ≤ sigma S) : ∃ a : α, S = List.replicate S.length a ∧ 1 ≤ delta S := by
  have hnonempty : S ≠ [] := by
    rintro rfl
    simp at hn
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil S hnonempty
  have ha' : a ∈ S.toFinset := List.mem_toFinset.mpr ha
  have hcard : S.toFinset.card ≤ 1 := by
    rw [sigma_eq_card] at hσ
    omega
  have hconst : ∀ b ∈ S, b = a := fun b hb =>
    Finset.card_le_one.mp hcard b (List.mem_toFinset.mpr hb) a ha'
  have hσ₁ : 1 ≤ sigma S := by
    rw [sigma_eq_card]
    exact Finset.one_le_card.mpr ⟨a, ha'⟩
  exact ⟨a, List.eq_replicate_of_mem hconst,
    (by exact_mod_cast hσ₁ : (1 : ℝ) ≤ sigma S).trans (sigma_le_delta S)⟩

theorem solution :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
      ∀ (α : Type) [DecidableEq α] (S : List α) (Ω : Type) [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ] (ord : ℕ → Ω → StrSym α → StrSym α → Prop),
        IsRandomOrders μ ord → 2 ≤ S.length →
        μ {ω | C * delta S * Real.logb 2 S.length < (size (fun k => ord k ω) S : ℝ)} ≤
          ENNReal.ofReal ((S.length : ℝ) ^ (-c)) := by
  intro c hc
  obtain ⟨_, _, B, _, _, hB, htail⟩ := theorem_1_3_size_tail_bound
  let C := max 2 (B * (2 + c))
  have hC₂ : 2 ≤ C := le_max_left _ _
  refine ⟨C, by linarith, ?_⟩
  intro α _ S Ω _ μ _ ord ho hn
  let n : ℝ := S.length
  have hn' : 2 ≤ n := by
    change (2 : ℝ) ≤ (S.length : ℝ)
    exact_mod_cast hn
  have hn₀ : 0 < n := by linarith
  have hlog : 1 ≤ Real.logb 2 n := one_le_logb_two hn'
  by_cases hσ : 2 ≤ sigma S
  · let ε := n ^ (-c)
    have hε : 0 < ε := Real.rpow_pos_of_pos hn₀ _
    have hε₁ : ε < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
    have hδ : 0 ≤ delta S := (Nat.cast_nonneg _).trans (sigma_le_delta S)
    have hth : B * (Dspace S + delta S * lg (1 / ε)) ≤ C * delta S * Real.logb 2 n := calc
      _ ≤ B * (delta S * Real.logb 2 n + delta S * ((1 + c) * Real.logb 2 n)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (Dspace_upper S hn hσ) (mul_le_mul_of_nonneg_left (lg_inverse_failure hn' hc) hδ))
          hB.le
      _ = (B * (2 + c)) * delta S * Real.logb 2 n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ) (by linarith)
    exact (measure_mono (fun ω hω => hth.trans_lt hω)).trans
      ((htail α S Ω μ ord ho hσ).2 ε hε hε₁)
  · obtain ⟨a, hS, hδ⟩ := unary_description S hn hσ
    have hsize (ω : Ω) : size (fun k => ord k ω) S = 2 := by
      have h := congrArg (size (fun k => ord k ω)) hS
      exact h.trans (size_unary (fun k => ord k ω) a hn)
    have hth : 2 ≤ C * delta S * Real.logb 2 n :=
      (hC₂.trans (le_mul_of_one_le_right (by linarith) hδ)).trans
        (le_mul_of_one_le_right (by positivity) hlog)
    have hempty : {ω | C * delta S * Real.logb 2 S.length < (size (fun k => ord k ω) S : ℝ)} = ∅ := by
      ext ω
      simp [hsize ω, not_lt_of_ge hth, n]
    simp [hempty]
