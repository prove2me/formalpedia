-- Prove2me | solution 1 for ParityBarrier563.Trilinear.theorem_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:56:30.246181+00:00
-- url     : https://prove2.me/submissions/1c6d6a61-bafb-4c4c-8108-ad9e76967509

import Mathlib
import Definitions.hex_2d.hex_73.Def_ParityBarrier563_Trilinear_Correlation
import Theorems.hex_2c.hex_20.Thm_ParityBarrier563_Trilinear_lemma_4_1

set_option autoImplicit false

namespace ParityBarrier563.Trilinear.T42Aux

open Finset

lemma self_le_two_rpow (x : ℝ) (hx : 1 ≤ x) : x ≤ (2 : ℝ) ^ x := by
  have h := one_add_mul_self_le_rpow_one_add (s := (1 : ℝ)) (by norm_num) hx
  norm_num at h
  linarith

lemma sum_choose_le (N w : ℕ) (w' : ℝ) (hw' : 0 < w') (hwN : w' ≤ N) (hww : (w : ℝ) ≤ w') :
    ∑ j ∈ range (w + 1), (N.choose j : ℝ) ≤ Real.exp w' * ((N : ℝ) / w') ^ w' := by
  have hN : (0 : ℝ) < N := lt_of_lt_of_le hw' hwN
  set x : ℝ := w' / N with hx
  have hx0 : 0 < x := div_pos hw' hN
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hN]; exact hwN
  have hwN' : w ≤ N := by exact_mod_cast hww.trans hwN
  have h1 : x ^ w * ∑ j ∈ range (w + 1), (N.choose j : ℝ) ≤
      ∑ j ∈ range (N + 1), (N.choose j : ℝ) * x ^ j := by
    rw [mul_sum]
    calc ∑ j ∈ range (w + 1), x ^ w * (N.choose j : ℝ)
        ≤ ∑ j ∈ range (w + 1), (N.choose j : ℝ) * x ^ j := by
          apply sum_le_sum
          intro j hj
          have hj' : j ≤ w := Nat.lt_succ_iff.mp (mem_range.mp hj)
          have := pow_le_pow_of_le_one hx0.le hx1 hj'
          have hc : (0 : ℝ) ≤ N.choose j := by positivity
          nlinarith
      _ ≤ ∑ j ∈ range (N + 1), (N.choose j : ℝ) * x ^ j := by
          apply sum_le_sum_of_subset_of_nonneg
          · exact range_subset_range.mpr (by omega)
          · intro j _ _; positivity
  have h2 : ∑ j ∈ range (N + 1), (N.choose j : ℝ) * x ^ j = (x + 1) ^ N := by
    rw [add_pow]; apply sum_congr rfl; intro j _; simp; ring
  have h3 : (x + 1) ^ N ≤ Real.exp w' := by
    calc (x + 1) ^ N ≤ (Real.exp x) ^ N :=
          pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) N
      _ = Real.exp (N * x) := (Real.exp_nat_mul x N).symm
      _ = Real.exp w' := by rw [hx]; field_simp
  have hxw : 0 < x ^ w := pow_pos hx0 w
  have h4 : ∑ j ∈ range (w + 1), (N.choose j : ℝ) ≤ Real.exp w' / x ^ w := by
    rw [le_div_iff₀ hxw]; linarith
  have h5 : 1 / x ^ w ≤ ((N : ℝ) / w') ^ w' := by
    rw [one_div, ← inv_pow, hx, inv_div, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le
    · rw [le_div_iff₀ hw']; linarith
    · exact hww
  calc ∑ j ∈ range (w + 1), (N.choose j : ℝ) ≤ Real.exp w' / x ^ w := h4
    _ = Real.exp w' * (1 / x ^ w) := by ring
    _ ≤ Real.exp w' * ((N : ℝ) / w') ^ w' :=
        mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le

lemma lam_num (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) :
    Real.exp 1 * (2 * (16 * Real.logb 2 (2 / κ) / κ)) ≤
      (2 : ℝ) ^ (κ * (16 * Real.logb 2 (2 / κ) / κ)) := by
  set y : ℝ := 2 / κ with hy
  have hy2 : 2 ≤ y := by rw [hy, le_div_iff₀ hκ0]; linarith
  have hy0 : 0 < y := by linarith
  set L := Real.logb 2 y with hL
  have hexp : κ * (16 * L / κ) = L * 16 := by field_simp
  have hpow : (2 : ℝ) ^ (κ * (16 * L / κ)) = y ^ 16 := by
    rw [hexp, Real.rpow_mul (by norm_num), hL, Real.rpow_logb (by norm_num) (by norm_num) hy0]
    exact_mod_cast Real.rpow_natCast y 16
  rw [hpow]
  have hL2 : L ≤ 2 * y := by
    rw [hL, Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
    have := Real.log_le_sub_one_of_pos hy0
    have := Real.log_two_gt_d9
    nlinarith
  have hL0 : 0 ≤ L := by
    rw [hL]; exact Real.logb_nonneg (by norm_num) (by linarith)
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hκy : 1 / κ = y / 2 := by rw [hy]; field_simp
  have h1 : Real.exp 1 * (2 * (16 * L / κ)) = Real.exp 1 * (16 * L * y) := by
    rw [show 16 * L / κ = 16 * L * (1 / κ) by ring, hκy]; ring
  rw [h1]
  have h2 : Real.exp 1 * (16 * L * y) ≤ 96 * y ^ 2 := by
    have : 16 * L * y ≤ 32 * y ^ 2 := by nlinarith
    have : 0 ≤ 16 * L * y := by positivity
    nlinarith
  have h3 : (2 : ℝ) ^ 14 ≤ y ^ 14 := pow_le_pow_left₀ (by norm_num) hy2 14
  have : y ^ 16 = y ^ 2 * y ^ 14 := by ring
  nlinarith [sq_nonneg y]

open ParityBarrier563.Trilinear

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def cnt (G : BoolFn V) : ℕ := (univ.filter fun x => G x = true).card

def Good (b : ℕ) (τ : ℝ) (G : BoolFn V) : Prop :=
  ∀ π : LitSet V, width π ≤ b →
    avg (fun x => ind G x * ind (termFn π) x) = 0 ∨
      τ * avg (ind G) ≤ avg (fun x => ind G x * ind (termFn π) x)

lemma card_fun_real : (Fintype.card (V → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card V := by
  simp [Fintype.card_fun, Fintype.card_bool]

lemma avg_ind (G : BoolFn V) : avg (ind G) = (cnt G : ℝ) / (2 : ℝ) ^ Fintype.card V := by
  unfold avg ind cnt
  rw [Finset.sum_boole, card_fun_real]

lemma avg_add' (f g : RealFn V) : avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg; rw [sum_add_distrib, add_div]

lemma avg_mono {f g : RealFn V} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (by positivity)

lemma avg_nonneg' {f : RealFn V} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg f := by
  unfold avg; exact div_nonneg (sum_nonneg fun x _ => h x) (by positivity)

lemma ind_nonneg (G : BoolFn V) (x : V → Bool) : 0 ≤ ind G x := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (G : BoolFn V) (x : V → Bool) : ind G x ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma avg_ind_le_one (G : BoolFn V) : avg (ind G) ≤ 1 := by
  have h := avg_mono (f := ind G) (g := fun _ => (1 : ℝ)) (ind_le_one G)
  refine h.trans (le_of_eq ?_)
  unfold avg; simp

lemma avg_ind_ge (G : BoolFn V) (h : ∃ x, G x = true) :
    1 / (2 : ℝ) ^ Fintype.card V ≤ avg (ind G) := by
  obtain ⟨x0, hx0⟩ := h
  unfold avg
  rw [card_fun_real]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : ind G x0 = 1 := by simp [ind, hx0]
  rw [← this]
  exact single_le_sum (f := ind G) (fun x _ => ind_nonneg G x) (mem_univ x0)

lemma exists_of_avg_pos (G : BoolFn V) (h : 0 < avg (ind G)) : ∃ x, G x = true := by
  by_contra hc
  push Not at hc
  have : avg (ind G) = 0 := by
    unfold avg; simp [ind, hc]
  linarith

lemma termFn_iff (π : LitSet V) (x : V → Bool) : termFn π x = true ↔ TermSat π x := by
  unfold termFn; simp

lemma card_eq_width_of_sat (P : LitSet V) (x : V → Bool) (h : TermSat P x) : P.card = width P := by
  unfold width
  rw [card_image_of_injOn]
  intro l1 hl1 l2 hl2 he
  have h1 := h l1 hl1
  have h2 := h l2 hl2
  ext
  · exact he
  · rw [← h1, ← h2, he]

lemma isCNF_and_term {b : ℕ} (hb : 1 ≤ b) {G : BoolFn V} (hG : IsCNF b G) (π : LitSet V) :
    IsCNF b (fun x => G x && termFn π x) := by
  obtain ⟨F, -, hFw, hF⟩ := hG
  refine ⟨F ∪ π.image (fun l => ({l} : LitSet V)), le_top, ?_, ?_⟩
  · intro C hC
    rcases mem_union.mp hC with h | h
    · exact hFw C h
    · obtain ⟨l, -, rfl⟩ := mem_image.mp h
      simp [width]; exact hb
  · intro x
    rw [Bool.and_eq_true, hF x, termFn_iff]
    constructor
    · rintro ⟨h1, h2⟩ C hC
      rcases mem_union.mp hC with h | h
      · exact h1 C h
      · obtain ⟨l, hl, rfl⟩ := mem_image.mp h
        exact ⟨l, mem_singleton_self l, h2 l hl⟩
    · intro h
      refine ⟨fun C hC => h C (mem_union_left _ hC), fun l hl => ?_⟩
      obtain ⟨l', hl', hx⟩ := h {l} (mem_union_right _ (mem_image_of_mem _ hl))
      rw [mem_singleton] at hl'; subst hl'; exact hx

lemma isCNF_and_not_term {b : ℕ} {G : BoolFn V} (hG : IsCNF b G) (π : LitSet V)
    (hπ : width π ≤ b) : IsCNF b (fun x => G x && !termFn π x) := by
  obtain ⟨F, -, hFw, hF⟩ := hG
  refine ⟨insert (π.image fun l => (l.1, !l.2)) F, le_top, ?_, ?_⟩
  · intro C hC
    rcases mem_insert.mp hC with h | h
    · subst h
      have : width (π.image fun l => ((l.1, !l.2) : Literal V)) = width π := by
        simp [width, Finset.image_image, Function.comp_def]
      rw [this]; exact hπ
    · exact hFw C h
  · intro x
    rw [Bool.and_eq_true, hF x]
    have key : ((!termFn π x) = true) ↔ ClauseSat (π.image fun l => ((l.1, !l.2) : Literal V)) x := by
      rw [Bool.not_eq_true', ← Bool.not_eq_true, termFn_iff]
      simp only [TermSat, ClauseSat, mem_image]
      constructor
      · intro h
        push Not at h
        obtain ⟨l, hl, hne⟩ := h
        exact ⟨(l.1, !l.2), ⟨l, hl, rfl⟩, by revert hne; cases x l.1 <;> cases l.2 <;> simp⟩
      · rintro ⟨l', ⟨l, hl, rfl⟩, he⟩ hall
        have := hall l hl
        simp only at he
        rw [this] at he; cases l.2 <;> simp at he
    rw [key]
    constructor
    · rintro ⟨h1, h2⟩ C hC
      rcases mem_insert.mp hC with h | h
      · subst h; exact h2
      · exact h1 C h
    · intro h
      exact ⟨fun C hC => h C (mem_insert_of_mem hC), h _ (mem_insert_self _ _)⟩

theorem claim (b : ℕ) (hb : 1 ≤ b) (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (n : ℕ) :
    ∀ (G : BoolFn V) (Q : LitSet V), cnt G ≤ n → IsCNF b G → (∃ x, G x = true) →
      (∀ x, G x = true → TermSat Q x) →
      ∃ (L : Finset (LitSet V)) (pc : LitSet V → BoolFn V) (sf : LitSet V → ℕ),
        (∀ x, ind G x = ∑ P ∈ L, ind (pc P) x) ∧
        ∀ P ∈ L, IsCNF b (pc P) ∧ (∃ x, pc P x = true) ∧ Good b τ (pc P) ∧
          (∀ x, pc P x = true → G x = true) ∧ (∀ x, pc P x = true → TermSat P x) ∧
          Q ⊆ P ∧ (P \ Q).card ≤ b * sf P ∧ avg (ind (pc P)) ≤ τ ^ sf P * avg (ind G) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G Q hcnt hG hne hQ
  by_cases hs : ∃ π : LitSet V, width π ≤ b ∧ 0 < avg (fun x => ind G x * ind (termFn π) x) ∧
      avg (fun x => ind G x * ind (termFn π) x) < τ * avg (ind G)
  · obtain ⟨π, hπw, hπ0, hπ1⟩ := hs
    set G0 : BoolFn V := fun x => G x && termFn π x with hG0
    set G1 : BoolFn V := fun x => G x && !termFn π x with hG1
    have hsplit : ∀ x, ind G x = ind G0 x + ind G1 x := by
      intro x; simp only [hG0, hG1, ind]; cases G x <;> cases termFn π x <;> simp
    have hprod : ∀ x, ind G0 x = ind G x * ind (termFn π) x := by
      intro x; simp only [hG0, ind]; cases G x <;> cases termFn π x <;> simp
    have havg0 : avg (ind G0) = avg (fun x => ind G x * ind (termFn π) x) := by
      congr 1; funext x; exact hprod x
    have hsum : avg (ind G) = avg (ind G0) + avg (ind G1) := by
      rw [show ind G = fun x => ind G0 x + ind G1 x from funext hsplit]; exact avg_add' _ _
    have hAG : 0 ≤ avg (ind G) := avg_nonneg' (ind_nonneg G)
    have hτG : τ * avg (ind G) ≤ avg (ind G) := by nlinarith
    have h1pos : 0 < avg (ind G1) := by linarith
    have h0pos : 0 < avg (ind G0) := by linarith
    have hne0 := exists_of_avg_pos G0 h0pos
    have hne1 := exists_of_avg_pos G1 h1pos
    have hlt0 : cnt G0 < cnt G := by
      have : avg (ind G0) < avg (ind G) := by linarith
      rw [avg_ind, avg_ind, div_lt_div_iff_of_pos_right (by positivity)] at this
      exact_mod_cast this
    have hlt1 : cnt G1 < cnt G := by
      have : avg (ind G1) < avg (ind G) := by linarith
      rw [avg_ind, avg_ind, div_lt_div_iff_of_pos_right (by positivity)] at this
      exact_mod_cast this
    have hG0G : ∀ x, G0 x = true → G x = true := by
      intro x h; simp only [hG0, Bool.and_eq_true] at h; exact h.1
    have hG1G : ∀ x, G1 x = true → G x = true := by
      intro x h; simp only [hG1, Bool.and_eq_true] at h; exact h.1
    have hπcard : π.card ≤ b := by
      obtain ⟨x, hx⟩ := hne0
      simp only [hG0, Bool.and_eq_true] at hx
      rw [card_eq_width_of_sat π x ((termFn_iff π x).mp hx.2)]; exact hπw
    obtain ⟨L0, pc0, sf0, h0sum, h0P⟩ := ih (cnt G0) (lt_of_lt_of_le hlt0 hcnt) G0 (Q ∪ π) le_rfl
      (isCNF_and_term hb hG π) hne0 (by
        intro x hx
        simp only [hG0, Bool.and_eq_true] at hx
        intro l hl
        rcases mem_union.mp hl with h | h
        · exact hQ x hx.1 l h
        · exact (termFn_iff π x).mp hx.2 l h)
    obtain ⟨L1, pc1, sf1, h1sum, h1P⟩ := ih (cnt G1) (lt_of_lt_of_le hlt1 hcnt) G1 Q le_rfl
      (isCNF_and_not_term hG π hπw) hne1 (fun x hx => hQ x (hG1G x hx))
    have hmem0 : ∀ P ∈ L0, π ⊆ P := fun P hP =>
      subset_union_right.trans (h0P P hP).2.2.2.2.2.1
    have hmem1 : ∀ P ∈ L1, ¬ π ⊆ P := by
      intro P hP hsub
      obtain ⟨-, ⟨x, hx⟩, -, hle, hT, -⟩ := h1P P hP
      have h1 := hle x hx
      have hT' : TermSat π x := fun l hl => hT x hx l (hsub hl)
      simp only [hG1, Bool.and_eq_true] at h1
      rw [(termFn_iff π x).mpr hT'] at h1
      simp at h1
    have hdisj : Disjoint L0 L1 := by
      rw [Finset.disjoint_left]
      intro P h0 h1
      exact hmem1 P h1 (hmem0 P h0)
    refine ⟨L0 ∪ L1, fun P => if π ⊆ P then pc0 P else pc1 P,
      fun P => if π ⊆ P then sf0 P + 1 else sf1 P, ?_, ?_⟩
    · intro x
      rw [sum_union hdisj, hsplit x, h0sum x, h1sum x]
      congr 1
      · apply sum_congr rfl; intro P hP; dsimp only; rw [if_pos (hmem0 P hP)]
      · apply sum_congr rfl; intro P hP; dsimp only; rw [if_neg (hmem1 P hP)]
    · intro P hP
      rcases mem_union.mp hP with hP0 | hP1
      · simp only [if_pos (hmem0 P hP0)]
        obtain ⟨hc, hn, hg, hle, hT, hsub, hcard, havg⟩ := h0P P hP0
        refine ⟨hc, hn, hg, fun x hx => hG0G x (hle x hx), hT,
          subset_union_left.trans hsub, ?_, ?_⟩
        · have hss : P \ Q ⊆ (P \ (Q ∪ π)) ∪ π := by
            intro l hl
            rw [mem_sdiff] at hl
            by_cases hlπ : l ∈ π
            · exact mem_union_right _ hlπ
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hl.1, by
                rw [mem_union]; tauto⟩)
          calc (P \ Q).card ≤ ((P \ (Q ∪ π)) ∪ π).card := card_le_card hss
            _ ≤ (P \ (Q ∪ π)).card + π.card := card_union_le _ _
            _ ≤ b * sf0 P + b := by omega
            _ = b * (sf0 P + 1) := by ring
        · rw [pow_succ]
          calc avg (ind (pc0 P)) ≤ τ ^ sf0 P * avg (ind G0) := havg
            _ ≤ τ ^ sf0 P * (τ * avg (ind G)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                rw [havg0]; exact hπ1.le
            _ = τ ^ sf0 P * τ * avg (ind G) := by ring
      · simp only [if_neg (hmem1 P hP1)]
        obtain ⟨hc, hn, hg, hle, hT, hsub, hcard, havg⟩ := h1P P hP1
        refine ⟨hc, hn, hg, fun x hx => hG1G x (hle x hx), hT, hsub, hcard, ?_⟩
        calc avg (ind (pc1 P)) ≤ τ ^ sf1 P * avg (ind G1) := havg
          _ ≤ τ ^ sf1 P * avg (ind G) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              linarith
  · refine ⟨{Q}, fun _ => G, fun _ => 0, ?_, ?_⟩
    · intro x; simp
    · intro P hP
      rw [mem_singleton] at hP
      subst hP
      refine ⟨hG, hne, ?_, fun x h => h, hQ, subset_refl _, by simp, by simp⟩
      intro π hπ
      by_contra hc
      push Not at hc
      apply hs
      refine ⟨π, hπ, lt_of_le_of_ne ?_ (Ne.symm hc.1), hc.2⟩
      exact avg_nonneg' fun x => mul_nonneg (ind_nonneg _ _) (ind_nonneg _ _)


lemma logb_ge_one (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) : 1 ≤ Real.logb 2 (2 / κ) := by
  have h2 : (2 : ℝ) ≤ 2 / κ := by rw [le_div_iff₀ hκ0]; linarith
  calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
    _ ≤ Real.logb 2 (2 / κ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2

lemma lam_ge (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) : 16 ≤ 16 * Real.logb 2 (2 / κ) / κ := by
  have hL := logb_ge_one κ hκ0 hκ1
  rw [le_div_iff₀ hκ0]; nlinarith

lemma count_bound (κ : ℝ) (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (L : Finset (LitSet V))
    (hL : ∀ P ∈ L, (P.card : ℝ) ≤ Fintype.card V / (16 * Real.logb 2 (2 / κ) / κ)) :
    (L.card : ℝ) ≤ (2 : ℝ) ^ (κ * Fintype.card V) := by
  set lam := 16 * Real.logb 2 (2 / κ) / κ with hlam
  have hlam16 : 16 ≤ lam := lam_ge κ hκ0 hκ1
  have hlam0 : 0 < lam := by linarith
  set n := Fintype.card V with hn
  set w : ℕ := ⌊(n : ℝ) / lam⌋₊ with hw
  have hsub : L ⊆ (range (w + 1)).biUnion (fun j => powersetCard j (univ : Finset (Literal V))) := by
    intro P hP
    rw [mem_biUnion]
    refine ⟨P.card, mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (hL P hP))), ?_⟩
    rw [mem_powersetCard]; exact ⟨subset_univ _, rfl⟩
  have hcard : (L.card : ℝ) ≤ ∑ j ∈ range (w + 1), ((n * 2).choose j : ℝ) := by
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ j ∈ range (w + 1), (powersetCard j (univ : Finset (Literal V))).card =
        ∑ j ∈ range (w + 1), (n * 2).choose j := by
      apply sum_congr rfl; intro j _
      rw [card_powersetCard, card_univ, Fintype.card_prod, Fintype.card_bool]
    rw [h2] at h1
    exact_mod_cast h1
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have hw0 : w = 0 := by rw [hw, h0]; simp
    rw [hw0, h0] at hcard
    simp at hcard
    rw [h0]; simpa using hcard
  · set w' : ℝ := n / lam with hw'
    have hnr : (0 : ℝ) < n := by exact_mod_cast hpos
    have hw'pos : 0 < w' := div_pos hnr hlam0
    have hw'N : w' ≤ ((n * 2 : ℕ) : ℝ) := by
      push_cast
      rw [hw', div_le_iff₀ hlam0]; nlinarith
    have hww : (w : ℝ) ≤ w' := Nat.floor_le (by positivity)
    have hb := sum_choose_le (n * 2) w w' hw'pos hw'N hww
    have hratio : ((n * 2 : ℕ) : ℝ) / w' = 2 * lam := by
      push_cast; rw [hw']; field_simp
    rw [hratio] at hb
    have he : Real.exp w' * (2 * lam) ^ w' = (Real.exp 1 * (2 * lam)) ^ w' := by
      rw [Real.mul_rpow (Real.exp_pos 1).le (by positivity), Real.exp_one_rpow]
    have hnum := lam_num κ hκ0 hκ1
    rw [← hlam] at hnum
    have h3 : (Real.exp 1 * (2 * lam)) ^ w' ≤ ((2 : ℝ) ^ (κ * lam)) ^ w' :=
      Real.rpow_le_rpow (by positivity) hnum hw'pos.le
    have h4 : ((2 : ℝ) ^ (κ * lam)) ^ w' = (2 : ℝ) ^ (κ * n) := by
      rw [← Real.rpow_mul (by norm_num)]
      congr 1; rw [hw']; field_simp
    linarith

lemma size_arith (K1 : ℝ) (hK1 : 0 < K1) (b : ℕ) (hb : 1 ≤ b) (κ : ℝ) (hκ0 : 0 < κ)
    (hκ1 : κ ≤ 1) (Lv : ℝ) (hLv : 0 ≤ Lv) :
    K1 * ((b : ℝ) * Lv / (2 : ℝ) ^ (-(16 * Real.logb 2 (2 / κ) / κ * b))) ≤
      (2 : ℝ) ^ ((max K1 1 + 17) * ((b : ℝ) * Real.logb 2 (2 / κ) / κ)) * Lv := by
  set Lg := Real.logb 2 (2 / κ) with hLg
  have hL1 : 1 ≤ Lg := logb_ge_one κ hκ0 hκ1
  set A := (b : ℝ) * Lg / κ with hA
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hLk : 1 ≤ Lg / κ := by rw [le_div_iff₀ hκ0]; linarith
  have hbA : (b : ℝ) ≤ A := by
    rw [hA, mul_div_assoc]; nlinarith
  have hA1 : 1 ≤ A := hb1.trans hbA
  have h16 : 16 * Lg / κ * b = 16 * A := by rw [hA]; ring
  rw [h16, Real.rpow_neg (by norm_num), div_inv_eq_mul]
  set M := max K1 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hKM : K1 ≤ M := le_max_left _ _
  have hM2 : M ≤ (2 : ℝ) ^ M := self_le_two_rpow M hM1
  have hA2 : A ≤ (2 : ℝ) ^ A := self_le_two_rpow A hA1
  have key : K1 * b * (2 : ℝ) ^ (16 * A) ≤ (2 : ℝ) ^ ((M + 17) * A) := by
    have e1 : (2 : ℝ) ^ ((M + 17) * A) = (2 : ℝ) ^ ((M + 17) * A - (M + 17 * A)) *
        ((2 : ℝ) ^ M * (2 : ℝ) ^ A * (2 : ℝ) ^ (16 * A)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have e2 : 1 ≤ (2 : ℝ) ^ ((M + 17) * A - (M + 17 * A)) := by
      apply Real.one_le_rpow (by norm_num); nlinarith
    have hp : 0 < (2 : ℝ) ^ (16 * A) := by positivity
    have e3 : K1 * b ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ A :=
      mul_le_mul (hKM.trans hM2) (hbA.trans hA2) (by positivity) (by positivity)
    have e4 : K1 * b * (2 : ℝ) ^ (16 * A) ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ A * (2 : ℝ) ^ (16 * A) :=
      mul_le_mul_of_nonneg_right e3 hp.le
    have e5 : 0 ≤ (2 : ℝ) ^ M * (2 : ℝ) ^ A * (2 : ℝ) ^ (16 * A) := by positivity
    rw [e1]; nlinarith
  calc K1 * (b * Lv * (2 : ℝ) ^ (16 * A)) = (K1 * b * (2 : ℝ) ^ (16 * A)) * Lv := by ring
    _ ≤ (2 : ℝ) ^ ((M + 17) * A) * Lv := mul_le_mul_of_nonneg_right key hLv

end ParityBarrier563.Trilinear.T42Aux

open ParityBarrier563.Trilinear ParityBarrier563.Trilinear.T42Aux

theorem solution :
    ∃ K : ℝ, 0 < K ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (b : ℕ) (κ : ℝ) (H : BoolFn V),
        1 ≤ b → 0 < κ → κ ≤ 1 → IsCNF b H →
        ∃ (m : ℕ) (S : Fin m → Finset (V → Bool)),
          (m : ℝ) ≤ (2 : ℝ) ^ (κ * Fintype.card V) ∧
          (∀ i, ∀ x ∈ S i, H x = true) ∧
          (∀ i, ((S i).card : ℝ) ≤
            (2 : ℝ) ^ (K * ((b : ℝ) * Real.logb 2 (2 / κ) / κ)) *
              Real.logb 2 (2 * Fintype.card V + 2)) ∧
          ∀ x, ind H x = ∑ i, ind (closure b (S i)) x := by
  obtain ⟨K1, hK1, h41⟩ := lemma_4_1
  refine ⟨max K1 1 + 17, by positivity, ?_⟩
  intro V _ _ b κ H hb hκ0 hκ1 hH
  by_cases hne : ∃ x, H x = true
  swap
  · refine ⟨0, Fin.elim0, by simp; positivity, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    intro x; push Not at hne; simp [ind, hne x]
  set lam := 16 * Real.logb 2 (2 / κ) / κ with hlam
  have hlam16 : 16 ≤ lam := lam_ge κ hκ0 hκ1
  set τ : ℝ := (2 : ℝ) ^ (-(lam * b)) with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ1 : τ ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    have : (0 : ℝ) ≤ b := by positivity
    nlinarith
  obtain ⟨L, pc, sf, hsum, hP⟩ := claim b hb τ hτ0 hτ1 (cnt H) H ∅ le_rfl hH hne
    (fun x _ => by simp [TermSat])
  have hS : ∀ P ∈ L, ∃ S : Finset (V → Bool), (∀ x ∈ S, H x = true) ∧
      (S.card : ℝ) ≤ K1 * ((b : ℝ) * Real.logb 2 (2 * Fintype.card V + 2) / τ) ∧
      closure b S = pc P := by
    intro P hPL
    obtain ⟨hc, hn, hg, hle, -, -, -, -⟩ := hP P hPL
    obtain ⟨S, hS1, hS2, hS3⟩ := h41 V b τ (pc P) hb hτ0 hτ1 hc hn hg
    exact ⟨S, fun x hx => hle x (hS1 x hx), hS2, hS3⟩
  choose Sf hSf1 hSf2 hSf3 using hS
  have hLv : 0 ≤ Real.logb 2 (2 * (Fintype.card V : ℝ) + 2) := by
    apply Real.logb_nonneg (by norm_num); have : (0 : ℝ) ≤ Fintype.card V := by positivity
    linarith
  refine ⟨L.card, fun i => Sf (L.equivFin.symm i).1 (L.equivFin.symm i).2, ?_, ?_, ?_, ?_⟩
  · apply count_bound κ hκ0 hκ1 L
    intro P hPL
    obtain ⟨-, hn, -, -, -, -, hcard, havg⟩ := hP P hPL
    rw [Finset.sdiff_empty] at hcard
    have hge := avg_ind_ge (pc P) hn
    have hH1 := avg_ind_le_one H
    have hτs : τ ^ sf P = (2 : ℝ) ^ (-(lam * b * sf P)) := by
      rw [hτ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
    have h1 : (2 : ℝ) ^ (-(Fintype.card V : ℝ)) ≤ (2 : ℝ) ^ (-(lam * b * sf P)) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← one_div, ← hτs]
      calc 1 / (2 : ℝ) ^ Fintype.card V ≤ avg (ind (pc P)) := hge
        _ ≤ τ ^ sf P * avg (ind H) := havg
        _ ≤ τ ^ sf P * 1 := mul_le_mul_of_nonneg_left hH1 (by positivity)
        _ = τ ^ sf P := mul_one _
    rw [Real.rpow_le_rpow_left_iff (by norm_num)] at h1
    have hlam0 : 0 < lam := by linarith
    rw [le_div_iff₀ hlam0]
    have : (P.card : ℝ) ≤ b * sf P := by exact_mod_cast hcard
    nlinarith
  · intro i x hx; exact hSf1 _ _ x hx
  · intro i
    refine (hSf2 _ _).trans ?_
    have := size_arith K1 hK1 b hb κ hκ0 hκ1 _ hLv
    rw [hτ]; push_cast at this ⊢; exact this
  · intro x
    rw [hsum x]
    have : ∀ i : Fin L.card, ind (closure b (Sf (L.equivFin.symm i).1 (L.equivFin.symm i).2)) x =
        ind (pc (L.equivFin.symm i).1) x := by
      intro i; rw [hSf3]
    rw [Finset.sum_congr rfl (fun i _ => this i)]
    rw [Equiv.sum_comp L.equivFin.symm (fun p : L => ind (pc p.1) x)]
    exact (Finset.sum_coe_sort L (fun P => ind (pc P) x)).symm
