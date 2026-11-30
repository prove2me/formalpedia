-- Prove2me | solution 1 for RecGaussColoring.Main.T15.trial_success
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:03:15.566244+00:00
-- url     : https://prove2.me/submissions/4f6c7f67-414c-4f4a-ac14-2a5f6beaf070

import Definitions.hex_26.hex_7e.Def_RecGaussColoring_T15_Alg
import Definitions.hex_fc.hex_09.Def_RecGaussColoring_Main_Rounding
import Definitions.hex_65.hex_bf.Def_STOC2027BoolCSP_Approximation_Machine
import Theorems.hex_b3.hex_4a.Thm_RecGaussColoring_Main_T15_kms_expectation_approx
import Theorems.hex_5d.hex_2a.Thm_STOC2027BoolCSP_Approximation_lemma_7_3_sampler_coupling

namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15

theorem getD_flatten_uniform {α : Type} (L : List (List α)) (n : ℕ) (hL : ∀ l ∈ L, l.length = n)
    (i j : ℕ) (hj : j < n) (d : α) :
    L.flatten.getD (i * n + j) d = (L.getD i []).getD j d := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    have ha : a.length = n := hL a (by simp)
    have hL' : ∀ l ∈ L, l.length = n := fun l hl => hL l (by simp [hl])
    rcases i with _ | i
    · simp only [List.flatten_cons, zero_mul, zero_add, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    · simp only [List.flatten_cons, List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by rw [ha]; nlinarith)]
      have : (i + 1) * n + j - a.length = i * n + j := by rw [ha]; ring_nf; omega
      rw [this, ih hL' i]

theorem adjOf_encGraph (I : Graph3) (i j : Fin I.n) :
    adjOf (encGraph I) I.n i j = true ↔ I.G.Adj i j := by
  classical
  unfold adjOf encGraph
  have h1 : 1 + i.val * I.n + j.val = (i.val * I.n + j.val) + 1 := by omega
  simp only [h1, List.getD_cons_succ]
  rw [List.flatMap_def]
  rw [getD_flatten_uniform _ I.n (by intro l hl; simp at hl; obtain ⟨a, rfl⟩ := hl; simp) _ _ j.isLt]
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : I.G.Adj i j <;> simp [List.getD_eq_getElem?_getD, hi, hj, h]

theorem edge_enc (I : Graph3) (i j : Fin I.n) :
    edge (adjOf (encGraph I) I.n) i j = true ↔ I.G.Adj i j := by
  unfold edge
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, adjOf_encGraph]
  constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · exact h.symm
  · intro h; exact ⟨h.ne, Or.inl h⟩

theorem edge_symm {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) : edge adj i j = edge adj j i := by
  unfold edge; cases adj i j <;> cases adj j i <;> by_cases h : i = j <;> simp [h, eq_comm]

/-! ## Greedy matching -/

def stepG {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) (M : List (Fin n × Fin n))
    (e : Fin n × Fin n) : List (Fin n × Fin n) :=
  if decide (e.1 < e.2) && sel e.1 && sel e.2 && edge adj e.1 e.2 &&
      !isMatched M e.1 && !isMatched M e.2 then M ++ [e] else M

theorem greedy_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) :
    greedyMatching adj sel = (pairsList n).foldl (stepG adj sel) [] := rfl

theorem isMatched_iff {n : ℕ} (M : List (Fin n × Fin n)) (i : Fin n) :
    isMatched M i = true ↔ ∃ e ∈ M, e.1 = i ∨ e.2 = i := by
  unfold isMatched; simp

theorem fold_sub {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) (l : List (Fin n × Fin n)) :
    ∀ M, ∀ e ∈ M, e ∈ l.foldl (stepG adj sel) M := by
  induction l with
  | nil => intro M e he; simpa using he
  | cons a l ih =>
    intro M e he
    simp only [List.foldl_cons]
    apply ih
    unfold stepG; split_ifs <;> simp [he]

theorem fold_matched {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool)
    (l : List (Fin n × Fin n)) (M : List (Fin n × Fin n)) (i : Fin n) (h : isMatched M i = true) :
    isMatched (l.foldl (stepG adj sel) M) i = true := by
  rw [isMatched_iff] at *
  obtain ⟨e, he, h⟩ := h
  exact ⟨e, fold_sub adj sel l M e he, h⟩

theorem fold_maximal {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool)
    (l : List (Fin n × Fin n)) : ∀ M, ∀ e ∈ l, e.1 < e.2 → sel e.1 = true → sel e.2 = true →
      edge adj e.1 e.2 = true →
      isMatched (l.foldl (stepG adj sel) M) e.1 = true ∨
        isMatched (l.foldl (stepG adj sel) M) e.2 = true := by
  induction l with
  | nil => intro M e he; simp at he
  | cons a l ih =>
    intro M e he h12 hs1 hs2 hed
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 he with rfl | he'
    · by_cases hm1 : isMatched M e.1 = true
      · left; exact fold_matched _ _ _ _ _ (by unfold stepG; split_ifs <;> simp_all [isMatched_iff])
      by_cases hm2 : isMatched M e.2 = true
      · right; exact fold_matched _ _ _ _ _ (by unfold stepG; split_ifs <;> simp_all [isMatched_iff])
      have hst : stepG adj sel M e = M ++ [e] := by
        unfold stepG; simp_all
      left
      apply fold_matched
      rw [hst, isMatched_iff]; exact ⟨e, by simp, Or.inl rfl⟩
    · exact ih _ e he' h12 hs1 hs2 hed

theorem mem_pairsList {n : ℕ} (i j : Fin n) : (i, j) ∈ pairsList n := by
  unfold pairsList; simp

theorem greedy_maximal {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) (i j : Fin n)
    (hij : i ≠ j) (hi : sel i = true) (hj : sel j = true) (he : edge adj i j = true) :
    isMatched (greedyMatching adj sel) i = true ∨ isMatched (greedyMatching adj sel) j = true := by
  rw [greedy_eq]
  rcases lt_or_gt_of_ne hij with h | h
  · exact fold_maximal adj sel _ [] (i, j) (mem_pairsList i j) h hi hj he
  · rw [edge_symm] at he
    exact (fold_maximal adj sel _ [] (j, i) (mem_pairsList j i) h hj hi he).symm

def disj {n : ℕ} (e f : Fin n × Fin n) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem fold_inv {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool)
    (l : List (Fin n × Fin n)) : ∀ M : List (Fin n × Fin n),
      (∀ e ∈ M, e.1 < e.2 ∧ sel e.1 = true ∧ sel e.2 = true ∧ edge adj e.1 e.2 = true) →
      M.Pairwise disj →
      (∀ e ∈ l.foldl (stepG adj sel) M,
          e.1 < e.2 ∧ sel e.1 = true ∧ sel e.2 = true ∧ edge adj e.1 e.2 = true) ∧
        (l.foldl (stepG adj sel) M).Pairwise disj := by
  induction l with
  | nil => intro M h1 h2; exact ⟨h1, h2⟩
  | cons a l ih =>
    intro M h1 h2
    simp only [List.foldl_cons]
    apply ih
    · unfold stepG
      split_ifs with hc
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact h1 e he
        · simp at he; subst he; simp_all
      · exact h1
    · unfold stepG
      split_ifs with hc
      · rw [List.pairwise_append]
        refine ⟨h2, by simp, ?_⟩
        intro e he f hf
        simp at hf; subst hf
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hc
        obtain ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hm1⟩, hm2⟩ := hc
        have n1 : ¬ (e.1 = f.1 ∨ e.2 = f.1) := by
          intro h; have := (isMatched_iff M f.1).2 ⟨e, he, h⟩; simp_all
        have n2 : ¬ (e.1 = f.2 ∨ e.2 = f.2) := by
          intro h; have := (isMatched_iff M f.2).2 ⟨e, he, h⟩; simp_all
        unfold disj; push Not at n1 n2; exact ⟨n1.1, n2.1, n1.2, n2.2⟩
      · exact h2

theorem greedy_inv {n : ℕ} (adj : Fin n → Fin n → Bool) (sel : Fin n → Bool) :
    (∀ e ∈ greedyMatching adj sel,
          e.1 < e.2 ∧ sel e.1 = true ∧ sel e.2 = true ∧ edge adj e.1 e.2 = true) ∧
        (greedyMatching adj sel).Pairwise disj := by
  rw [greedy_eq]; exact fold_inv adj sel _ [] (by simp) List.Pairwise.nil

/-- The output of the KMS step is independent. -/
theorem kmsRound_indep (I : Graph3) (sel : Fin I.n → Bool) (i j : Fin I.n)
    (hi : kmsRound (adjOf (encGraph I) I.n) sel i = true)
    (hj : kmsRound (adjOf (encGraph I) I.n) sel j = true) : ¬ I.G.Adj i j := by
  intro hadj
  unfold kmsRound at hi hj
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi hj
  rcases greedy_maximal (adjOf (encGraph I) I.n) sel i j hadj.ne hi.1 hj.1
    ((edge_enc I i j).2 hadj) with h | h
  · rw [hi.2] at h; exact absurd h (by simp)
  · rw [hj.2] at h; exact absurd h (by simp)

end RecGaussColoring.Main.T15A


namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15

/-! ## The best-of-trials fold -/

theorem fold_best {n : ℕ} (S : ℕ → Fin n → Bool) (l : List ℕ) :
    ∀ init : Fin n → Bool,
      (∀ r ∈ l, setCard (S r) ≤ setCard
        (l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init)) ∧
      (l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init = init ∨
        ∃ r ∈ l, l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init = S r) ∧
      setCard init ≤ setCard
        (l.foldl (fun acc r => if setCard acc < setCard (S r) then S r else acc) init) := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons]
    set init' := if setCard init < setCard (S a) then S a else init with hinit'
    obtain ⟨h1, h2, h3⟩ := ih init'
    have ha : setCard (S a) ≤ setCard init' := by
      rw [hinit']; split_ifs with h
      · exact le_rfl
      · omega
    have hi : setCard init ≤ setCard init' := by
      rw [hinit']; split_ifs with h
      · omega
      · exact le_rfl
    refine ⟨?_, ?_, le_trans hi h3⟩
    · intro r hr
      rcases List.mem_cons.1 hr with rfl | hr
      · exact le_trans ha h3
      · exact h1 r hr
    · rcases h2 with h | ⟨r, hr, h⟩
      · rw [h, hinit']
        split_ifs
        · right; exact ⟨a, by simp, rfl⟩
        · left; rfl
      · right; exact ⟨r, by simp [hr], h⟩

/-! ## Block decomposition of coin strings -/

theorem blk_lt {m T r k : ℕ} (hr : r < m) (hk : k < T) : r * T + k < m * T := by
  calc r * T + k < r * T + T := by omega
    _ = (r + 1) * T := by ring
    _ ≤ m * T := Nat.mul_le_mul_right _ hr

def blk (m T K : ℕ) (s : Fin (m * T + K) → Bool) : (Fin m → Fin T → Bool) × (Fin K → Bool) :=
  (fun r k => s ⟨r * T + k, by have := blk_lt r.isLt k.isLt; omega⟩,
   fun j => s ⟨m * T + j, by omega⟩)

theorem blk_bij (m T K : ℕ) : Function.Bijective (blk m T K) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro s s' h
    funext i
    by_cases hi : i.val < m * T
    · have hT : 0 < T := by
        rcases Nat.eq_zero_or_pos T with h0 | h0
        · subst h0; simp at hi
        · exact h0
      have hr : i.val / T < m := (Nat.div_lt_iff_lt_mul hT).2 hi
      have hk : i.val % T < T := Nat.mod_lt _ hT
      have := congrFun (congrFun (congrArg Prod.fst h) ⟨i.val / T, hr⟩) ⟨i.val % T, hk⟩
      simp only [blk] at this
      have he : i = ⟨i.val / T * T + i.val % T, by have := blk_lt hr hk; omega⟩ := by
        ext; simp [Nat.div_add_mod']
      rw [he]; exact this
    · have hj : i.val - m * T < K := by omega
      have := congrFun (congrArg Prod.snd h) ⟨i.val - m * T, hj⟩
      simp only [blk] at this
      have he : i = ⟨m * T + (i.val - m * T), by omega⟩ := by ext; simp; omega
      rw [he]; exact this
  · simp [Fintype.card_prod, pow_add, pow_mul, mul_comm]
    rw [← pow_mul, ← pow_mul, mul_comm]

theorem card_blk_filter (m T K : ℕ) (P : (Fin m → Fin T → Bool) × (Fin K → Bool) → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun s : Fin (m * T + K) → Bool => P (blk m T K s)).card =
      (Finset.univ.filter P).card := by
  apply Finset.card_equiv (Equiv.ofBijective _ (blk_bij m T K))
  intro s; simp

theorem card_allfail (m T K : ℕ) (Q : (Fin T → Bool) → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : (Fin m → Fin T → Bool) × (Fin K → Bool) => ∀ r, Q (p.1 r)).card =
      (Finset.univ.filter Q).card ^ m * 2 ^ K := by
  have : (Finset.univ.filter fun p : (Fin m → Fin T → Bool) × (Fin K → Bool) => ∀ r, Q (p.1 r)) =
      (Fintype.piFinset fun _ : Fin m => Finset.univ.filter Q) ×ˢ Finset.univ := by
    ext p; simp [Fintype.mem_piFinset]
  rw [this, Finset.card_product, Fintype.card_piFinset]
  simp

/-- Reading `n` samples at offset `off` is the same as reading them from the block at `off`. -/
theorem gaussVec_shift (n b : ℕ) (coins : ℕ → Bool) (off : ℕ) :
    gaussVec n b coins off =
      gaussVec n b (CongruencyTU.extendCoins (fun k : Fin (n * b) => coins (off + k.val))) 0 := by
  funext k
  unfold gaussVec
  congr 1
  funext j
  have hlt : k.val * b + j.val < n * b := blk_lt k.isLt j.isLt
  simp [CongruencyTU.extendCoins, hlt, Nat.add_assoc]

end RecGaussColoring.Main.T15A


namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15 Matrix
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.SDPSolver

def PSDq {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) : Prop := ∀ x : Fin m → ℚ, 0 ≤ x ⬝ᵥ A *ᵥ x

theorem quad_succ {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℚ) (hA : Aᵀ = A) (s : ℚ) (y : Fin m → ℚ) :
    (Fin.cons s y : Fin (m+1) → ℚ) ⬝ᵥ A *ᵥ (Fin.cons s y) =
      s * s * A 0 0 + 2 * s * (∑ j, A 0 j.succ * y j) +
        ∑ i, ∑ j, y i * A i.succ j.succ * y j := by
  have hs : ∀ i j, A j i = A i j := fun i j => by
    have := congrFun (congrFun hA i) j; simpa [transpose_apply] using this
  simp only [dotProduct, mulVec, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have e : ∀ i : Fin m, A i.succ 0 = A 0 i.succ := fun i => hs 0 i.succ
  simp only [mul_add, Finset.sum_add_distrib, e]
  have e1 : ∑ i, y i * (A 0 i.succ * s) = s * ∑ j, A 0 j.succ * y j := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have e2 : ∑ i, y i * ∑ j, A i.succ j.succ * y j = ∑ i, ∑ j, y i * A i.succ j.succ * y j := by
    apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _; ring
  rw [e1, e2]; ring

theorem ldl_spec : ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℚ), Aᵀ = A → PSDq A →
    (∀ k, 0 ≤ (ldl m A).2 k) ∧
      ∀ i j, A i j = ∑ k, (ldl m A).1 i k * (ldl m A).2 k * (ldl m A).1 j k := by
  intro m
  induction m with
  | zero => intro A _ _; exact ⟨fun k => k.elim0, fun i => i.elim0⟩
  | succ m ih =>
    intro A hA hpsd
    have hs : ∀ i j, A j i = A i j := fun i j => by
      have := congrFun (congrFun hA i) j; simpa [transpose_apply] using this
    by_cases ha : 0 < A 0 0
    · set a := A 0 0 with ha_def
      set A' : Matrix (Fin m) (Fin m) ℚ := fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / a
        with hA'
      have hane : a ≠ 0 := ha.ne'
      have hA's : A'ᵀ = A' := by
        funext i j; show A' j i = A' i j; rw [hA']; dsimp only
        rw [hs i.succ j.succ, hs 0 j.succ, hs 0 i.succ]; ring
      have hA'p : PSDq A' := by
        intro y
        have h := hpsd (Fin.cons (-(∑ j, A 0 j.succ * y j) / a) y)
        rw [quad_succ A hA] at h
        set B := ∑ j, A 0 j.succ * y j with hB
        set Q := ∑ i, ∑ j, y i * A i.succ j.succ * y j with hQ
        have hq : y ⬝ᵥ A' *ᵥ y = Q - B * B / a := by
          calc y ⬝ᵥ A' *ᵥ y = ∑ i, ∑ j, (y i * A i.succ j.succ * y j -
                (A 0 i.succ * y i) * (A 0 j.succ * y j) / a) := by
                simp only [dotProduct, mulVec, hA', Finset.mul_sum]
                apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
                rw [hs 0 i.succ]; ring
            _ = Q - B * B / a := by
                rw [hQ, hB, Finset.sum_mul_sum, Finset.sum_div]
                simp only [Finset.sum_sub_distrib, Finset.sum_div]
        have h2 : -B / a * (-B / a) * a + 2 * (-B / a) * B + Q = Q - B * B / a := by
          field_simp; ring
        rw [hq, ← h2]; exact h
      obtain ⟨hD, hLD⟩ := ih A' hA's hA'p
      have hl : ldl (m+1) A = ((Fin.cons (Fin.cons 1 0 : Fin (m + 1) → ℚ)
          (fun i => (Fin.cons (A i.succ 0 / A 0 0) ((ldl m A').1 i) : Fin (m + 1) → ℚ)) :
          Fin (m + 1) → Fin (m + 1) → ℚ), (Fin.cons (A 0 0) (ldl m A').2 : Fin (m + 1) → ℚ)) := by
        rw [ldl, if_pos ha]
        rfl
      rw [hl]
      refine ⟨fun k => ?_, fun i j => ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) k
        · simp only [Fin.cons_zero]; exact ha.le
        · simp only [Fin.cons_succ]; exact hD k
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero,
            zero_mul, Finset.sum_const_zero, add_zero, mul_one, one_mul]
        · rw [hs j.succ 0]; simp only [← ha_def]; field_simp
        · simp only [← ha_def]; field_simp
        · rw [← hLD i j, hA']; dsimp only; rw [hs j.succ 0]; simp only [← ha_def]; field_simp; ring
    · have ha0 : A 0 0 = 0 := by
        have h := hpsd (Fin.cons 1 0)
        rw [quad_succ A hA] at h
        simp at h; linarith
      have hrow : ∀ j : Fin m, A 0 j.succ = 0 := by
        intro j
        by_contra hne
        have h := hpsd (Fin.cons (-(A j.succ j.succ + 1) / (2 * A 0 j.succ)) (Pi.single j 1))
        rw [quad_succ A hA] at h
        simp only [ha0, mul_zero, zero_add, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, zero_mul, Finset.sum_ite_eq] at h
        field_simp at h
        linarith
      set A' : Matrix (Fin m) (Fin m) ℚ := fun i j => A i.succ j.succ with hA'
      have hA's : A'ᵀ = A' := by
        funext i j; show A' j i = A' i j; rw [hA']; exact hs i.succ j.succ
      have hA'p : PSDq A' := by
        intro y
        have h := hpsd (Fin.cons 0 y)
        rw [quad_succ A hA] at h
        simp only [zero_mul, mul_zero, zero_add] at h
        simp only [dotProduct, mulVec, hA', Finset.mul_sum]
        have e2 : ∀ i j : Fin m, y i * (A i.succ j.succ * y j) = y i * A i.succ j.succ * y j :=
            fun i j => by ring
        simp only [e2]; linarith
      obtain ⟨hD, hLD⟩ := ih A' hA's hA'p
      have hl : ldl (m+1) A = ((Fin.cons (Fin.cons 1 0 : Fin (m + 1) → ℚ)
          (fun i => (Fin.cons 0 ((ldl m A').1 i) : Fin (m + 1) → ℚ)) :
          Fin (m + 1) → Fin (m + 1) → ℚ), (Fin.cons 0 (ldl m A').2 : Fin (m + 1) → ℚ)) := by
        rw [ldl, if_neg ha]
        rfl
      rw [hl]
      refine ⟨fun k => ?_, fun i j => ?_⟩
      · refine Fin.cases ?_ (fun k => ?_) k
        · simp only [Fin.cons_zero]; exact le_rfl
        · simp only [Fin.cons_succ]; exact hD k
      · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
          simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, mul_zero,
            zero_mul, Finset.sum_const_zero, add_zero, mul_one, one_mul, zero_add]
        · exact ha0
        · exact hrow j
        · rw [hs]; exact hrow i
        · rw [← hLD i j]

end RecGaussColoring.Main.T15A


namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15 Matrix
open STOC2027BoolCSP.Approximation STOC2027BoolCSP.Approximation.SDPSolver

theorem sqrtLow_spec (m : ℕ) (x : ℚ) (hx : 0 ≤ x) :
    0 ≤ (sqrtLow m x : ℝ) ∧ (sqrtLow m x : ℝ) ≤ Real.sqrt (x : ℝ) ∧
      Real.sqrt (x : ℝ) ≤ (sqrtLow m x : ℝ) + 1 / 2 ^ m := by
  have hp : 0 ≤ x.num := Rat.num_nonneg.mpr hx
  have hq : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hq1 : (1 : ℝ) ≤ x.den := by exact_mod_cast x.den_pos
  set N : ℕ := x.num.toNat * x.den * 4 ^ m with hN
  have hNr : (N : ℝ) = (x.num : ℝ) * x.den * 4 ^ m := by
    have ht : ((x.num.toNat : ℕ) : ℝ) = (x.num : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hp
    rw [hN]; push_cast; rw [ht]
  have hxr : (x : ℝ) = (x.num : ℝ) / x.den := by
    rw [← Rat.cast_intCast, ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hsq : Real.sqrt (x : ℝ) = Real.sqrt N / (2 ^ m * x.den) := by
    rw [eq_div_iff (by positivity)]
    have h4 : (4 : ℝ) ^ m = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hNr, hxr, h4]
    have : (x.num : ℝ) * x.den * ((2:ℝ) ^ m) ^ 2 = (x.num : ℝ) / x.den * (2 ^ m * x.den) ^ 2 := by
      field_simp
    rw [this, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq (by positivity)]
  have hsl : (sqrtLow m x : ℝ) = (Nat.sqrt N : ℝ) / (2 ^ m * x.den) := by
    unfold sqrtLow; push_cast; rfl
  have hlo := Real.nat_sqrt_le_real_sqrt (a := N)
  have hhi := Real.real_sqrt_lt_nat_sqrt_succ (a := N)
  refine ⟨by rw [hsl]; positivity, ?_, ?_⟩
  · rw [hsl, hsq]; exact div_le_div_of_nonneg_right hlo (by positivity)
  · rw [hsl, hsq]
    calc Real.sqrt N / (2 ^ m * x.den) ≤ ((Nat.sqrt N : ℝ) + 1) / (2 ^ m * x.den) :=
          div_le_div_of_nonneg_right hhi.le (by positivity)
      _ = (Nat.sqrt N : ℝ) / (2 ^ m * x.den) + 1 / (2 ^ m * x.den) := by rw [add_div]
      _ ≤ (Nat.sqrt N : ℝ) / (2 ^ m * x.den) + 1 / 2 ^ m := by
          gcongr
          nlinarith

theorem factor_entry (b : ℕ) (L D : ℚ) (hD : 0 ≤ D) :
    let Mt : ℚ := (if L < 0 then -1 else 1) * sqrtLow b (L ^ 2 * D)
    let M : ℝ := (L : ℝ) * Real.sqrt (D : ℝ)
    |(Mt : ℝ) - M| ≤ 1 / 2 ^ b ∧ |(Mt : ℝ)| ≤ |M| := by
  intro Mt M
  have hy : (0 : ℚ) ≤ L ^ 2 * D := by positivity
  obtain ⟨h0, h1, h2⟩ := sqrtLow_spec b _ hy
  have hs : Real.sqrt (((L ^ 2 * D : ℚ)) : ℝ) = |(L : ℝ)| * Real.sqrt (D : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
  rw [hs] at h1 h2
  have hM : |M| = |(L : ℝ)| * Real.sqrt (D : ℝ) := by
    simp only [M, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hL : L < 0
  · have hLr : (L : ℝ) < 0 := by exact_mod_cast hL
    have hMt : (Mt : ℝ) = -(sqrtLow b (L ^ 2 * D) : ℝ) := by
      simp only [Mt, if_pos hL]; push_cast; ring
    have hMv : M = -(|(L : ℝ)| * Real.sqrt (D : ℝ)) := by
      simp only [M, abs_of_neg hLr]; ring
    rw [hM, hMt, hMv]
    constructor
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_neg, abs_of_nonneg h0]; exact h1
  · have hLr : 0 ≤ (L : ℝ) := by exact_mod_cast not_lt.mp hL
    have hMt : (Mt : ℝ) = (sqrtLow b (L ^ 2 * D) : ℝ) := by
      simp only [Mt, if_neg hL]; push_cast; ring
    have hMv : M = |(L : ℝ)| * Real.sqrt (D : ℝ) := by
      simp only [M, abs_of_nonneg hLr]
    rw [hM, hMt, hMv]
    constructor
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_of_nonneg h0]; exact h1

/-- The real factor `M = L √D` of a PSD symmetric rational matrix. -/
noncomputable def realFactor {n : ℕ} (W : Matrix (Fin n) (Fin n) ℚ) : Fin n → Fin n → ℝ :=
  fun i k => ((ldl n W).1 i k : ℝ) * Real.sqrt ((ldl n W).2 k : ℝ)

theorem realFactor_gram {n : ℕ} (W : Matrix (Fin n) (Fin n) ℚ) (hs : Wᵀ = W) (hp : PSDq W) (i j : Fin n) :
    ∑ k, realFactor W i k * realFactor W j k = (W i j : ℝ) := by
  obtain ⟨hD, hLD⟩ := ldl_spec n W hs hp
  rw [hLD i j]; push_cast
  apply Finset.sum_congr rfl; intro k _
  unfold realFactor
  have hDk : (0 : ℝ) ≤ ((ldl n W).2 k : ℝ) := by exact_mod_cast hD k
  have := Real.mul_self_sqrt hDk
  calc _ = ((ldl n W).1 i k : ℝ) * ((ldl n W).1 j k : ℝ) *
        (Real.sqrt ((ldl n W).2 k : ℝ) * Real.sqrt ((ldl n W).2 k : ℝ)) := by ring
    _ = _ := by rw [this]; ring

theorem factor_bounds {n : ℕ} (W : Matrix (Fin n) (Fin n) ℚ) (hs : Wᵀ = W) (hp : PSDq W)
    (hd : ∀ i, W i i = 1) (b : ℕ) (i k : Fin n) :
    |(factor n W b i k : ℝ) - realFactor W i k| ≤ 1 / 2 ^ b ∧ |(factor n W b i k : ℝ)| ≤ 1 := by
  obtain ⟨hD, -⟩ := ldl_spec n W hs hp
  have h := factor_entry b ((ldl n W).1 i k) ((ldl n W).2 k) (hD k)
  have hfe : factor n W b i k = (if (ldl n W).1 i k < 0 then -1 else 1) *
      sqrtLow b ((ldl n W).1 i k ^ 2 * (ldl n W).2 k) := rfl
  rw [hfe]
  refine ⟨h.1, le_trans h.2 ?_⟩
  have hg := realFactor_gram W hs hp i i
  rw [hd i] at hg
  push_cast at hg
  have hle : realFactor W i k * realFactor W i k ≤ 1 := by
    rw [← hg]
    exact Finset.single_le_sum (f := fun k => realFactor W i k * realFactor W i k)
      (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
  have : |realFactor W i k| ^ 2 ≤ 1 := by rw [sq_abs, sq]; exact hle
  have h0 := abs_nonneg (realFactor W i k)
  change |realFactor W i k| ≤ 1
  nlinarith

end RecGaussColoring.Main.T15A


namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15

/-- The greedy matching selector. -/
noncomputable def gsel (I : Graph3) : MatchingSelector I := fun S =>
  ((greedyMatching (adjOf (encGraph I) I.n) (fun i => decide (i ∈ S))).map
    (fun e => s(e.1, e.2))).toFinset

instance disjSymm {n : ℕ} : Std.Symm (disj (n := n)) := ⟨by
  intro e f h; unfold disj at *; obtain ⟨a, b, c, d⟩ := h
  exact ⟨fun h => a h.symm, fun h => c h.symm, fun h => b h.symm, fun h => d h.symm⟩⟩

theorem sym2_mem_of {α : Type} [DecidableEq α] (p : α × α) (v : α) (h : p.1 = v ∨ p.2 = v) :
    v ∈ s(p.1, p.2).toFinset := by
  rw [Sym2.mem_toFinset, Sym2.mem_iff]
  rcases h with h | h
  · left; exact h.symm
  · right; exact h.symm

theorem gsel_matching (I : Graph3) (S : Finset (Fin I.n)) : IsMatchingOn I S (gsel I S) := by
  obtain ⟨hinv, hpw⟩ := greedy_inv (adjOf (encGraph I) I.n) (fun i => decide (i ∈ S))
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [gsel, List.mem_toFinset, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨_, h1, h2, h3⟩ := hinv p hp
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.mem_edgeSet]
      exact (edge_enc I _ _).1 h3
    · intro i hi
      rw [Sym2.mem_iff] at hi
      simp only [decide_eq_true_eq] at h1 h2
      rcases hi with rfl | rfl
      · exact h1
      · exact h2
  · intro e he f hf hef
    simp only [gsel, List.mem_toFinset, List.mem_map] at he hf
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨p', hp', rfl⟩ := hf
    have hne : p ≠ p' := fun h => hef (by rw [h])
    have hd := hpw.forall hp hp' hne
    obtain ⟨a, b, c, d⟩ := hd
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact a h
    · exact b h
    · exact c h
    · exact d h

theorem gsel_valid (I : Graph3) : ValidSelector I (gsel I) := by
  intro S
  refine ⟨gsel_matching I S, ?_⟩
  intro M' hM' hsub
  apply Finset.Subset.antisymm _ hsub
  intro x hx
  obtain ⟨hedge, hS⟩ := hM'.1 x hx
  induction x using Sym2.ind with
  | _ i j =>
  rw [SimpleGraph.mem_edgeSet] at hedge
  have hi : i ∈ S := hS i (Sym2.mem_mk_left i j)
  have hj : j ∈ S := hS j (Sym2.mem_mk_right i j)
  rcases greedy_maximal (adjOf (encGraph I) I.n) (fun i => decide (i ∈ S)) i j hedge.ne
    (by simpa using hi) (by simpa using hj) ((edge_enc I i j).2 hedge) with h | h
  · rw [isMatched_iff] at h
    obtain ⟨p, hp, hpv⟩ := h
    have hpm : s(p.1, p.2) ∈ gsel I S := by
      simp only [gsel, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩
    by_cases heq : s(p.1, p.2) = s(i, j)
    · rw [← heq]; exact hpm
    · exfalso
      have hdis := hM'.2 _ (hsub hpm) _ hx heq
      rw [Finset.disjoint_left] at hdis
      exact hdis (sym2_mem_of p i hpv) (by simp)
  · rw [isMatched_iff] at h
    obtain ⟨p, hp, hpv⟩ := h
    have hpm : s(p.1, p.2) ∈ gsel I S := by
      simp only [gsel, List.mem_toFinset, List.mem_map]; exact ⟨p, hp, rfl⟩
    by_cases heq : s(p.1, p.2) = s(i, j)
    · rw [← heq]; exact hpm
    · exfalso
      have hdis := hM'.2 _ (hsub hpm) _ hx heq
      rw [Finset.disjoint_left] at hdis
      exact hdis (sym2_mem_of p j hpv) (by simp)

theorem gsel_matched (I : Graph3) (S : Finset (Fin I.n)) (i : Fin I.n) :
    i ∈ matchedVertices (gsel I S) ↔
      isMatched (greedyMatching (adjOf (encGraph I) I.n) (fun i => decide (i ∈ S))) i = true := by
  rw [isMatched_iff]
  simp only [matchedVertices, gsel, Finset.mem_biUnion, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨e, ⟨p, hp, rfl⟩, hi⟩
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hi
    exact ⟨p, hp, by rcases hi with h | h <;> simp [h]⟩
  · rintro ⟨p, hp, hi⟩
    refine ⟨s(p.1, p.2), ⟨p, hp, rfl⟩, ?_⟩
    rw [Sym2.mem_toFinset, Sym2.mem_iff]
    rcases hi with h | h
    · left; exact h.symm
    · right; exact h.symm

theorem card_kmsOutput_gsel (I : Graph3) (S : Finset (Fin I.n)) :
    (kmsOutput I (gsel I) S).card =
      setCard (kmsRound (adjOf (encGraph I) I.n) (fun i => decide (i ∈ S))) := by
  unfold kmsOutput setCard kmsRound
  congr 1
  ext i
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', gsel_matched]
  simp

end RecGaussColoring.Main.T15A


namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15
open MeasureTheory ProbabilityTheory
open STOC2027BoolCSP.Approximation

theorem seedLaw_univ (b : ℕ) (out : (Fin b → Bool) → ℚ) : seedLaw b out Set.univ = 1 := by
  unfold seedLaw
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  exact ENNReal.mul_inv_cancel (by positivity) (by simp)

instance seedLaw_prob (b : ℕ) (out : (Fin b → Bool) → ℚ) : IsProbabilityMeasure (seedLaw b out) :=
  ⟨seedLaw_univ b out⟩

theorem dirac_pi_apply {n : ℕ} (x : Fin n → ℝ) (s : Fin n → Set ℝ) (hs : ∀ i, MeasurableSet (s i)) :
    Measure.dirac x (Set.univ.pi s) = ∏ k, Measure.dirac (x k) (s k) := by
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp only [fun k => Measure.dirac_apply' (x k) (hs k)]
  by_cases h : ∀ k, x k ∈ s k
  · rw [Set.indicator_of_mem (by simpa [Set.mem_univ_pi] using h)]
    rw [Finset.prod_eq_one]; · rfl
    intro k _; rw [Set.indicator_of_mem (h k)]; rfl
  · push Not at h
    obtain ⟨k, hk⟩ := h
    rw [Set.indicator_of_notMem (by simp [Set.mem_univ_pi]; exact ⟨k, hk⟩)]
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)]

theorem pi_seedLaw_eq (n b : ℕ) (out : (Fin b → Bool) → ℚ) :
    Measure.pi (fun _ : Fin n => seedLaw b out) =
      ∑ σ : Fin n → Fin b → Bool, ((2 ^ b : ENNReal)⁻¹) ^ n •
        Measure.dirac (fun k => ((out (σ k) : ℚ) : ℝ)) := by
  refine (Measure.pi_eq ?_)
  intro s hs
  rw [Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, dirac_pi_apply _ s hs]
  unfold seedLaw
  simp only [Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

open Classical in
theorem pi_seedLaw_real (n b : ℕ) (out : (Fin b → Bool) → ℚ) (A : Set (Fin n → ℝ))
    (hA : MeasurableSet A) :
    (Measure.pi (fun _ : Fin n => seedLaw b out)).real A =
      ((Finset.univ.filter fun σ : Fin n → Fin b → Bool =>
          (fun k => ((out (σ k) : ℚ) : ℝ)) ∈ A).card : ℝ) / (2 ^ b) ^ n := by
  classical
  rw [measureReal_def, pi_seedLaw_eq, Measure.coe_finsetSum, Finset.sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
  rw [ENNReal.toReal_sum (fun σ _ => by
    apply ENNReal.mul_ne_top (by simp) (by unfold Set.indicator; split_ifs <;> simp))]
  rw [div_eq_mul_inv, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  rw [ENNReal.toReal_mul]
  by_cases h : (fun k => ((out (σ k) : ℚ) : ℝ)) ∈ A
  · rw [Set.indicator_of_mem h, if_pos h]; simp
  · rw [Set.indicator_of_notMem h, if_neg h]; simp

/-! ## Blocks of `b` bits -/

def blk0 (n b : ℕ) (s : Fin (n * b) → Bool) : Fin n → Fin b → Bool :=
  fun k j => s ⟨k * b + j, blk_lt k.isLt j.isLt⟩

theorem blk0_bij (n b : ℕ) : Function.Bijective (blk0 n b) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · intro s s' h
    funext i
    have hi := i.isLt
    have hT : 0 < b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · subst h0; simp at hi
      · exact h0
    have hr : i.val / b < n := (Nat.div_lt_iff_lt_mul hT).2 hi
    have hk : i.val % b < b := Nat.mod_lt _ hT
    have := congrFun (congrFun h ⟨i.val / b, hr⟩) ⟨i.val % b, hk⟩
    simp only [blk0] at this
    have he : i = ⟨i.val / b * b + i.val % b, blk_lt hr hk⟩ := by
      ext; simp [Nat.div_add_mod']
    rw [he]; exact this
  · simp [pow_mul]
    rw [← pow_mul, ← pow_mul, mul_comm]

theorem gaussVec_blk0 (n b : ℕ) (s : Fin (n * b) → Bool) (k : Fin n) :
    gaussVec n b (CongruencyTU.extendCoins s) 0 k = Sampler.sampleOut b (blk0 n b s k) := by
  unfold gaussVec blk0
  congr 1
  funext j
  have hlt : k.val * b + j.val < n * b := blk_lt k.isLt j.isLt
  simp [CongruencyTU.extendCoins, hlt]

open Classical in
/-- Coin-fraction of an event about the `n` samples = its probability under the product sampler law. -/
theorem coin_fraction (n b : ℕ) (A : Set (Fin n → ℝ)) (hA : MeasurableSet A) :
    ((Finset.univ.filter fun s : Fin (n * b) → Bool =>
        (fun k => ((gaussVec n b (CongruencyTU.extendCoins s) 0 k : ℚ) : ℝ)) ∈ A).card : ℝ) /
      2 ^ (n * b) =
    (Measure.pi (fun _ : Fin n => seedLaw b (Sampler.sampleOut b))).real A := by
  classical
  rw [pi_seedLaw_real n b _ A hA, ← pow_mul, mul_comm b n]
  congr 1
  have : (Finset.univ.filter fun s : Fin (n * b) → Bool =>
        (fun k => ((gaussVec n b (CongruencyTU.extendCoins s) 0 k : ℚ) : ℝ)) ∈ A) =
      (Finset.univ.filter fun s : Fin (n * b) → Bool =>
        (fun k => ((Sampler.sampleOut b (blk0 n b s k) : ℚ) : ℝ)) ∈ A) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, gaussVec_blk0]
  rw [this]
  exact_mod_cast Finset.card_equiv (Equiv.ofBijective _ (blk0_bij n b)) (fun s => by simp)

/-! ## Gaussian facts -/

theorem gauss_Icc_le (u v : ℝ) (huv : u ≤ v) : (gaussianReal 0 1).real (Set.Icc u v) ≤ v - u := by
  rw [measureReal_def]
  apply ENNReal.toReal_le_of_le_ofReal (by linarith)
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Set.Icc u v, gaussianPDF 0 1 x ≤ ∫⁻ x in Set.Icc u v, 1 := by
        apply lintegral_mono
        intro x
        rw [gaussianPDF_def]
        simp only
        rw [ENNReal.ofReal_le_one, gaussianPDFReal_def]
        simp only [NNReal.coe_one, mul_one, sub_zero]
        have h1 : 1 ≤ Real.sqrt (2 * Real.pi) := by
          rw [Real.one_le_sqrt]; nlinarith [Real.pi_gt_three]
        have h2 : Real.exp (-x ^ 2 / 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; have := sq_nonneg x; linarith
        have h3 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
        have h4 : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) ≤ 1 * 1 :=
              mul_le_mul h3 h2 (Real.exp_pos _).le zero_le_one
          _ = 1 := by ring
    _ = ENNReal.ofReal (v - u) := by
        rw [lintegral_one, Measure.restrict_apply_univ, Real.volume_Icc]

theorem gauss_abs_integrable : Integrable (fun x : ℝ => |x|) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl |>.abs

theorem gauss_abs_le_one : ∫ x, |x| ∂(gaussianReal 0 1) ≤ 1 := by
  have h2 : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have hsq : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := h2.integrable_sq
  have hvar := variance_eq_sub h2
  have hm : ∫ x, id x ∂(gaussianReal 0 1) = 0 := by simpa using integral_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_id_gaussianReal, hm] at hvar
  have hE : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have : ∫ x, (id ^ 2 : ℝ → ℝ) x ∂(gaussianReal 0 1) = 1 := by
      push_cast at hvar; linarith
    simpa using this
  calc ∫ x, |x| ∂(gaussianReal 0 1) ≤ ∫ x, (1 + x ^ 2) / 2 ∂(gaussianReal 0 1) := by
        apply integral_mono gauss_abs_integrable ((integrable_const 1).add hsq |>.div_const 2)
        intro x
        have := sq_nonneg (|x| - 1)
        have h := sq_abs x
        show |x| ≤ (1 + x ^ 2) / 2
        nlinarith
    _ = 1 := by
        rw [integral_div, integral_add (integrable_const 1) hsq, hE]; simp

end RecGaussColoring.Main.T15A


open scoped RealInnerProductSpace

namespace RecGaussColoring.Main.T15A
open RecGaussColoring.Main RecGaussColoring.Main.T15 Matrix MeasureTheory ProbabilityTheory WithLp
open STOC2027BoolCSP.Approximation

theorem map_inner_unit' {d : ℕ} (w : Space d) (hw : ‖w‖ = 1) :
    (stdGaussian (Space d)).map (fun g => ⟪g, w⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (Space d)) ((innerSL ℝ w))
  have hf : (⇑(innerSL ℝ w) : Space d → ℝ) = fun g => ⟪g, w⟫ := by
    funext g; simp [innerSL_apply_apply, real_inner_comm]
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hw, hf] at h
  rw [h]
  simp

theorem meas_boolvec {X : Type*} [MeasurableSpace X] {n : ℕ} (f : Fin n → X → ℝ)
    (hf : ∀ i, Measurable (f i)) (a : ℝ) (P : (Fin n → Bool) → Prop) :
    MeasurableSet {x | P (fun i => decide (a ≤ f i x))} := by
  have hΦ : Measurable (fun x => fun i => decide (a ≤ f i x)) := by
    apply measurable_pi_lambda; intro i; apply measurable_to_bool
    have : (fun x => decide (a ≤ f i x)) ⁻¹' {true} = {x | a ≤ f i x} := by ext; simp
    rw [this]; exact measurableSet_le measurable_const (hf i)
  exact hΦ (Set.toFinite {σ | P σ}).measurableSet

theorem num_bound (n : ℕ) (hn : 1 ≤ n) :
    20 * Real.sqrt (sampBits n) * (2:ℝ) ^ (-(sampBits n : ℤ)) + 1 / 2 ^ (sampBits n) ≤
      1 / (n:ℝ) ^ 11 := by
  set s := Nat.size n with hsdef
  have hns : n < 2 ^ s := Nat.lt_size_self n
  have hs1 : s < 2 ^ s := Nat.lt_two_pow_self
  set X : ℝ := 2 ^ s with hXdef
  have hX : (n:ℝ) ≤ X := by rw [hXdef]; exact_mod_cast hns.le
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hX1 : (1:ℝ) ≤ X := le_trans hn1 hX
  have hsX : (s:ℝ) + 1 ≤ X := by rw [hXdef]; exact_mod_cast hs1
  have hb : (sampBits n : ℝ) = 12 * s + 12 := by unfold sampBits; push_cast; ring
  have hbX : (sampBits n : ℝ) ≤ 12 * X := by rw [hb]; linarith
  have h2b : (2:ℝ) ^ (sampBits n) = 4096 * X ^ 12 := by
    rw [hXdef, ← pow_mul]; unfold sampBits
    rw [← hsdef, show 12 * s + 12 = s * 12 + 12 by ring, pow_add]; norm_num; ring
  have hb0 : (0:ℝ) ≤ sampBits n := by positivity
  have hb1 : (1:ℝ) ≤ sampBits n := by
    rw [hb]; have : (0:ℝ) ≤ s := by positivity
    linarith
  have hsq : Real.sqrt (sampBits n) ≤ sampBits n := by
    calc Real.sqrt (sampBits n) ≤ Real.sqrt ((sampBits n : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = sampBits n := Real.sqrt_sq hb0
  rw [_root_.zpow_neg, zpow_natCast, h2b]
  have hP : (0:ℝ) < 4096 * X ^ 12 := by positivity
  have hX11 : (0:ℝ) < X ^ 11 := by positivity
  calc 20 * Real.sqrt (sampBits n) * (4096 * X ^ 12)⁻¹ + 1 / (4096 * X ^ 12)
        = (20 * Real.sqrt (sampBits n) + 1) / (4096 * X ^ 12) := by field_simp
    _ ≤ (241 * X) / (4096 * X ^ 12) := by
        apply div_le_div_of_nonneg_right _ hP.le; nlinarith
    _ = 241 / (4096 * X ^ 11) := by field_simp
    _ ≤ 1 / X ^ 11 := by rw [div_le_div_iff₀ (by positivity) hX11]; nlinarith
    _ ≤ 1 / (n:ℝ) ^ 11 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by linarith) hX 11)


/-- The success event of one trial, as a function of the (real) samples. -/
def goodAlgP {n : ℕ} (adj : Fin n → Fin n → Bool) (Mt : Matrix (Fin n) (Fin n) ℚ) (tq : ℚ) (A16 : ℝ)
    (y : Fin n → ℝ) : Prop :=
  A16 ≤ (setCard (kmsRound adj (fun i => decide ((tq : ℝ) ≤ ∑ k, (Mt i k : ℝ) * y k))) : ℝ)

theorem lin_meas {n : ℕ} (Mt : Matrix (Fin n) (Fin n) ℚ) (i : Fin n) :
    Measurable (fun y : Fin n → ℝ => ∑ k, (Mt i k : ℝ) * y k) := by
  fun_prop

theorem goodAlgP_meas {n : ℕ} (adj : Fin n → Fin n → Bool) (Mt : Matrix (Fin n) (Fin n) ℚ) (tq : ℚ)
    (A16 : ℝ) : MeasurableSet {y | goodAlgP adj Mt tq A16 y} := by
  have := meas_boolvec (fun i (y : Fin n → ℝ) => ∑ k, (Mt i k : ℝ) * y k) (fun i => lin_meas Mt i)
    (tq : ℝ) (fun σ => A16 ≤ (setCard (kmsRound adj σ) : ℝ))
  exact this

theorem frac_eq {n : ℕ} (adj : Fin n → Fin n → Bool) (Mt : Matrix (Fin n) (Fin n) ℚ) (tq : ℚ)
    (A16 : ℝ) (b : ℕ) :
    ((Finset.univ.filter fun s : Fin (n * b) → Bool =>
        A16 ≤ (setCard (trialSet adj Mt tq b (CongruencyTU.extendCoins s) 0) : ℝ)).card : ℝ)
      / 2 ^ (n * b) =
    (Measure.pi (fun _ : Fin n => seedLaw b (Sampler.sampleOut b))).real
      {y | goodAlgP adj Mt tq A16 y} := by
  classical
  rw [← coin_fraction n b _ (goodAlgP_meas adj Mt tq A16)]
  congr 2
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro s _
  simp only [Set.mem_setOf_eq, goodAlgP]
  unfold trialSet
  have hfun : (fun i => decide (tq ≤ ∑ k, Mt i k * gaussVec n b (CongruencyTU.extendCoins s) 0 k)) =
      (fun i => decide ((tq : ℝ) ≤ ∑ k, (Mt i k : ℝ) *
        ((gaussVec n b (CongruencyTU.extendCoins s) 0 k : ℚ) : ℝ))) := by
    funext i
    apply decide_eq_decide.mpr
    rw [← Rat.cast_le (K := ℝ)]; push_cast; rfl
  simp only [hfun]


set_option maxHeartbeats 2000000 in
theorem trial_success_pf (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), SparseDomain (sparseExponent c) n₀ I →
    ∀ W : Matrix (Fin I.n) (Fin I.n) ℚ, Wᵀ = W → (∀ x : Fin I.n → ℚ, 0 ≤ x ⬝ᵥ W *ᵥ x) →
      (∀ i, W i i = 1) → (∀ i j, I.G.Adj i j → |((W i j : ℚ) : ℝ) + 1/2| ≤ 1 / (I.n : ℝ)^2) →
      ∀ (tq : ℚ) (t : ℝ), 0 < t → PhiTail t = (I.n : ℝ)^(-1/(5+3*c)) →
        |((tq : ℚ) : ℝ) - t| ≤ 1 / (I.n : ℝ)^3 →
        (1/32 : ℝ) * (I.n : ℝ)^(-1/(5+3*c)) ≤
          ((Finset.univ.filter fun s : Fin (trialCoins I.n) → Bool =>
              (1/16 : ℝ) * (I.n : ℝ)^((4+3*c)/(5+3*c)) ≤
                (setCard (trialSet (adjOf (encGraph I) I.n) (factor I.n W (sampBits I.n)) tq
                  (sampBits I.n) (CongruencyTU.extendCoins s) 0) : ℝ)).card : ℝ)
            / 2 ^ (trialCoins I.n) := by
  classical
  obtain ⟨n₁, hkms⟩ := kms_expectation_approx c hc hcD
  refine ⟨max n₁ 160, ?_⟩
  intro I hI W hWs hWp hWd hWe tq t ht hPhi htq
  obtain ⟨h3c, hdeg, hn0⟩ := hI
  have hn1 : n₁ ≤ I.n := le_trans (le_max_left _ _) hn0
  have hn : 160 ≤ I.n := le_trans (le_max_right _ _) hn0
  have hnr : (160:ℝ) ≤ I.n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < I.n := by linarith
  have hb2 : 2 ≤ sampBits I.n := by unfold sampBits; omega
  -- exponents
  have hAπ : (I.n : ℝ) ^ ((4+3*c)/(5+3*c)) = I.n * (I.n : ℝ) ^ (-1/(5+3*c)) := by
    have he : (4+3*c)/(5+3*c) = 1 + (-1/(5+3*c)) := by field_simp; ring
    rw [he, Real.rpow_add hnpos, Real.rpow_one]
  have hπ1 : 1 / (I.n : ℝ) ≤ (I.n : ℝ) ^ (-1 / (5 + 3 * c)) := by
    rw [one_div, ← Real.rpow_neg_one]
    apply Real.rpow_le_rpow_of_exponent_le (by linarith)
    rw [le_div_iff₀ (by positivity)]; nlinarith
  set π_ := (I.n : ℝ) ^ (-1 / (5 + 3 * c)) with hπdef
  set A16 := (1/16 : ℝ) * (I.n : ℝ) ^ ((4+3*c)/(5+3*c)) with hA16
  have hA16' : A16 = (1/16) * I.n * π_ := by rw [hA16, hAπ]; ring
  set Mt := factor I.n W (sampBits I.n) with hMt
  set M := realFactor W with hM
  set adj := adjOf (encGraph I) I.n with hadj
  -- the unit vectors
  set v : Fin I.n → Space I.n := fun i => toLp 2 (fun k => M i k) with hv
  have hinner : ∀ i j, ⟪v i, v j⟫ = (W i j : ℝ) := by
    intro i j
    simp only [hv, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial]
    rw [← realFactor_gram W hWs hWp i j]
    apply Finset.sum_congr rfl; intro k _; ring
  have hnorm : ∀ i, ‖v i‖ = 1 := by
    intro i
    have h1 := hinner i i
    rw [hWd i, real_inner_self_eq_norm_sq] at h1
    push_cast at h1
    have h0 := norm_nonneg (v i)
    nlinarith
  have hedge : ∀ i j, I.G.Adj i j → |⟪v i, v j⟫ + 1/2| ≤ 1 / (I.n : ℝ)^2 := by
    intro i j h; rw [hinner]; exact hWe i j h
  have hE := hkms I hn1 h3c hdeg I.n v hnorm hedge t ht hPhi (gsel I) (gsel_valid I)
  -- measurability of events about the selected set
  have hselEq : ∀ g, selected v t g = Finset.univ.filter (fun i => decide (t ≤ ⟪g, v i⟫) = true) := by
    intro g; ext i; simp [selected]
  have hsel_meas : ∀ P : Finset (Fin I.n) → Prop, MeasurableSet {g : Space I.n | P (selected v t g)} := by
    intro P
    have hset : {g : Space I.n | P (selected v t g)} =
        {g | (fun σ : Fin I.n → Bool => P (Finset.univ.filter fun i => σ i = true))
          (fun i => decide (t ≤ ⟪g, v i⟫))} := by
      ext g; simp only [Set.mem_setOf_eq, hselEq]
    rw [hset]
    exact meas_boolvec (fun i g => ⟪g, v i⟫) (fun i => by fun_prop) t
      (fun σ : Fin I.n → Bool => P (Finset.univ.filter fun i => σ i = true))
  -- Markov: probability of a good exact selection
  set goodS : Finset (Fin I.n) → Prop := fun S => A16 ≤ ((kmsOutput I (gsel I) S).card : ℝ) with hgoodS
  set Pg := gaussProb {g : Space I.n | goodS (selected v t g)} with hPg
  have hPg : π_ / 16 ≤ Pg := by
    have hsum1 : ∑ S : Finset (Fin I.n), gaussProb {g | selected v t g = S} = 1 := by
      unfold gaussProb
      rw [show (∑ S : Finset (Fin I.n), (stdGaussian (Space I.n)).real {g | selected v t g = S}) =
          ∑ S ∈ Finset.univ, (stdGaussian (Space I.n)).real (selected v t ⁻¹' {S}) from rfl,
        sum_measureReal_preimage_singleton _ (fun S _ => hsel_meas (fun T => T = S))]
      simp
    have hsumg : ∑ S ∈ Finset.univ.filter goodS, gaussProb {g | selected v t g = S} = Pg := by
      unfold gaussProb
      rw [show (∑ S ∈ Finset.univ.filter goodS, (stdGaussian (Space I.n)).real {g | selected v t g = S}) =
          ∑ S ∈ Finset.univ.filter goodS, (stdGaussian (Space I.n)).real (selected v t ⁻¹' {S}) from rfl,
        sum_measureReal_preimage_singleton _ (fun S _ => hsel_meas (fun T => T = S))]
      rw [hPg]; unfold gaussProb; congr 1; ext g; simp
    have hp0 : ∀ S, 0 ≤ gaussProb {g : Space I.n | selected v t g = S} := fun S => measureReal_nonneg
    have hbound : ∀ S : Finset (Fin I.n), gaussProb {g | selected v t g = S} *
        ((kmsOutput I (gsel I) S).card : ℝ) ≤
        gaussProb {g | selected v t g = S} * A16 +
          (if goodS S then gaussProb {g | selected v t g = S} * I.n else 0) := by
      intro S
      have hcard : ((kmsOutput I (gsel I) S).card : ℝ) ≤ I.n := by
        have := Finset.card_le_univ (kmsOutput I (gsel I) S)
        simp only [Fintype.card_fin] at this; exact_mod_cast this
      have hA0 : 0 ≤ A16 := by rw [hA16]; positivity
      split_ifs with hg
      · have := hp0 S; nlinarith
      · simp only [hgoodS, not_le] at hg
        have := hp0 S; nlinarith
    have hsumle := Finset.sum_le_sum (fun S (_ : S ∈ Finset.univ) => hbound S)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum1, ← Finset.sum_filter, ← Finset.sum_mul,
      hsumg] at hsumle
    have hE' : (1/8 : ℝ) * (I.n : ℝ) ^ ((4+3*c)/(5+3*c)) ≤
        ∑ S : Finset (Fin I.n), gaussProb {g | selected v t g = S} *
          ((kmsOutput I (gsel I) S).card : ℝ) := hE
    rw [hAπ] at hE'
    rw [hA16'] at hsumle
    have : (1/8 : ℝ) * (I.n * π_) ≤ 1 * ((1/16) * I.n * π_) + Pg * I.n := le_trans hE' hsumle
    nlinarith
  -- the coupling
  obtain ⟨πm, hprob, hfst, hsnd, hint, hbd, hN⟩ := lemma_7_3_sampler_coupling (sampBits I.n) hb2
  obtain ⟨hpi1, hpi2, hj⟩ := hN I.n
  haveI := hprob
  set μ := Measure.pi (fun _ : Fin I.n => πm) with hμ
  set Ψ : (Fin I.n → ℝ × ℝ) → Space I.n := fun ω => toLp 2 (fun j => (ω j).1) with hΨ
  have hξm : Measurable (fun (ω : Fin I.n → ℝ × ℝ) (j : Fin I.n) => (ω j).1) := by fun_prop
  have hΞm : Measurable (fun (ω : Fin I.n → ℝ × ℝ) (j : Fin I.n) => (ω j).2) := by fun_prop
  have hΨm : Measurable Ψ := Measurable.comp (measurable_toLp 2 (Fin I.n → ℝ)) hξm
  have hΨmap : μ.map Ψ = stdGaussian (Space I.n) := by
    have : Ψ = (toLp 2) ∘ (fun ω j => (ω j).1) := rfl
    rw [this, ← Measure.map_map (measurable_toLp 2 (Fin I.n → ℝ)) hξm, hpi1, map_pi_eq_stdGaussian]
  have htrans : ∀ E : Set (Space I.n), MeasurableSet E → μ.real (Ψ ⁻¹' E) = gaussProb E := by
    intro E hEm
    rw [← map_measureReal_apply hΨm hEm, hΨmap]; rfl
  -- the algorithm's event
  have hBalg := goodAlgP_meas adj Mt tq A16
  have hfrac : ((Finset.univ.filter fun s : Fin (trialCoins I.n) → Bool =>
              (1/16 : ℝ) * (I.n : ℝ)^((4+3*c)/(5+3*c)) ≤
                (setCard (trialSet (adjOf (encGraph I) I.n) (factor I.n W (sampBits I.n)) tq
                  (sampBits I.n) (CongruencyTU.extendCoins s) 0) : ℝ)).card : ℝ)
            / 2 ^ (trialCoins I.n) =
      μ.real ((fun ω j => (ω j).2) ⁻¹' {y | goodAlgP adj Mt tq A16 y}) := by
    rw [← map_measureReal_apply hΞm hBalg, hpi2]
    exact frac_eq adj Mt tq A16 (sampBits I.n)
  -- mismatch events
  set γ : ℝ := 1 / (I.n : ℝ) ^ 3 with hγ
  have hγpos : 0 < γ := by positivity
  set δ : ℝ := 1 / 2 ^ (sampBits I.n) with hδ
  set ε : ℝ := 20 * Real.sqrt (sampBits I.n) * (2:ℝ) ^ (-(sampBits I.n : ℤ)) with hε
  set F : (Fin I.n → ℝ × ℝ) → ℝ := fun ω => ∑ k, (|(ω k).1 - (ω k).2| + δ * |(ω k).1|) with hF
  set B1 : Fin I.n → Set (Fin I.n → ℝ × ℝ) := fun i => {ω | |⟪Ψ ω, v i⟫ - t| ≤ 2 * γ} with hB1
  set B2 : Set (Fin I.n → ℝ × ℝ) := {ω | γ ≤ F ω} with hB2
  have hZ : ∀ ω i, ⟪Ψ ω, v i⟫ = ∑ k, M i k * (ω k).1 := by
    intro ω i; simp only [hΨ, hv, EuclideanSpace.inner_toLp_toLp, dotProduct, star_trivial]
  have hfb := fun i k => factor_bounds W hWs hWp hWd (sampBits I.n) i k
  have hdiff : ∀ ω i, |∑ k, (Mt i k : ℝ) * (ω k).2 - ∑ k, M i k * (ω k).1| ≤ F ω := by
    intro ω i
    rw [← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    obtain ⟨h1, h2⟩ := hfb i k
    have e : (Mt i k : ℝ) * (ω k).2 - M i k * (ω k).1 =
        (Mt i k : ℝ) * ((ω k).2 - (ω k).1) + ((Mt i k : ℝ) - M i k) * (ω k).1 := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_mul, abs_sub_comm ((ω k).2)]
    have := abs_nonneg ((ω k).1 - (ω k).2)
    have := abs_nonneg ((ω k).1)
    have h1' : |(Mt i k : ℝ) - M i k| ≤ δ := h1
    nlinarith
  have hincl : Ψ ⁻¹' {g | goodS (selected v t g)} ⊆
      ((fun ω j => (ω j).2) ⁻¹' {y | goodAlgP adj Mt tq A16 y}) ∪ ((⋃ i, B1 i) ∪ B2) := by
    intro ω hω
    by_cases hm : ω ∈ (⋃ i, B1 i) ∪ B2
    · right; exact hm
    left
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, hB1, hB2, Set.mem_setOf_eq,
      not_le] at hm
    obtain ⟨hm1, hm2⟩ := hm
    have hiff : ∀ i, (t ≤ ⟪Ψ ω, v i⟫ ↔ (tq : ℝ) ≤ ∑ k, (Mt i k : ℝ) * (ω k).2) := by
      intro i
      have h1 := hm1 i
      have h2 := hdiff ω i
      rw [← hZ] at h2
      have htq' : |(tq : ℝ) - t| ≤ γ := htq
      rw [abs_le] at htq'
      have h2' := abs_le.mp (le_trans h2 hm2.le)
      rcases le_or_gt t ⟪Ψ ω, v i⟫ with h | h
      · have : t + 2 * γ < ⟪Ψ ω, v i⟫ := by
          rw [abs_of_nonneg (by linarith)] at h1; linarith
        constructor <;> intro _ <;> linarith
      · have : ⟪Ψ ω, v i⟫ < t - 2 * γ := by
          rw [abs_of_neg (by linarith)] at h1; linarith
        constructor
        · intro h'; linarith
        · intro h'; linarith
    have hS : selected v t (Ψ ω) =
        Finset.univ.filter (fun i => (tq : ℝ) ≤ ∑ k, (Mt i k : ℝ) * (ω k).2) := by
      ext i; simp [selected, hiff i]
    simp only [Set.mem_preimage, Set.mem_setOf_eq, hgoodS, hS, card_kmsOutput_gsel] at hω
    simp only [Set.mem_preimage, Set.mem_setOf_eq, goodAlgP]
    convert hω using 4
    funext i
    simp
  -- bounds on the mismatch events
  have hB1m : ∀ i, μ.real (B1 i) ≤ 4 * γ := by
    intro i
    have hset : B1 i = Ψ ⁻¹' ((fun g => ⟪g, v i⟫) ⁻¹' Set.Icc (t - 2 * γ) (t + 2 * γ)) := by
      ext ω; simp only [hB1, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hmeas : Measurable (fun g : Space I.n => ⟪g, v i⟫) := by fun_prop
    rw [hset, htrans _ (hmeas measurableSet_Icc)]
    unfold gaussProb
    rw [← map_measureReal_apply hmeas measurableSet_Icc, map_inner_unit' _ (hnorm i)]
    have := gauss_Icc_le (t - 2 * γ) (t + 2 * γ) (by linarith)
    linarith
  have hint1 : ∀ k : Fin I.n, Integrable (fun ω : Fin I.n → ℝ × ℝ => |(ω k).1 - (ω k).2|) μ :=
    fun k => integrable_comp_eval (μ := fun _ : Fin I.n => πm) (f := fun p : ℝ × ℝ => |p.1 - p.2|) hint
  have hfstI : Integrable (fun p : ℝ × ℝ => |p.1|) πm := by
    have : Integrable (fun x : ℝ => |x|) (πm.map Prod.fst) := by rw [hfst]; exact gauss_abs_integrable
    exact this.comp_measurable measurable_fst
  have hint2 : ∀ k : Fin I.n, Integrable (fun ω : Fin I.n → ℝ × ℝ => |(ω k).1|) μ :=
    fun k => integrable_comp_eval (μ := fun _ : Fin I.n => πm) (f := fun p : ℝ × ℝ => |p.1|) hfstI
  have hFint : Integrable F μ := by
    rw [hF]
    exact integrable_finset_sum _ (fun k _ => (hint1 k).add ((hint2 k).const_mul δ))
  have hE2 : ∀ k : Fin I.n, ∫ ω, |(ω k).1| ∂μ ≤ 1 := by
    intro k
    rw [integral_comp_eval (μ := fun _ : Fin I.n => πm) (f := fun p : ℝ × ℝ => |p.1|)
      hfstI.aestronglyMeasurable]
    have : ∫ p, |p.1| ∂πm = ∫ x, |x| ∂(πm.map Prod.fst) := by
      rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
    rw [this, hfst]; exact gauss_abs_le_one
  have hFbound : ∫ ω, F ω ∂μ ≤ I.n * (ε + δ) := by
    show ∫ ω, ∑ k, (|(ω k).1 - (ω k).2| + δ * |(ω k).1|) ∂μ ≤ _
    rw [integral_finset_sum (f := fun k (ω : Fin I.n → ℝ × ℝ) => |(ω k).1 - (ω k).2| + δ * |(ω k).1|)
      Finset.univ (fun k _ => (hint1 k).add ((hint2 k).const_mul δ))]
    have hδ0 : 0 ≤ δ := by positivity
    calc ∑ k, ∫ ω, (|(ω k).1 - (ω k).2| + δ * |(ω k).1|) ∂μ ≤ ∑ _k : Fin I.n, (ε + δ) := by
          apply Finset.sum_le_sum; intro k _
          rw [integral_add (hint1 k) ((hint2 k).const_mul δ), integral_const_mul]
          have := hj k
          have := hE2 k
          nlinarith
      _ = I.n * (ε + δ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB2m : μ.real B2 ≤ I.n * (ε + δ) / γ := by
    have hF0 : 0 ≤ᵐ[μ] F := Filter.Eventually.of_forall (fun ω => by
      simp only [hF, Pi.zero_apply]; positivity)
    have := mul_meas_ge_le_integral_of_nonneg hF0 hFint γ
    rw [le_div_iff₀ hγpos]
    have : γ * μ.real B2 ≤ ∫ ω, F ω ∂μ := this
    linarith
  have hnum := num_bound I.n (by omega)
  have hmis : μ.real ((⋃ i, B1 i) ∪ B2) ≤ π_ / 32 := by
    calc μ.real ((⋃ i, B1 i) ∪ B2) ≤ μ.real (⋃ i, B1 i) + μ.real B2 := measureReal_union_le _ _
      _ ≤ (∑ i, μ.real (B1 i)) + μ.real B2 := by
          gcongr; exact measureReal_iUnion_fintype_le _
      _ ≤ (∑ _i : Fin I.n, 4 * γ) + I.n * (ε + δ) / γ := by
          gcongr with i; · exact hB1m i
      _ ≤ π_ / 32 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hγ' : I.n * (ε + δ) / γ = (I.n : ℝ) ^ 4 * (ε + δ) := by
            rw [hγ]; field_simp
          rw [hγ']
          have h1 : (I.n : ℝ) ^ 4 * (ε + δ) ≤ (I.n : ℝ) ^ 4 * (1 / (I.n : ℝ) ^ 11) :=
            mul_le_mul_of_nonneg_left hnum (by positivity)
          have h2 : (I.n : ℝ) ^ 4 * (1 / (I.n : ℝ) ^ 11) ≤ 1 / (I.n : ℝ) ^ 2 := by
            rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
            have : (1:ℝ) ≤ (I.n : ℝ) ^ 5 := one_le_pow₀ (by linarith)
            nlinarith [pow_pos hnpos 6]
          have h3 : (I.n : ℝ) * (4 * γ) = 4 / (I.n : ℝ) ^ 2 := by rw [hγ]; field_simp
          rw [h3]
          have h4 : 5 / (I.n : ℝ) ^ 2 ≤ π_ / 32 := by
            have : 5 / (I.n : ℝ) ^ 2 ≤ (1 / (I.n:ℝ)) / 32 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              field_simp
              nlinarith
            linarith
          have : 4 / (I.n : ℝ) ^ 2 + 1 / (I.n : ℝ) ^ 2 = 5 / (I.n : ℝ) ^ 2 := by ring
          linarith
  -- conclusion
  rw [hfrac]
  have hPgμ : μ.real (Ψ ⁻¹' {g | goodS (selected v t g)}) = Pg :=
    htrans _ (hsel_meas goodS)
  have hle := measureReal_mono (μ := μ) hincl
  have hun := measureReal_union_le (μ := μ) ((fun ω j => (ω j).2) ⁻¹' {y | goodAlgP adj Mt tq A16 y})
    ((⋃ i, B1 i) ∪ B2)
  rw [hPgμ] at hle
  linarith

end RecGaussColoring.Main.T15A


open RecGaussColoring.Main RecGaussColoring.Main.T15 Matrix in
theorem solution (c : ℝ) (hc : 0 < c) (hcD : c < cDagger) :
  ∃ n₀ : ℕ, ∀ (I : Graph3), SparseDomain (sparseExponent c) n₀ I →
    ∀ W : Matrix (Fin I.n) (Fin I.n) ℚ, Wᵀ = W → (∀ x : Fin I.n → ℚ, 0 ≤ x ⬝ᵥ W *ᵥ x) →
      (∀ i, W i i = 1) → (∀ i j, I.G.Adj i j → |((W i j : ℚ) : ℝ) + 1/2| ≤ 1 / (I.n : ℝ)^2) →
      ∀ (tq : ℚ) (t : ℝ), 0 < t → PhiTail t = (I.n : ℝ)^(-1/(5+3*c)) →
        |((tq : ℚ) : ℝ) - t| ≤ 1 / (I.n : ℝ)^3 →
        (1/32 : ℝ) * (I.n : ℝ)^(-1/(5+3*c)) ≤
          ((Finset.univ.filter fun s : Fin (trialCoins I.n) → Bool =>
              (1/16 : ℝ) * (I.n : ℝ)^((4+3*c)/(5+3*c)) ≤
                (setCard (trialSet (adjOf (encGraph I) I.n) (factor I.n W (sampBits I.n)) tq
                  (sampBits I.n) (CongruencyTU.extendCoins s) 0) : ℝ)).card : ℝ)
            / 2 ^ (trialCoins I.n) :=
  RecGaussColoring.Main.T15A.trial_success_pf c hc hcD
