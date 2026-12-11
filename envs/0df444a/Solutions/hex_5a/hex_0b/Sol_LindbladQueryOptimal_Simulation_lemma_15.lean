-- Prove2me | solution 1 for LindbladQueryOptimal.Simulation.lemma_15
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T16:30:03.35237+00:00
-- url     : https://prove2.me/submissions/5be82106-c582-49ce-82a4-42484858f558

import Definitions.hex_1a.hex_b9.Def_LindbladQueryOptimal_Simulation_Histories

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace LindbladQueryOptimal.Simulation

attribute [local instance] Classical.propDecidable Classical.decEq

-- A word with too many jumps is zero by the time support of its entries.
private def letter {r : ℕ} {a e : Type} [Fintype a] [Fintype e]
    (B : Matrix e a ℂ) (δ : ℝ) (b : Bool) : Op (Valid r 1 (Sum e e)) :=
  if b then singleDeltaJ B B δ else singleDeltaR B δ

private theorem letter_time {r : ℕ} {a e : Type} [Fintype a] [Fintype e]
    (B : Matrix e a ℂ) (δ : ℝ) (b : Bool) (x y : Valid r 1 (Sum e e))
    (h : letter B δ b x y ≠ 0) : y.val.1.val + (if b then 1 else 0) ≤ x.val.1.val := by
  cases b
  · by_contra! hlt
    have hlt' : x.val.1 < y.val.1 := hlt
    exact h (by simp [letter, singleDeltaR, ne_of_lt hlt', not_lt_of_ge hlt'.le])
  · by_contra! hlt
    have hn : ¬y.val.1 < x.val.1 := by
      change ¬y.val.1.val < x.val.1.val
      simp only [if_true] at hlt
      omega
    exact h (by simp [letter, singleDeltaJ, addsJump, hn])

private theorem fold_time {r : ℕ} {a e : Type} [Fintype a] [Fintype e]
    (B : Matrix e a ℂ) (δ : ℝ) (D : ℕ → Op (Valid r 1 (Sum e e)))
    (ss : List (Bool × ℕ)) (hD : ∀ s ∈ ss, historyPreserving (D (s.2+1)))
    (A : Op (Valid r 1 (Sum e e))) (q : ℕ)
    (hA : ∀ x y, A x y ≠ 0 → y.val.1.val + q ≤ x.val.1.val) :
    ∀ x y, (ss.foldl (fun X s => D (s.2+1) * letter B δ s.1 * X) A) x y ≠ 0 →
      y.val.1.val + (q + (ss.map Prod.fst).count true) ≤ x.val.1.val := by
  induction ss generalizing A q with
  | nil => simpa using hA
  | cons s ss ih =>
    have hstep : ∀ (x y : Valid r 1 (Sum e e)), (D (s.2+1) * letter (r := r) B δ s.1 * A : Op (Valid r 1 (Sum e e))) x y ≠ 0 →
        y.val.1.val + (q + (if s.1 then 1 else 0)) ≤ x.val.1.val := by
      intro x y hxy
      rw [Matrix.mul_apply] at hxy
      obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxy
      have hDz := left_ne_zero_of_mul hz
      have hza := right_ne_zero_of_mul hz
      rw [Matrix.mul_apply] at hDz
      obtain ⟨w, -, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hDz
      have heq := (hD s (by simp)) x w (left_ne_zero_of_mul hw)
      have ht := letter_time B δ s.1 w z (right_ne_zero_of_mul hw)
      have hq := hA z y hza
      omega
    intro x y hxy
    have h := ih (fun t ht => hD t (by simp [ht])) _ _ hstep x y hxy
    cases hb : s.1 <;> simpa [hb, List.count_cons, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

private theorem word_eq_zero {r : ℕ} {a e : Type} [Fintype a] [Fintype e]
    (B : Matrix e a ℂ) (δ : ℝ) (D : ℕ → Op (Valid r 1 (Sum e e))) (σ : List Bool)
    (hD : ∀ i ≤ σ.length, historyPreserving (D i)) (hv : r < σ.count true) :
    singleWord B B δ σ D = 0 := by
  ext x y
  by_contra hxy
  change singleWord B B δ σ D x y ≠ 0 at hxy
  have hi : ∀ s ∈ σ.zipIdx, historyPreserving (D (s.2+1)) := by
    intro s hs
    apply hD
    have h := List.snd_lt_of_mem_zipIdx hs
    omega
  have h0 : ∀ x y, D 0 x y ≠ 0 → y.val.1.val + 0 ≤ x.val.1.val := by
    intro x y hxy
    rw [(hD 0 (Nat.zero_le _)) x y hxy |>.1]
    simp
  have h := fold_time B δ D _ hi _ _ h0 x y hxy
  simp only [List.zipIdx_map_fst, zero_add] at h
  omega

private theorem compare_bounds (δ : ℝ) (hδ : 0 ≤ δ) (r u v : ℕ) :
    δ^u * (Real.sqrt δ)^v * (Nat.choose (r+u-1) u : ℝ) *
      Real.sqrt (Nat.choose r v : ℝ) ≤
    δ^u * (Nat.choose (r+u) u : ℝ) * Real.sqrt (δ^v * (Nat.choose r v : ℝ)) := by
  have hsqrt : ∀ k : ℕ, Real.sqrt (δ ^ k) = (Real.sqrt δ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hδ k), ih, pow_succ]
  rw [Real.sqrt_mul (pow_nonneg hδ v), hsqrt]
  have hchoose : ((r+u-1).choose u : ℝ) ≤ ((r+u).choose u : ℝ) := by
    exact_mod_cast Nat.choose_le_choose u (Nat.sub_le (r+u) 1)
  calc
    _ = (δ^u * (Real.sqrt δ)^v * Real.sqrt (r.choose v : ℝ)) *
        ((r+u-1).choose u : ℝ) := by ring
    _ ≤ (δ^u * (Real.sqrt δ)^v * Real.sqrt (r.choose v : ℝ)) *
        ((r+u).choose u : ℝ) := by gcongr
    _ = _ := by ring

/-- The matrix of coordinate pullback along a finite map. -/
private def pull {α β : Type} (f : α → β) : Matrix α β ℂ :=
  fun i j => if f i = j then 1 else 0

private theorem pull_gram {α β : Type} [Fintype α] (f : α → β) :
    (pull f)ᴴ * pull f =
      Matrix.diagonal (fun j => ((Finset.univ.filter fun i => f i = j).card : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    simp [pull, ← Finset.sum_filter, Finset.filter_filter]
  · rw [Matrix.diagonal_apply_ne _ h]
    apply Finset.sum_eq_zero
    intro a _
    by_cases ha : f a = i
    · simp [pull, ha, h]
    · simp [pull, ha]

private theorem norm_pull_le {α β : Type} [Fintype α] [Fintype β]
    (f : α → β) (b : ℕ)
    (hb : ∀ j, (Finset.univ.filter fun i => f i = j).card ≤ b) :
    ‖pull f‖ ≤ Real.sqrt b := by
  have h : ‖(pull f)ᴴ * pull f‖ ≤ (b : ℝ) := by
    rw [pull_gram, Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ b)).2
    intro j
    simpa using (show ((Finset.univ.filter fun i => f i = j).card : ℝ) ≤ b by exact_mod_cast hb j)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← pow_two] at h
  exact (Real.le_sqrt (norm_nonneg _) (by positivity)).2 h

private theorem norm_pull_le_one {α β : Type} [Fintype α] [Fintype β]
    {f : α → β} (hf : Function.Injective f) : ‖pull f‖ ≤ 1 := by
  simpa using norm_pull_le f 1 (fun j => Finset.card_le_one.mpr fun x hx y hy =>
    hf ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))

-- The path products act independently on the direct sum over paths.
private def fiberDiagonal {p e : Type} (M : p → Op e) : Op (p × e) :=
  fun x y => if x.1 = y.1 then M x.1 x.2 y.2 else 0

private theorem norm_fiberDiagonal_le {p e : Type} [Fintype p] [Fintype e]
    (M : p → Op e) (b : ℝ) (hb : 0 ≤ b) (hM : ∀ i, ‖M i‖ ≤ b) :
    ‖fiberDiagonal M‖ ≤ b := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hb
  intro x
  let v (i : p) : EuclideanSpace ℂ e := WithLp.toLp 2 (fun j => x.ofLp (i,j))
  let y := (Matrix.toEuclideanCLM (n := p × e) (𝕜 := ℂ) (fiberDiagonal M)) x
  have hy (i : p) (j : e) :
      y.ofLp (i,j) = ((M i) *ᵥ (v i).ofLp) j := by
    simp [y, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      fiberDiagonal, v]
  have hx : ∑ i, ‖v i‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, v]
  have hy' : ‖y‖ ^ 2 = ∑ i, ‖(EuclideanSpace.equiv e ℂ).symm ((M i) *ᵥ (v i).ofLp)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, hy]
    rfl
  change ‖y‖ ≤ b * ‖x‖
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [hy', mul_pow, ← hx, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_pow]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mpr <|
    ((M i).l2_opNorm_mulVec (v i)).trans (mul_le_mul_of_nonneg_right (hM i) (norm_nonneg _))

private theorem pull_mul {α β γ : Type} [Fintype β] (f : α → β)
    (A : Matrix β γ ℂ) : pull f * A = A.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply, pull]

private theorem mul_pull_adj {α β γ : Type} [Fintype β] (f : γ → β)
    (A : Matrix α β ℂ) : A * (pull f)ᴴ = A.submatrix id f := by
  ext i j
  simp [Matrix.mul_apply, pull]

private theorem norm_submatrix_le {a b x y : Type} [Fintype a] [Fintype b]
    [Fintype x] [Fintype y] (A : Matrix a b ℂ) {f : x → a} {g : y → b}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  have heq : pull f * A * (pull g)ᴴ = A.submatrix f g := by
    rw [pull_mul, mul_pull_adj, Matrix.submatrix_submatrix]
    rfl
  rw [← heq]
  calc
    _ ≤ (‖pull f‖ * ‖A‖) * ‖(pull g)ᴴ‖ := by
      exact (Matrix.l2_opNorm_mul _ _).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ ‖A‖ := by
      rw [Matrix.l2_opNorm_conjTranspose]
      have h₁ := norm_pull_le_one hf
      have h₂ := norm_pull_le_one hg
      calc
        _ ≤ (1 * ‖A‖) * 1 := by gcongr
        _ = _ := by ring

private theorem padding_is_pull (n a : ℕ) (h : n ≤ a) :
    ∃ f : Bits n → Bits a, Function.Injective f ∧ padding n a = (pull f)ᴴ := by
  let f (y : Bits n) (i : Fin a) :=
    if hi : a-n ≤ i.val then y ⟨i.val-(a-n), by omega⟩ else false
  have f_tail (y : Bits n) (i : Fin n) :
      f y ⟨a-n+i.val, by omega⟩ = y i := by
    dsimp [f]
    rw [dif_pos (by omega)]
    congr 1
    apply Fin.ext
    simp
  refine ⟨f, ?_, ?_⟩
  · intro y z heq
    funext i
    rw [← f_tail y i, ← f_tail z i, heq]
  · ext x y
    have hiff : ((∀ i : Fin a, i.val < a - n → x i = false) ∧
        (∀ i : Fin n, ∀ j : Fin a, j.val = a - n + i.val → x j = y i)) ↔ f y = x := by
      constructor
      · intro ⟨hp, ht⟩
        funext i
        by_cases hi : a-n ≤ i.val
        · rw [show f y i = y ⟨i.val-(a-n), by omega⟩ by dsimp [f]; rw [dif_pos hi]]
          exact (ht ⟨i.val-(a-n), by omega⟩ i (by simp; omega)).symm
        · dsimp [f]
          rw [dif_neg hi]
          exact (hp i (by omega)).symm
      · rintro rfl
        constructor
        · intro i hi
          dsimp [f]
          exact dif_neg (by omega)
        · intro i j hj
          have hj' : j = ⟨a-n+i.val, by omega⟩ := Fin.ext hj
          exact hj' ▸ f_tail y i
    simp [padding, pull, hiff]

private theorem norm_injections_le {n a : ℕ} [DecidableEq (Bits a)] (ha : n ≤ a) :
    ‖V0 (padding n a)‖ ≤ 1 ∧ ‖V1 (padding n a)‖ ≤ 1 := by
  obtain ⟨f, hf, hB⟩ := padding_is_pull n a ha
  have h₀ : (inj0 : Matrix (Sum (Bits a) (Bits a)) (Bits a) ℂ) = (pull Sum.inl)ᴴ := by
    ext i j
    cases i <;> simp [inj0, pull, eq_comm]
  have h₁ : (inj1 : Matrix (Sum (Bits a) (Bits a)) (Bits a) ℂ) = (pull Sum.inr)ᴴ := by
    ext i j
    cases i <;> simp [inj1, pull, eq_comm]
  have hBnorm : ‖padding n a‖ ≤ 1 := by
    rw [hB, Matrix.l2_opNorm_conjTranspose]
    exact norm_pull_le_one (f := f) hf
  constructor
  · rw [V0]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [h₀, Matrix.l2_opNorm_conjTranspose]
    have hL : ‖pull (@Sum.inl (Bits a) (Bits a))‖ ≤ 1 :=
      norm_pull_le_one (f := @Sum.inl (Bits a) (Bits a)) Sum.inl_injective
    exact (mul_le_mul hL hBnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  · rw [V1]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [h₁, Matrix.l2_opNorm_conjTranspose]
    have hR : ‖pull (@Sum.inr (Bits a) (Bits a))‖ ≤ 1 :=
      norm_pull_le_one (f := @Sum.inr (Bits a) (Bits a)) Sum.inr_injective
    exact (mul_le_mul hR hBnorm (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private abbrev HistoryBlock (r : ℕ) := Valid r 1 Unit

private def blockTime {r : ℕ} (b : HistoryBlock r) : Fin r := b.val.1
private def blockHistory {r : ℕ} (b : HistoryBlock r) : History r 1 := b.val.2.1

private theorem blockTime_eq {r : ℕ} (b : HistoryBlock r) : blockTime b = b.val.1 := rfl
private theorem blockHistory_eq {r : ℕ} (b : HistoryBlock r) : blockHistory b = b.val.2.1 := rfl

private def blockIndex {r : ℕ} {e : Type} (b : HistoryBlock r) (j : e) : Valid r 1 e :=
  ⟨(b.val.1, b.val.2.1, j), b.prop⟩

private def coordBlock {r : ℕ} {e : Type} (x : Valid r 1 e) : HistoryBlock r :=
  ⟨(x.val.1, x.val.2.1, ()), x.prop⟩

private def blockCoords {r : ℕ} {e : Type} : HistoryBlock r × e ≃ Valid r 1 e where
  toFun x := blockIndex x.1 x.2
  invFun x := (coordBlock x, x.val.2.2)
  left_inv x := by rcases x with ⟨⟨⟨k, h, ⟨⟩⟩, hk⟩, j⟩; rfl
  right_inv x := by rcases x with ⟨⟨k, h, j⟩, hk⟩; rfl

private def stepOK {r : ℕ} (b : Bool) (x y : HistoryBlock r) : Prop :=
  if b then addsJump (blockTime y) (blockTime x) (blockHistory y) (blockHistory x)
  else blockTime x ≤ blockTime y ∧ blockHistory x = blockHistory y

private abbrev Path {r m : ℕ} (word : Fin m → Bool) :=
  {p : Fin (m + 1) → HistoryBlock r // ∀ i : Fin m, stepOK (word i) (p i.castSucc) (p i.succ)}

private theorem path_time_mono {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word) :
    Monotone (blockTime ∘ p.val) := by
  apply Fin.monotone_iff_le_succ.mpr
  intro i
  change blockTime (p.val i.castSucc) ≤ blockTime (p.val i.succ)
  have h := p.prop i
  cases hw : word i with
  | false => exact (show _ ∧ _ by simpa only [stepOK, hw, Bool.false_eq_true, if_false] using h).1
  | true =>
    have ht : addsJump (blockTime (p.val i.succ)) (blockTime (p.val i.castSucc))
        (blockHistory (p.val i.succ)) (blockHistory (p.val i.castSucc)) := by simpa [stepOK, hw] using h
    exact ht.1.le

private theorem jump_time {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (i : Fin m) (hi : word i = true) : blockTime (p.val i.castSucc) < blockTime (p.val i.succ) := by
  have ht : addsJump (blockTime (p.val i.succ)) (blockTime (p.val i.castSucc))
      (blockHistory (p.val i.succ)) (blockHistory (p.val i.castSucc)) := by
    simpa [stepOK, hi] using p.prop i
  exact ht.1

private theorem path_jump_depart_mem {r m : ℕ} {word : Fin m → Bool}
    (p : Path (r := r) word) (k : Fin r) (hk : blockTime (p.val 0) ≤ k) (j : Fin (m+1)) :
    blockHistory (p.val j) k ≠ 0 ↔
      ∃ i : Fin m, i.castSucc < j ∧ word i = true ∧ blockTime (p.val i.castSucc) = k := by
  induction j using Fin.induction with
  | zero =>
    have hz := (p.val 0).prop k hk
    change blockHistory (p.val 0) k = 0 at hz
    simp [hz]
  | succ i ih =>
    have hex : (∃ j : Fin m, j.castSucc < i.succ ∧ word j = true ∧ blockTime (p.val j.castSucc) = k) ↔
        (word i = true ∧ blockTime (p.val i.castSucc) = k) ∨
          (∃ j : Fin m, j.castSucc < i.castSucc ∧ word j = true ∧ blockTime (p.val j.castSucc) = k) := by
      constructor
      · rintro ⟨j, hj, hword, htime⟩
        by_cases hji : j = i
        · subst j; exact Or.inl ⟨hword, htime⟩
        · exact Or.inr ⟨j, by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega, hword, htime⟩
      · rintro (⟨hword, htime⟩ | ⟨j, hj, hword, htime⟩)
        · exact ⟨i, by simp, hword, htime⟩
        · exact ⟨j, by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *; omega, hword, htime⟩
    rw [hex, ← ih]
    have hs := p.prop i
    cases hi : word i
    · have hs' : blockTime (p.val i.castSucc) ≤ blockTime (p.val i.succ) ∧
          blockHistory (p.val i.castSucc) = blockHistory (p.val i.succ) := by
        simpa [stepOK, hi] using hs
      simp [hs'.2]
    · have hs' : addsJump (blockTime (p.val i.succ)) (blockTime (p.val i.castSucc))
          (blockHistory (p.val i.succ)) (blockHistory (p.val i.castSucc)) := by
        simpa [stepOK, hi] using hs
      by_cases ht : blockTime (p.val i.castSucc) = k
      · simpa [hi, ht] using (show blockHistory (p.val i.succ) k ≠ 0 by simpa [ht] using hs'.2.1)
      · simp [ht, hs'.2.2 k (Ne.symm ht)]

-- The two endpoint counts use sorted lists of departure or arrival times.
private def letterIndices {m : ℕ} (word : Fin m → Bool) (b : Bool) : List (Fin m) :=
  (List.finRange m).filter (fun i => word i == b)

private theorem mem_letterIndices {m : ℕ} (word : Fin m → Bool) (b : Bool) (i : Fin m) :
    i ∈ letterIndices word b ↔ word i = b := by simp [letterIndices]

private theorem length_letterIndices {m : ℕ} (word : Fin m → Bool) (b : Bool) :
    (letterIndices word b).length = (List.ofFn word).count b := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  rfl

private def clockList {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (arrival b : Bool) : List (Fin r) :=
  (letterIndices word b).map (fun i => blockTime (p.val (if arrival then i.succ else i.castSucc)))

private theorem clockList_length {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (arrival b : Bool) : (clockList p arrival b).length = (List.ofFn word).count b := by
  rw [clockList, List.length_map, length_letterIndices]

private theorem clockList_pairwise {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (arrival b : Bool) : (clockList p arrival b).Pairwise (· ≤ ·) := by
  rw [clockList, List.pairwise_map]
  refine ((List.pairwise_lt_finRange m).filter _).imp ?_
  intro i j hij
  exact path_time_mono p (by cases arrival <;> simp <;> omega)

private theorem clockList_strict {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (arrival : Bool) : (clockList p arrival true).Pairwise (· < ·) := by
  rw [clockList, List.pairwise_map]
  have hl := (List.pairwise_lt_finRange m).filter (fun i => word i == true)
  apply List.Pairwise.imp_of_mem _ hl
  intro i j hi hj hij
  cases arrival
  · exact (jump_time p i ((mem_letterIndices word true i).mp hi)).trans_le
      (path_time_mono p (by simp; omega))
  · exact (path_time_mono p (by simp; omega)).trans_lt
      (jump_time p j ((mem_letterIndices word true j).mp hj))

private def regularCode {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (arrival : Bool) : Sym (Fin r) ((List.ofFn word).count false) :=
  Sym.mk (clockList p arrival false : Multiset (Fin r)) (by simpa using clockList_length p arrival false)

private def jumpCode {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (arrival : Bool) : Set.powersetCard (Fin r) ((List.ofFn word).count true) :=
  Set.powersetCard.ofCard (s := (clockList p arrival true).toFinset) (by
    rw [List.toFinset_card_of_nodup (List.sortedLT_iff_pairwise.mpr (clockList_strict p arrival)).nodup,
      clockList_length])

private theorem regular_list_eq {r m : ℕ} {word : Fin m → Bool} {p q : Path (r := r) word}
    {a : Bool} (h : regularCode p a = regularCode q a) : clockList p a false = clockList q a false := by
  have h' := congrArg Subtype.val h
  exact (Multiset.coe_eq_coe.mp h').eq_of_sortedLE (List.sortedLE_iff_pairwise.mpr (clockList_pairwise p a false))
    (List.sortedLE_iff_pairwise.mpr (clockList_pairwise q a false))

private theorem jump_list_eq {r m : ℕ} {word : Fin m → Bool} {p q : Path (r := r) word}
    {a : Bool} (h : jumpCode p a = jumpCode q a) : clockList p a true = clockList q a true := by
  have hp : (clockList p a true).SortedLT := List.sortedLT_iff_pairwise.mpr (clockList_strict p a)
  have hq : (clockList q a true).SortedLT := List.sortedLT_iff_pairwise.mpr (clockList_strict q a)
  apply List.SortedLT.eq_of_mem_iff hp hq
  intro i
  have hs : (clockList p a true).toFinset = (clockList q a true).toFinset :=
    congrArg (fun z : Set.powersetCard (Fin r) ((List.ofFn word).count true) => (z : Finset (Fin r))) h
  simpa using congrArg (i ∈ ·) hs

private theorem jump_depart_iff {r m : ℕ} {word : Fin m → Bool} (p : Path (r := r) word)
    (k : Fin r) : k ∈ (jumpCode p false : Finset (Fin r)) ↔
      blockTime (p.val 0) ≤ k ∧ blockHistory (p.val (Fin.last m)) k ≠ 0 := by
  change k ∈ (clockList p false true).toFinset ↔ _
  simp only [List.mem_toFinset, clockList, Bool.false_eq_true, if_false, List.mem_map, mem_letterIndices]
  constructor
  · rintro ⟨i, hi, rfl⟩
    have hstart : blockTime (p.val 0) ≤ blockTime (p.val i.castSucc) := path_time_mono p (by simp)
    exact ⟨hstart, (path_jump_depart_mem p _ hstart _).2 ⟨i, by simp, hi, rfl⟩⟩
  · rintro ⟨hle, hk⟩
    obtain ⟨i, -, hi, hik⟩ := (path_jump_depart_mem p k hle _).1 hk
    exact ⟨i, hi, hik⟩

private theorem jump_depart_eq {r m : ℕ} {word : Fin m → Bool} {p q : Path (r := r) word}
    (he : p.val (Fin.last m) = q.val (Fin.last m)) : jumpCode p false = jumpCode q false := by
  apply Subtype.ext
  have hsub (p q : Path (r := r) word) (h : p.val (Fin.last m) = q.val (Fin.last m))
      (ht : blockTime (p.val 0) ≤ blockTime (q.val 0)) :
      (jumpCode q false : Finset (Fin r)) ⊆ (jumpCode p false : Finset (Fin r)) := by
    intro k hk
    rw [jump_depart_iff] at hk ⊢
    exact ⟨ht.trans hk.1, by rw [h]; exact hk.2⟩
  rcases le_total (blockTime (p.val 0)) (blockTime (q.val 0)) with h | h
  · exact (Finset.eq_of_subset_of_card_le (hsub p q he h) (by simp)).symm
  · exact Finset.eq_of_subset_of_card_le (hsub q p he.symm h) (by simp)

private theorem times_of_codes {r m : ℕ} {word : Fin m → Bool} {p q : Path (r := r) word}
    {a : Bool} (hreg : regularCode p a = regularCode q a) (hjmp : jumpCode p a = jumpCode q a)
    (i : Fin m) :
    blockTime (p.val (if a then i.succ else i.castSucc)) =
      blockTime (q.val (if a then i.succ else i.castSucc)) := by
  cases h : word i
  · exact (List.map_inj_left.mp (regular_list_eq hreg)) i ((mem_letterIndices word false i).mpr h)
  · exact (List.map_inj_left.mp (jump_list_eq hjmp)) i ((mem_letterIndices word true i).mpr h)

private theorem path_block_ext {r : ℕ} {x y : HistoryBlock r}
    (ht : blockTime x = blockTime y) (hh : blockHistory x = blockHistory y) : x = y := by
  rcases x with ⟨⟨x, hx, ⟨⟩⟩, vx⟩
  rcases y with ⟨⟨y, hy, ⟨⟩⟩, vy⟩
  change x = y at ht
  change hx = hy at hh
  subst y; subst hy; rfl

private theorem path_history_step {r m : ℕ} {word : Fin m → Bool}
    (p q : Path (r := r) word) (i : Fin m)
    (ht : blockTime (p.val i.castSucc) = blockTime (q.val i.castSucc)) :
    blockHistory (p.val i.castSucc) = blockHistory (q.val i.castSucc) ↔
      blockHistory (p.val i.succ) = blockHistory (q.val i.succ) := by
  have hp := p.prop i
  have hq := q.prop i
  cases hi : word i
  · simp only [stepOK, hi, Bool.false_eq_true, if_false] at hp hq
    rw [hp.2, hq.2]
  · simp only [stepOK, hi, if_true, addsJump] at hp hq
    have heq k (hk : k ≠ blockTime (p.val i.castSucc)) :
        (blockHistory (p.val i.castSucc) k = blockHistory (q.val i.castSucc) k) ↔
          (blockHistory (p.val i.succ) k = blockHistory (q.val i.succ) k) := by
      rw [hp.2.2 k hk, hq.2.2 k (by rwa [← ht])]
    have hold (k : Fin r) (hk : k = blockTime (p.val i.castSucc)) :
        blockHistory (p.val i.castSucc) k = blockHistory (q.val i.castSucc) k := by
      have hz₁ := (p.val i.castSucc).prop k (le_of_eq hk.symm)
      have hz₂ := (q.val i.castSucc).prop k (le_of_eq (ht.symm.trans hk.symm))
      exact hz₁.trans hz₂.symm
    have hnew (k : Fin r) (hk : k = blockTime (p.val i.castSucc)) :
        blockHistory (p.val i.succ) k = blockHistory (q.val i.succ) k := by
      have hn₁ := hp.2.1
      have hn₂ := hq.2.1
      rw [← hk] at hn₁
      rw [← ht, ← hk] at hn₂
      apply Fin.ext
      have hv₁ : (blockHistory (p.val i.succ) k).val ≠ 0 := fun h => hn₁ (Fin.ext h)
      have hv₂ : (blockHistory (q.val i.succ) k).val ≠ 0 := fun h => hn₂ (Fin.ext h)
      omega
    constructor
    · intro h
      funext k
      by_cases hk : k = blockTime (p.val i.castSucc)
      · exact hnew k hk
      · exact (heq k hk).mp (congrFun h k)
    · intro h
      funext k
      by_cases hk : k = blockTime (p.val i.castSucc)
      · exact hold k hk
      · exact (heq k hk).mpr (congrFun h k)

private theorem path_eq_of_depart {r m : ℕ} {word : Fin m → Bool} {p q : Path (r := r) word}
    (he : p.val (Fin.last m) = q.val (Fin.last m)) (hr : regularCode p false = regularCode q false) :
    p = q := by
  have ht i := times_of_codes hr (jump_depart_eq he) i
  apply Subtype.ext
  funext j
  induction j using Fin.reverseInduction with
  | last => exact he
  | cast i ih =>
    apply path_block_ext (ht i)
    exact (path_history_step p q i (ht i)).mpr (congrArg blockHistory ih)

private theorem path_eq_of_arrival {r m : ℕ} {word : Fin m → Bool} {p q : Path (r := r) word}
    (he : p.val 0 = q.val 0) (hr : regularCode p true = regularCode q true)
    (hj : jumpCode p true = jumpCode q true) : p = q := by
  have ht i := times_of_codes hr hj i
  apply Subtype.ext
  funext j
  induction j using Fin.induction with
  | zero => exact he
  | succ i ih =>
    apply path_block_ext (ht i)
    exact (path_history_step p q i (congrArg blockTime ih)).mp (congrArg blockHistory ih)

private theorem path_row_count {r m : ℕ} (word : Fin m → Bool) (b : HistoryBlock r) :
    (Finset.univ.filter fun p : Path (r := r) word => p.val (Fin.last m) = b).card ≤
      (r + (List.ofFn word).count false - 1).choose ((List.ofFn word).count false) := by
  let s := Finset.univ.filter fun p : Path (r := r) word => p.val (Fin.last m) = b
  have h := Fintype.card_le_of_injective (fun p : s => regularCode p.val false) (by
    intro p q h
    apply Subtype.ext
    apply path_eq_of_depart _ h
    exact ((Finset.mem_filter.mp p.prop).2).trans ((Finset.mem_filter.mp q.prop).2).symm)
  rw [Fintype.card_coe, Sym.card_sym_eq_choose, Fintype.card_fin] at h
  exact h

private theorem path_column_count {r m : ℕ} (word : Fin m → Bool) (b : HistoryBlock r) :
    (Finset.univ.filter fun p : Path (r := r) word => p.val 0 = b).card ≤
      (r + (List.ofFn word).count false - 1).choose ((List.ofFn word).count false) *
        r.choose ((List.ofFn word).count true) := by
  let s := Finset.univ.filter fun p : Path (r := r) word => p.val 0 = b
  have h := Fintype.card_le_of_injective (fun p : s => (regularCode p.val true, jumpCode p.val true)) (by
    intro p q h
    apply Subtype.ext
    apply path_eq_of_arrival _ (congrArg Prod.fst h) (congrArg Prod.snd h)
    exact ((Finset.mem_filter.mp p.prop).2).trans ((Finset.mem_filter.mp q.prop).2).symm)
  have hcard : Fintype.card (Set.powersetCard (Fin r) ((List.ofFn word).count true)) =
      r.choose ((List.ofFn word).count true) := by
    rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]
  rw [Fintype.card_coe, Fintype.card_prod, Sym.card_sym_eq_choose, Fintype.card_fin, hcard] at h
  exact h

-- Compress the given operators to the time-history blocks.
private def localBlock {r : ℕ} {e : Type} (M : Op (Valid r 1 e))
    (x y : HistoryBlock r) : Op e := M.submatrix (blockIndex x) (blockIndex y)

private theorem norm_localBlock {r : ℕ} {e : Type} [Fintype e] (M : Op (Valid r 1 e))
    (x y : HistoryBlock r) : ‖localBlock M x y‖ ≤ ‖M‖ := by
  apply norm_submatrix_le
  · intro i j hij
    exact congrArg (fun t : Valid r 1 e => t.val.2.2) hij
  · intro i j hij
    exact congrArg (fun t : Valid r 1 e => t.val.2.2) hij

private theorem localBlock_mul {r : ℕ} {e : Type} [Fintype e] (A B : Op (Valid r 1 e))
    (x y : HistoryBlock r) :
    localBlock (A * B) x y = ∑ z : HistoryBlock r, localBlock A x z * localBlock B z y := by
  ext i j
  simp only [localBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← (blockCoords (r := r) (e := e)).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem localBlock_history_zero {r : ℕ} {e : Type} {D : Op (Valid r 1 e)}
    (hD : historyPreserving D) {x y : HistoryBlock r} (h : x ≠ y) : localBlock D x y = 0 := by
  ext i j
  by_contra hij
  change D (blockIndex x i) (blockIndex y j) ≠ 0 at hij
  exact h (path_block_ext (hD _ _ hij).1 (hD _ _ hij).2)

private theorem localBlock_history_mul {r : ℕ} {e : Type} [Fintype e] {D : Op (Valid r 1 e)}
    (hD : historyPreserving D) (B : Op (Valid r 1 e)) (x y : HistoryBlock r) :
    localBlock (D * B) x y = localBlock D x x * localBlock B x y := by
  rw [localBlock_mul]
  apply Finset.sum_eq_single x
  · intro z _ hz
    rw [localBlock_history_zero hD (Ne.symm hz), Matrix.zero_mul]
  · simp

private theorem local_letter_zero {r n a : ℕ} (δ : ℝ) {b : Bool} {x y : HistoryBlock r}
    (h : ¬stepOK b y x) :
    localBlock (letter (padding n a) δ b) x y = 0 := by
  ext i j
  cases b
  · change ¬(blockTime y ≤ blockTime x ∧ blockHistory y = blockHistory x) at h
    change singleDeltaR (padding n a) δ (blockIndex x i) (blockIndex y j) = 0
    by_cases he : blockHistory x = blockHistory y
    · have hlt : blockTime x < blockTime y := lt_of_not_ge (fun hle => h ⟨hle, he.symm⟩)
      simp [singleDeltaR, blockIndex, ← blockTime_eq, ← blockHistory_eq, he, ne_of_lt hlt,
        not_lt_of_ge hlt.le]
    · simp [singleDeltaR, blockIndex, ← blockHistory_eq, he]
  · change ¬addsJump (blockTime x) (blockTime y) (blockHistory x) (blockHistory y) at h
    change singleDeltaJ (padding n a) (padding n a) δ (blockIndex x i) (blockIndex y j) = 0
    simp [singleDeltaJ, blockIndex, ← blockTime_eq, ← blockHistory_eq, h]

private theorem local_letter_bound {r n a : ℕ} (ha : n ≤ a) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (b : Bool) (x y : HistoryBlock r) :
    ‖localBlock (letter (padding n a) δ b) x y‖ ≤ if b then Real.sqrt δ else δ := by
  letI : DecidableEq (Bits a) := Classical.decEq _
  obtain ⟨he0, he1⟩ := norm_injections_le ha
  let P : Op (Sum (Bits a) (Bits a)) := V0 (padding n a) * (V0 (padding n a))ᴴ
  let Q : Op (Sum (Bits a) (Bits a)) := V0 (padding n a) * (V1 (padding n a))ᴴ
  have hp : ‖P‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    simpa using mul_le_mul he0 he0 (norm_nonneg _) zero_le_one
  have hq : ‖Q‖ ≤ 1 := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    simpa using mul_le_mul he0 he1 (norm_nonneg _) zero_le_one
  have hs1 : Real.sqrt (1 - δ) ≤ 1 := (Real.sqrt_le_iff).2 (by constructor <;> linarith)
  have hs0 : 0 ≤ Real.sqrt (1 - δ) := Real.sqrt_nonneg _
  have hs2 : 1 - Real.sqrt (1 - δ) ≤ δ := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - δ by linarith)
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr hs1)]
  have hpow (k : ℕ) : (Real.sqrt (1-δ)) ^ k ≤ 1 := pow_le_one₀ hs0 hs1
  have hsmul (c d : ℝ) (hc : 0 ≤ c) (hcd : c ≤ d)
      (M : Op (Sum (Bits a) (Bits a))) (hM : ‖M‖ ≤ 1) :
      ‖(c : ℂ) • M‖ ≤ d := by
    calc
      _ ≤ ‖(c : ℂ)‖ * ‖M‖ := norm_smul_le _ _
      _ = c * ‖M‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hc]
      _ ≤ c * 1 := mul_le_mul_of_nonneg_left hM hc
      _ ≤ d := by simpa using hcd
  let k := (blockTime x).val - (blockTime y).val - 1
  cases b
  · change ‖localBlock (singleDeltaR (padding n a) δ) x y‖ ≤ δ
    by_cases hh : blockHistory x = blockHistory y
    · by_cases ht : blockTime x = blockTime y
      · have hm : localBlock (singleDeltaR (padding n a) δ) x y =
            ((1 : ℂ) - (Real.sqrt (1-δ) : ℂ)) • P := by
          ext i j
          change singleDeltaR (padding n a) δ (blockIndex x i) (blockIndex y j) = _
          simp [singleDeltaR, blockIndex, ← blockHistory_eq, ← blockTime_eq, hh, ht, P,
            Matrix.smul_apply]
        rw [hm, ← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact hsmul _ _ (by linarith) hs2 P hp
      · by_cases hle : blockTime y < blockTime x
        · have hm : localBlock (singleDeltaR (padding n a) δ) x y =
              ((δ * (Real.sqrt (1-δ))^k : ℝ) : ℂ) • P := by
            ext i j
            change singleDeltaR (padding n a) δ (blockIndex x i) (blockIndex y j) = _
            simp [singleDeltaR, blockIndex, ← blockHistory_eq, ← blockTime_eq, hh, ht,
              hle, P, k, Matrix.smul_apply]
          rw [hm]
          exact hsmul _ _ (by positivity) (mul_le_of_le_one_right hδ (hpow k)) P hp
        · have hz : localBlock (letter (padding n a) δ false) x y = 0 :=
            local_letter_zero δ (by
              change ¬(blockTime y ≤ blockTime x ∧ blockHistory y = blockHistory x)
              exact fun h => hle (lt_of_le_of_ne h.1 (Ne.symm ht)))
          change ‖localBlock (letter (padding n a) δ false) x y‖ ≤ δ
          simpa [hz] using hδ
    · have hz : localBlock (letter (padding n a) δ false) x y = 0 :=
        local_letter_zero δ (by
          change ¬(blockTime y ≤ blockTime x ∧ blockHistory y = blockHistory x)
          exact fun h => hh h.2.symm)
      change ‖localBlock (letter (padding n a) δ false) x y‖ ≤ δ
      simpa [hz] using hδ
  · change ‖localBlock (singleDeltaJ (padding n a) (padding n a) δ) x y‖ ≤ Real.sqrt δ
    by_cases h : stepOK true y x
    · change addsJump (blockTime x) (blockTime y) (blockHistory x) (blockHistory y) at h
      have hm : localBlock (singleDeltaJ (padding n a) (padding n a) δ) x y =
          ((Real.sqrt δ * (Real.sqrt (1-δ))^k : ℝ) : ℂ) • Q := by
        ext i j
        change singleDeltaJ (padding n a) (padding n a) δ (blockIndex x i) (blockIndex y j) = _
        simp [singleDeltaJ, blockIndex, ← blockHistory_eq, ← blockTime_eq, h, Q, k,
          Matrix.smul_apply]
      rw [hm]
      exact hsmul _ _ (by positivity) (mul_le_of_le_one_right (Real.sqrt_nonneg δ) (hpow k)) Q hq
    · change ‖localBlock (letter (padding n a) δ true) x y‖ ≤ Real.sqrt δ
      simp [local_letter_zero δ h, Real.sqrt_nonneg]

-- Expanding the block product isolates one product for each valid path.
private def opProduct {g : Type} [Fintype g] (A : Op g) (T : ℕ → Op g) : ℕ → Op g
  | 0 => A
  | m+1 => T m * opProduct A T m

private def traceProduct {r : ℕ} {e : Type} [Fintype e] (A : Op (Valid r 1 e))
    (T : ℕ → Op (Valid r 1 e)) : (m : ℕ) → (Fin (m+1) → HistoryBlock r) → Op e
  | 0, p => localBlock A (p 0) (p 0)
  | m+1, p => localBlock (T m) (p (Fin.last (m+1))) (p (Fin.last m).castSucc) *
      traceProduct A T m (p ∘ Fin.castSucc)

private theorem trace_expansion {r : ℕ} {e : Type} [Fintype e]
    (A : Op (Valid r 1 e)) (hA : historyPreserving A) (T : ℕ → Op (Valid r 1 e))
    (m : ℕ) (x y : HistoryBlock r) :
    localBlock (opProduct A T m) x y =
      ∑ p : Fin (m+1) → HistoryBlock r, if p (Fin.last m) = x ∧ p 0 = y then
        traceProduct A T m p else 0 := by
  induction m generalizing x y with
  | zero =>
    rw [opProduct]
    let eqv : (Fin 1 → HistoryBlock r) ≃ HistoryBlock r := Equiv.funUnique _ _
    rw [← eqv.symm.sum_comp]
    change localBlock A x y = ∑ b : HistoryBlock r,
      if b = x ∧ b = y then localBlock A b b else 0
    by_cases h : x = y
    · subst y; simp
    · rw [localBlock_history_zero hA h]
      symm
      exact Finset.sum_eq_zero (fun b _ => if_neg (fun hb => h (hb.1.symm.trans hb.2)))
  | succ m ih =>
    rw [opProduct, localBlock_mul]
    simp_rw [ih, Finset.mul_sum]
    let eqv : HistoryBlock r × (Fin (m+1) → HistoryBlock r) ≃
        (Fin (m+2) → HistoryBlock r) := Fin.snocEquiv (fun _ => HistoryBlock r)
    rw [← eqv.sum_comp, Fintype.sum_prod_type]
    simp only [eqv, Fin.snocEquiv, Equiv.coe_fn_mk, traceProduct, Fin.snoc_last,
      Fin.snoc_castSucc, show (0 : Fin (m+2)) = (0 : Fin (m+1)).castSucc from rfl,
      show ∀ p : Fin (m+1) → HistoryBlock r, ∀ z : HistoryBlock r,
        Fin.snoc p z ∘ Fin.castSucc = p from fun p z => funext fun i => Fin.snoc_castSucc _ _ _]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    by_cases h : p 0 = y
    · simp only [h, and_true, mul_ite, Matrix.mul_zero]
      rw [Finset.sum_eq_single (p (Fin.last m)), Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [hz]
      · simp
      · intro z _ hz; simp [Ne.symm hz]
      · simp
    · simp [h]

private theorem traceProduct_zero {r : ℕ} {e : Type} [Fintype e]
    (A : Op (Valid r 1 e)) (T : ℕ → Op (Valid r 1 e)) (m : ℕ)
    (p : Fin (m+1) → HistoryBlock r) (i : Fin m)
    (hz : localBlock (T i.val) (p i.succ) (p i.castSucc) = 0) : traceProduct A T m p = 0 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [traceProduct]
    refine Fin.lastCases ?_ (fun j => ?_) i hz
    · intro hz
      rw [show (Fin.last m).succ = Fin.last (m+1) from Fin.ext rfl] at hz
      simp only [Fin.val_last] at hz
      rw [hz, Matrix.zero_mul]
    · intro hz
      rw [ih (p ∘ Fin.castSucc) j hz, Matrix.mul_zero]

private theorem traceProduct_bound {r : ℕ} {e : Type} [Fintype e]
    (A : Op (Valid r 1 e)) (hA : ‖A‖ ≤ 1) (T : ℕ → Op (Valid r 1 e))
    (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (m : ℕ)
    (hT : ∀ i < m, ∀ x y, ‖localBlock (T i) x y‖ ≤ b i)
    (p : Fin (m+1) → HistoryBlock r) :
    ‖traceProduct A T m p‖ ≤ ∏ i ∈ Finset.range m, b i := by
  induction m with
  | zero => simpa [traceProduct] using (norm_localBlock A (p 0) (p 0)).trans hA
  | succ m ih =>
    rw [traceProduct, Finset.prod_range_succ, mul_comm]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hT m (by omega) _ _)
      (ih (fun i hi => hT i (by omega)) (p ∘ Fin.castSucc)) (norm_nonneg _) (hb m))

private theorem pathFactor_apply {r : ℕ} {e p : Type} [Fintype e] [Fintype p]
    (src dst : p → HistoryBlock r) (M : p → Op e) (x y : HistoryBlock r) (i j : e) :
    let left := pull (fun z : p × e => blockIndex (dst z.1) z.2)
    let right := pull (fun z : p × e => blockIndex (src z.1) z.2)
    ((leftᴴ * fiberDiagonal M * right : Op (Valid r 1 e)) (blockIndex x i) (blockIndex y j)) =
      ∑ z : p, if dst z = x ∧ src z = y then M z i j else 0 := by
  have hcoord (x y : HistoryBlock r) (i j : e) :
      blockIndex x i = blockIndex y j ↔ x = y ∧ i = j := by
    change blockCoords (x, i) = blockCoords (y, j) ↔ _
    simp
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply, pull, fiberDiagonal,
    hcoord, apply_ite star, star_one, star_zero]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hd : dst z = x <;> by_cases hs : src z = y <;> simp [hd, hs, eq_comm]

private theorem endpoint_fiber_card {r : ℕ} {e p : Type} [Fintype e] [Fintype p]
    (endpoint : p → HistoryBlock r) (b : HistoryBlock r) (i : e) :
    (Finset.univ.filter fun z : p × e => blockIndex (endpoint z.1) z.2 = blockIndex b i).card =
      (Finset.univ.filter fun z : p => endpoint z = b).card := by
  have heq : (Finset.univ.filter fun z : p × e =>
        blockIndex (endpoint z.1) z.2 = blockIndex b i) =
      (Finset.univ.filter fun z : p => endpoint z = b) ×ˢ {i} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    change blockCoords (endpoint z.1, z.2) = blockCoords (b, i) ↔ _
    simp
  rw [heq, Finset.card_product]
  simp

private theorem opProduct_fold {g : Type} [Fintype g] (A : Op g) (T : ℕ → Op g) (m : ℕ) :
    ((List.finRange m).map (fun i => T i.val)).foldl (fun X F => F * X) A = opProduct A T m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ_last, List.map_append, List.foldl_append]
    simp only [List.map_map, List.map_singleton, List.foldl_cons, List.foldl_nil, Fin.val_last, opProduct]
    change T m * ((List.finRange m).map (fun i => T i.val)).foldl _ A = _
    rw [ih]

private theorem word_opProduct {r n a : ℕ} (δ : ℝ) (σ : List Bool)
    (D : ℕ → Op (Valid r 1 (Sum (Bits a) (Bits a)))) :
    singleWord (padding n a) (padding n a) δ σ D =
      opProduct (D 0) (fun i => D (i+1) * letter (padding n a) δ (σ[i]?.getD false)) σ.length := by
  rw [← opProduct_fold]
  rw [singleWord, List.foldl_map]
  have hzip : σ.zipIdx = (List.finRange σ.length).map (fun i => (σ[i.val]?.getD false, i.val)) := by
    apply List.ext_getElem
    · simp
    · intro k h₁ h₂
      simp [List.getElem_zipIdx]
  rw [hzip, List.foldl_map]
  rfl

private theorem prod_letterWeights (σ : List Bool) (δ : ℝ) :
    (∏ i ∈ Finset.range σ.length, if σ[i]?.getD false then Real.sqrt δ else δ) =
      δ ^ σ.count false * (Real.sqrt δ) ^ σ.count true := by
  rw [← Fin.prod_univ_eq_prod_range, ← List.prod_ofFn]
  change (List.ofFn ((fun b : Bool => if b then Real.sqrt δ else δ) ∘
    (fun i : Fin σ.length => σ[i.val]?.getD false))).prod = _
  rw [← List.map_ofFn]
  have hσ : List.ofFn (fun i : Fin σ.length => σ[i.val]?.getD false) = σ := by
    apply List.ext_getElem <;> simp
  rw [hσ]
  induction σ with
  | nil => simp
  | cons b σ ih => cases b <;> simp [ih, pow_succ] <;> ring

private theorem path_word_bound (n a r : ℕ) (ha : n ≤ a) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (σ : List Bool)
    (D : ℕ → Op (Valid r 1 (Sum (Bits a) (Bits a))))
    (hD : ∀ i ≤ σ.length, historyPreserving (D i) ∧ spectral (D i) ≤ 1) :
    spectral (singleWord (padding n a) (padding n a) δ σ D) ≤
      δ^σ.count false * (Real.sqrt δ)^σ.count true *
        ((r + σ.count false - 1).choose (σ.count false) : ℝ) *
          Real.sqrt (r.choose (σ.count true) : ℝ) := by
  let e := Sum (Bits a) (Bits a)
  let word (i : Fin σ.length) := σ[i.val]?.getD false
  have hw : List.ofFn word = σ := by
    apply List.ext_getElem <;> simp [word]
  let T (i : ℕ) : Op (Valid r 1 e) := D (i+1) * letter (padding n a) δ (σ[i]?.getD false)
  let weight (i : ℕ) : ℝ := if σ[i]?.getD false then Real.sqrt δ else δ
  let c : ℝ := δ^σ.count false * (Real.sqrt δ)^σ.count true
  let u := (r+σ.count false-1).choose (σ.count false)
  let v := r.choose (σ.count true)
  let p := Path (r := r) word
  let src (z : p) := z.val 0
  let dst (z : p) := z.val (Fin.last σ.length)
  let M (z : p) := traceProduct (D 0) T σ.length z.val
  let L := pull (fun z : p × e => blockIndex (dst z.1) z.2)
  let R := pull (fun z : p × e => blockIndex (src z.1) z.2)
  have hT (i : ℕ) (hi : i < σ.length) (x y : HistoryBlock r) :
      localBlock (T i) x y = localBlock (D (i+1)) x x *
        localBlock (letter (padding n a) δ (σ[i]?.getD false)) x y :=
    localBlock_history_mul (hD _ (by omega)).1 _ _ _
  have hTb (i : ℕ) (hi : i < σ.length) (x y : HistoryBlock r) :
      ‖localBlock (T i) x y‖ ≤ weight i := by
    rw [hT i hi]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hD' : ‖localBlock (D (i+1)) x x‖ ≤ 1 :=
      (norm_localBlock _ _ _).trans (hD _ (by omega)).2
    simpa only [one_mul] using mul_le_mul hD' (local_letter_bound ha δ hδ hδ' _ x y)
      (norm_nonneg _) zero_le_one
  have hzero (q : Fin (σ.length+1) → HistoryBlock r)
      (hq : ¬ ∀ i : Fin σ.length, stepOK (word i) (q i.castSucc) (q i.succ)) :
      traceProduct (D 0) T σ.length q = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp hq
    apply traceProduct_zero _ _ _ _ i
    rw [hT i.val i.isLt, local_letter_zero δ hi, Matrix.mul_zero]
  have hexp : opProduct (D 0) T σ.length = Lᴴ * fiberDiagonal M * R := by
    ext x y
    obtain ⟨⟨x, i⟩, rfl⟩ := (blockCoords (r := r) (e := e)).surjective x
    obtain ⟨⟨y, j⟩, rfl⟩ := (blockCoords (r := r) (e := e)).surjective y
    change localBlock (opProduct (D 0) T σ.length) x y i j =
      (Lᴴ * fiberDiagonal M * R : Op (Valid r 1 e)) (blockIndex x i) (blockIndex y j)
    have hf := pathFactor_apply src dst M x y i j
    change (Lᴴ * fiberDiagonal M * R : Op (Valid r 1 e)) (blockIndex x i) (blockIndex y j) = _ at hf
    rw [hf, trace_expansion _ (hD 0 (by omega)).1]
    have hsum : (∑ z : Fin (σ.length+1) → HistoryBlock r,
        if z (Fin.last σ.length) = x ∧ z 0 = y then traceProduct (D 0) T σ.length z else 0) =
        ∑ z : p, if dst z = x ∧ src z = y then M z else 0 := by
      let good (z : Fin (σ.length+1) → HistoryBlock r) :=
        ∀ i : Fin σ.length, stepOK (word i) (z i.castSucc) (z i.succ)
      let f (z : Fin (σ.length+1) → HistoryBlock r) : Op e :=
        if z (Fin.last σ.length) = x ∧ z 0 = y then traceProduct (D 0) T σ.length z else 0
      change (∑ z, f z) = ∑ z : p, f z.val
      calc
        _ = ∑ z ∈ Finset.univ.filter good, f z := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro z _
          split
          · rfl
          · rename_i hz
            have hz' := hzero z hz
            simp [f, hz']
        _ = _ := Finset.sum_subtype _ (fun z => by simp [good]) f
    rw [hsum, Matrix.sum_apply]
    apply Finset.sum_congr rfl
    intro z _
    split <;> rfl
  have hL : ‖L‖ ≤ Real.sqrt ↑u := by
    apply norm_pull_le
    intro z
    obtain ⟨⟨b, i⟩, rfl⟩ := (blockCoords (r := r) (e := e)).surjective z
    change (Finset.univ.filter fun z : p × e => blockIndex (dst z.1) z.2 = blockIndex b i).card ≤ u
    have hcard := endpoint_fiber_card dst b i
    have hcount := path_row_count (r := r) word b
    rw [hw] at hcount
    convert hcard.trans_le hcount using 1
    congr 1
    ext z
    simp
  have hR : ‖R‖ ≤ Real.sqrt (↑(u*v)) := by
    apply norm_pull_le
    intro z
    obtain ⟨⟨b, i⟩, rfl⟩ := (blockCoords (r := r) (e := e)).surjective z
    change (Finset.univ.filter fun z : p × e => blockIndex (src z.1) z.2 = blockIndex b i).card ≤ u*v
    have hcard := endpoint_fiber_card src b i
    have hcount := path_column_count (r := r) word b
    rw [hw] at hcount
    convert hcard.trans_le hcount using 1
    congr 1
    ext z
    simp
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hM : ‖fiberDiagonal M‖ ≤ c := by
    refine norm_fiberDiagonal_le _ _ hc fun z => ?_
    have hz := traceProduct_bound (D 0) (hD 0 (by omega)).2 T weight
      (fun i => by dsimp [weight]; split <;> positivity) σ.length hTb z.val
    simpa only [weight, prod_letterWeights] using hz
  rw [word_opProduct, ← show opProduct (D 0) T σ.length =
    opProduct (D 0) (fun i => D (i+1) * letter (padding n a) δ (σ[i]?.getD false)) σ.length from rfl,
    hexp]
  change ‖Lᴴ * fiberDiagonal M * R‖ ≤ c * (u : ℝ) * Real.sqrt (v : ℝ)
  calc
    _ ≤ ‖Lᴴ‖ * ‖fiberDiagonal M‖ * ‖R‖ :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ Real.sqrt (u : ℝ) * c * Real.sqrt ((u*v : ℕ) : ℝ) := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = _ := by
      rw [Nat.cast_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ u)]
      have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ u)
      nlinarith only [congrArg (fun t : ℝ => c * t * Real.sqrt (v : ℝ)) hs]

end LindbladQueryOptimal.Simulation

open LindbladQueryOptimal.Simulation
attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution (n a r : ℕ) (ha : n ≤ a) (_hr : 0 < r) (δ : ℝ)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1/2) (σ : List Bool)
    (D : ℕ → Op (Valid r 1 (Sum (Bits a) (Bits a))))
    (hD : ∀ i ≤ σ.length, historyPreserving (D i) ∧ spectral (D i) ≤ 1) :
    let _R := singleRotation (padding n a) (padding n a) δ
    let _P := singleP (padding n a)
    let u := σ.count false
    let v := σ.count true
    let b₁ := δ^u * (Real.sqrt δ)^v * (Nat.choose (r+u-1) u : ℝ) *
      Real.sqrt (Nat.choose r v : ℝ)
    let b₂ := δ^u * (Nat.choose (r+u) u : ℝ) *
      Real.sqrt (δ^v * (Nat.choose r v : ℝ))
    spectral (singleWord (padding n a) (padding n a) δ σ D) ≤ b₁ ∧ b₁ ≤ b₂ ∧
      (r < v → singleWord (padding n a) (padding n a) δ σ D = 0 ∧ b₁ = 0 ∧ b₂ = 0) := by
  dsimp only
  refine ⟨path_word_bound n a r ha δ hδ hδ' σ D hD,
    compare_bounds δ hδ r (σ.count false) (σ.count true), ?_⟩
  intro hv
  refine ⟨word_eq_zero (padding n a) δ D σ (fun i hi => (hD i hi).1) hv, ?_⟩
  simp [Nat.choose_eq_zero_of_lt hv]

