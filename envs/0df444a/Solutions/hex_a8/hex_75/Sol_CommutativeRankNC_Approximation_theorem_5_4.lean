-- Prove2me | solution 1 for CommutativeRankNC.Approximation.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:48.218101+00:00
-- url     : https://prove2.me/submissions/8567449b-9254-4753-b1d3-f718d9ba5e0a

import Definitions.hex_a6.hex_d2.Def_CommutativeRankNC_Approximation_ConstructionCodes
import Theorems.hex_63.hex_96.Thm_CommutativeRankNC_Approximation_Aux_lemma_5_1_math
import Theorems.hex_ea.hex_09.Thm_CommutativeRankNC_Approximation_theorem_4_2
import Theorems.hex_21.hex_19.Thm_CommutativeRankNC_Approximation_lemma_5_2
import Theorems.hex_ff.hex_c6.Thm_CommutativeRankNC_Approximation_lemma_5_3
namespace CommutativeRankNC.Approximation
open Matrix
theorem bst_foldl_max_le (l : List ℕ) (a r : ℕ) (ha : a ≤ r) (hl : ∀ x ∈ l, x ≤ r) :
    l.foldl max a ≤ r := by
  induction l generalizing a with
  | nil => simpa
  | cons x t ih =>
    simp only [List.foldl_cons]
    exact ih _ (max_le ha (hl x (by simp))) (fun y hy => hl y (by simp [hy]))
theorem bst_init_le_foldl_max (t : List ℕ) (b : ℕ) : b ≤ t.foldl max b := by
  induction t generalizing b with
  | nil => simp
  | cons z s ih2 => simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih2 _)
theorem bst_le_foldl_max (l : List ℕ) (a x : ℕ) (hx : x ∈ l) : x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons y t ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | h
    · exact le_trans (le_max_right _ _) (bst_init_le_foldl_max _ _)
    · exact ih _ h
theorem bst_rank_ge_of_minor {n d : ℕ} (A : QMatrix n) (rows cols : Fin d → Fin n)
    (h : (A.submatrix rows cols).det ≠ 0) : d ≤ A.rank := by
  have h1 := rank_of_det_ne_zero h
  have h2 := rank_submatrix_le A rows cols
  simp at h1
  omega
theorem bst_exists_minor {n : ℕ} (A : QMatrix n) :
    ∃ (rows cols : Fin A.rank → Fin n), Function.Injective rows ∧ Function.Injective cols ∧
      (A.submatrix rows cols).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ (fun j : Fin n => A.col j)
  have hfin : Finite κ := Finite.of_injective a ha
  letI : Fintype κ := Fintype.ofFinite κ
  have hκ : Fintype.card κ = A.rank := by
    have h1 := finrank_span_eq_card hli
    rw [rank_eq_finrank_span_cols, ← h1, hsp]
  let e : Fin A.rank ≃ κ := (Fintype.equivFinOfCardEq hκ).symm
  let cols : Fin A.rank → Fin n := a ∘ e
  have hcols : Function.Injective cols := ha.comp e.injective
  let M := A.submatrix id cols
  have hMrank : M.rank = A.rank := by
    have hli' : LinearIndependent ℚ (fun j => A.col (cols j)) := hli.comp e e.injective
    have : M.rank = Module.finrank ℚ (Submodule.span ℚ (Set.range M.col)) := rank_eq_finrank_span_cols M
    rw [this]
    have hc : M.col = fun j => A.col (cols j) := by ext j i; rfl
    rw [hc, finrank_span_eq_card hli']
    simp
  obtain ⟨κ2, b, hb, hsp2, hli2⟩ := exists_linearIndependent' ℚ (fun i : Fin n => M.row i)
  have hfin2 : Finite κ2 := Finite.of_injective b hb
  letI : Fintype κ2 := Fintype.ofFinite κ2
  have hκ2 : Fintype.card κ2 = A.rank := by
    have h1 := finrank_span_eq_card hli2
    rw [← hMrank, rank_eq_finrank_span_row, ← h1, hsp2]
  let e2 : Fin A.rank ≃ κ2 := (Fintype.equivFinOfCardEq hκ2).symm
  let rows : Fin A.rank → Fin n := b ∘ e2
  refine ⟨rows, cols, hb.comp e2.injective, hcols, ?_⟩
  have hli3 : LinearIndependent ℚ (fun i => (A.submatrix rows cols) i) := by
    have := hli2.comp e2 e2.injective
    exact this
  have hu := linearIndependent_rows_iff_isUnit.1 hli3
  exact ((isUnit_iff_isUnit_det _).1 hu).ne_zero
theorem bst_minorRank_eq {n : ℕ} (A : QMatrix n) : minorRank A = A.rank := by
  classical
  unfold minorRank
  have hr : A.rank ≤ n := by simpa using rank_le_card_width A
  apply le_antisymm
  · apply bst_foldl_max_le _ _ _ (Nat.zero_le _)
    intro x hx
    rw [List.mem_filter] at hx
    obtain ⟨rows, cols, -, -, h⟩ := of_decide_eq_true hx.2
    exact bst_rank_ge_of_minor A rows cols h
  · apply bst_le_foldl_max
    rw [List.mem_filter]
    refine ⟨List.mem_range.2 (by omega), decide_eq_true ?_⟩
    exact bst_exists_minor A
theorem bst_firstMax_foldl {n : ℕ} (P : QMatrix n → Prop) (tail : List (QMatrix n)) (a : QMatrix n)
    (ha : P a) (ht : ∀ x ∈ tail, P x) :
    P (tail.foldl (fun best candidate =>
      if minorRank best < minorRank candidate then candidate else best) a) ∧
    minorRank a ≤ minorRank (tail.foldl (fun best candidate =>
      if minorRank best < minorRank candidate then candidate else best) a) ∧
    ∀ x ∈ tail, minorRank x ≤ minorRank (tail.foldl (fun best candidate =>
      if minorRank best < minorRank candidate then candidate else best) a) := by
  induction tail generalizing a with
  | nil => simpa using ha
  | cons y t ih =>
    simp only [List.foldl_cons]
    set a' := if minorRank a < minorRank y then y else a with ha'
    have hPa' : P a' := by rw [ha']; split_ifs <;> simp_all
    have hge : minorRank a ≤ minorRank a' ∧ minorRank y ≤ minorRank a' := by
      rw [ha']; split_ifs with h <;> omega
    obtain ⟨h1, h2, h3⟩ := ih a' hPa' (fun x hx => ht x (by simp [hx]))
    refine ⟨h1, le_trans hge.1 h2, ?_⟩
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact le_trans hge.2 h2
    · exact h3 x hx
theorem bst_firstMaxRank_prop {n : ℕ} (P : QMatrix n → Prop) (l : List (QMatrix n))
    (h0 : P 0) (hl : ∀ x ∈ l, P x) : P (firstMaxRank l) := by
  cases l with
  | nil => simpa [firstMaxRank] using h0
  | cons a t =>
    exact (bst_firstMax_foldl P t a (hl a (by simp)) (fun x hx => hl x (by simp [hx]))).1
theorem bst_firstMaxRank_ge {n : ℕ} (l : List (QMatrix n)) (x : QMatrix n) (hx : x ∈ l) :
    x.rank ≤ (firstMaxRank l).rank := by
  rw [← bst_minorRank_eq, ← bst_minorRank_eq]
  cases l with
  | nil => simp at hx
  | cons a t =>
    obtain ⟨-, h2, h3⟩ := bst_firstMax_foldl (fun _ => True) t a trivial (fun _ _ => trivial)
    simp only [firstMaxRank]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h2
    · exact h3 x hx
section B
variable {n m : ℕ} (k : ℕ) (B : Fin m → QMatrix n)
theorem bst_pencilEval_mem (a : Fin m → ℚ) : pencilEval B a ∈ matrixSpace B := by
  unfold pencilEval matrixSpace
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
theorem bst_initial_mem : initialMatrix B ∈ matrixSpace B := by
  unfold initialMatrix
  apply bst_firstMaxRank_prop (· ∈ matrixSpace B) _ (Submodule.zero_mem _)
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨e, -, rfl⟩ := hx
  exact bst_pencilEval_mem _ _
theorem bst_update_mem (A : QMatrix n) (hA : A ∈ matrixSpace B) :
    updateMatrix k B A ∈ matrixSpace B := by
  unfold updateMatrix
  apply bst_firstMaxRank_prop (· ∈ matrixSpace B) _ (Submodule.zero_mem _)
  intro x hx
  simp only [List.mem_flatMap, List.mem_map] at hx
  obtain ⟨b, -, l, -, rfl⟩ := hx
  exact Submodule.add_mem _ hA (Submodule.smul_mem _ _ (bst_pencilEval_mem _ _))
theorem bst_iterate_mem (j : ℕ) : iterateMatrix k B j ∈ matrixSpace B := by
  induction j with
  | zero => exact bst_initial_mem B
  | succ j ih => exact bst_update_mem k B _ ih
theorem bst_directionList_ne : ∃ b, b ∈ directionList k m := by
  refine ⟨directionFromSum (subsetSignSum k (m+1) 0 0), ?_⟩
  unfold directionList
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨0, ?_, 0, by positivity, rfl⟩
  unfold seedCard fieldCard
  positivity
theorem bst_update_rank_ge_cand (A : QMatrix n) {b : Fin m → ℚ} (hb : b ∈ directionList k m)
    {l : ℕ} (hl : l ≤ n) :
    (A + (l:ℚ) • pencilEval B b).rank ≤ (updateMatrix k B A).rank := by
  unfold updateMatrix
  apply bst_firstMaxRank_ge
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨b, hb, l, ?_, rfl⟩
  simpa using hl
theorem bst_update_mono (A : QMatrix n) : A.rank ≤ (updateMatrix k B A).rank := by
  obtain ⟨b, hb⟩ := bst_directionList_ne (m := m) k
  have := bst_update_rank_ge_cand k B A hb (Nat.zero_le n)
  simpa using this
theorem bst_iterate_mono (j : ℕ) : (iterateMatrix k B j).rank ≤ (iterateMatrix k B (j+1)).rank :=
  bst_update_mono k B _
theorem bst_crk_le : commutativeRank B ≤ n := by
  unfold commutativeRank
  apply csSup_le
  · exact ⟨0, 0, Submodule.zero_mem _, Matrix.rank_zero⟩
  rintro r ⟨A, -, rfl⟩
  simpa using Matrix.rank_le_card_width A
theorem bst_update_step (hk : 0 < k) (A : QMatrix n) (hA : A ∈ matrixSpace B) :
    beta k * ((k:ℝ) * commutativeRank B - ((k:ℝ)+1) * A.rank) ≤
      (k:ℝ) * (((updateMatrix k B A).rank : ℝ) - A.rank) := by
  obtain ⟨C, d, -, hC⟩ := Aux.lemma_5_1_math k hk
  obtain ⟨-, -, hfam⟩ := hC m
  obtain ⟨⟨S⟩, hS⟩ := hfam n B A hA
  obtain ⟨b, hbF, hb⟩ := hS S
  have h42 := (theorem_4_2 B A hA).2 S k hk
  have h52 := lemma_5_2 A (pencilEval B b) S k hk
  obtain ⟨l, hl, hl3⟩ := lemma_5_3 A (pencilEval B b)
  have hbL : b ∈ directionList k m := by simpa [directionFamily] using hbF
  have hcand := bst_update_rank_ge_cand k B A hbL hl
  rw [hl3] at hcand
  have hr : A.rank = S.r := S.rank_eq
  have hbeta : 0 ≤ beta k := by unfold beta; positivity
  have h42' : ((k:ℝ) * commutativeRank B - ((k:ℝ)+1) * S.r) ≤ ((genericJ S B k).rank : ℝ) := by
    exact_mod_cast h42
  have h52' : ((scalarJ S (pencilEval B b) k).rank : ℝ) ≤
      (k:ℝ) * (((affinePencil A (pencilEval B b)).rank : ℝ) - S.r) := by
    exact_mod_cast h52
  have hc' : ((affinePencil A (pencilEval B b)).rank : ℝ) ≤ (updateMatrix k B A).rank := by
    exact_mod_cast hcand
  have hk0 : (0:ℝ) ≤ k := by positivity
  rw [hr]
  calc beta k * ((k:ℝ) * commutativeRank B - ((k:ℝ)+1) * S.r)
      ≤ beta k * ((genericJ S B k).rank : ℝ) := mul_le_mul_of_nonneg_left h42' hbeta
    _ ≤ _ := hb
    _ ≤ _ := h52'
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hk0
theorem bst_deficit_bound (hk : 0 < k) (hrho : 0 ≤ rho k) (j : ℕ) :
    (k:ℝ) * commutativeRank B - ((k:ℝ)+1) * (iterateMatrix k B j).rank ≤
      rho k ^ j * ((k:ℝ) * n) := by
  induction j with
  | zero =>
    have hc : (commutativeRank B : ℝ) ≤ n := by exact_mod_cast bst_crk_le B
    have : (0:ℝ) ≤ ((k:ℝ)+1) * (iterateMatrix k B 0).rank := by positivity
    simp only [pow_zero, one_mul]
    nlinarith
  | succ j ih =>
    have key := bst_update_step k B hk _ (bst_iterate_mem k B j)
    change beta k * _ ≤ (k:ℝ) * (((iterateMatrix k B (j+1)).rank : ℝ) - _) at key
    have hkpos : (0:ℝ) < k := by exact_mod_cast hk
    set D := (k:ℝ) * commutativeRank B - ((k:ℝ)+1) * (iterateMatrix k B j).rank
    set r' : ℝ := ((iterateMatrix k B (j+1)).rank : ℝ)
    set r : ℝ := ((iterateMatrix k B j).rank : ℝ)
    have h2 : ((k:ℝ)+1) / k * (beta k * D) ≤ ((k:ℝ)+1) / k * ((k:ℝ) * (r' - r)) :=
      mul_le_mul_of_nonneg_left key (by positivity)
    have h3 : ((k:ℝ)+1) / k * ((k:ℝ) * (r' - r)) = ((k:ℝ)+1) * (r' - r) := by
      field_simp
    have hstep : (k:ℝ) * commutativeRank B - ((k:ℝ)+1) * r' ≤ rho k * D := by
      unfold rho
      push_cast
      have : ((k:ℝ)+1) / k * beta k * D = ((k:ℝ)+1) / k * (beta k * D) := by ring
      nlinarith
    calc _ ≤ rho k * D := hstep
      _ ≤ rho k * (rho k ^ j * ((k:ℝ) * n)) := mul_le_mul_of_nonneg_left ih hrho
      _ = _ := by ring
theorem bst_final (hk : 0 < k) (hrho : 0 ≤ rho k) (T : ℕ)
    (hT : rho k ^ T * (k:ℝ) * n < 1) :
    (k : ℝ) / ((k : ℝ)+1) * (commutativeRank B : ℝ) ≤ ((iterateMatrix k B T).rank : ℝ) := by
  have h := bst_deficit_bound k B hk hrho T
  have h' : (k:ℝ) * commutativeRank B - ((k:ℝ)+1) * (iterateMatrix k B T).rank < 1 := by
    have : rho k ^ T * ((k:ℝ) * n) = rho k ^ T * (k:ℝ) * n := by ring
    linarith
  have hz : ((k:ℤ) * commutativeRank B - ((k:ℤ)+1) * (iterateMatrix k B T).rank) < 1 := by
    exact_mod_cast h'
  have hz' : (k:ℝ) * commutativeRank B ≤ ((k:ℝ)+1) * (iterateMatrix k B T).rank := by
    have : ((k:ℤ) * commutativeRank B) ≤ ((k:ℤ)+1) * (iterateMatrix k B T).rank := by omega
    exact_mod_cast this
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith
end B
theorem bst_beta_pos (k : ℕ) : 0 < beta k := by unfold beta; positivity
theorem bst_beta_le {k : ℕ} (hk : 0 < k) : beta k ≤ 3/50 := by
  unfold beta; exact pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
theorem bst_ratio {k : ℕ} (hk : 0 < k) :
    1 ≤ ((k+1 : ℕ) : ℝ) / (k : ℝ) ∧ ((k+1 : ℕ) : ℝ) / (k : ℝ) ≤ 2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  constructor
  · rw [le_div_iff₀ (by linarith)]; linarith
  · rw [div_le_iff₀ (by linarith)]; linarith
theorem bst_rho_pos {k : ℕ} (hk : 0 < k) : 0 < rho k := by
  unfold rho
  have h1 := bst_ratio hk
  have h2 := bst_beta_le hk
  have h3 := (bst_beta_pos k).le
  nlinarith
theorem bst_rho_lt {k : ℕ} (hk : 0 < k) : rho k < 1 := by
  unfold rho
  have h1 := bst_ratio hk
  have h3 := bst_beta_pos k
  nlinarith
theorem bst_rho_le {k : ℕ} (hk : 0 < k) : rho k ≤ 1 - beta k := by
  unfold rho
  have h1 := bst_ratio hk
  have h3 := bst_beta_pos k
  nlinarith
theorem bst_log2_bound {k : ℕ} (hk : 0 < k) (n : ℕ) :
    Nat.log2 (k*n+1) + 1 ≤ (k+1) * logBound n := by
  unfold logBound
  set E := Nat.log2 (n+2) + 1
  have h1 : n + 2 < 2 ^ E := Nat.lt_log2_self
  have h2 : k < 2 ^ k := Nat.lt_two_pow_self
  have h3 : k * n + 1 < 2 ^ (k + E) := by
    rw [pow_add]
    calc k * n + 1 ≤ k * (n+2) := by nlinarith
      _ < k * 2 ^ E := Nat.mul_lt_mul_of_pos_left h1 hk
      _ ≤ 2 ^ k * 2 ^ E := Nat.mul_le_mul_right _ h2.le
  have h4 : Nat.log2 (k*n+1) < k + E := (Nat.log2_lt (by omega)).2 h3
  have hE : 1 ≤ E := by omega
  nlinarith
theorem bst_schedule_le {k : ℕ} (hk : 0 < k) (n : ℕ) :
    roundSchedule k n ≤ (2 * 50^k * (k+1)) * logBound n := by
  unfold roundSchedule
  have := bst_log2_bound hk n
  calc 2 * 50 ^ k * (Nat.log2 (k * n + 1) + 1) ≤ 2 * 50 ^ k * ((k+1) * logBound n) :=
        Nat.mul_le_mul_left _ this
    _ = _ := by ring
theorem bst_schedule_small {k : ℕ} (hk : 0 < k) (n : ℕ) :
    rho k ^ roundSchedule k n * (k : ℝ) * (n : ℝ) < 1 := by
  set L := Nat.log2 (k*n+1)
  have hL : k * n + 1 < 2 ^ (L+1) := Nat.lt_log2_self
  have hβ := bst_beta_pos k
  have hβ1 : beta k ≤ 1 := le_trans (bst_beta_le hk) (by norm_num)
  have hρ0 := (bst_rho_pos hk).le
  have hρ := bst_rho_le hk
  set T := roundSchedule k n
  have hβT : ((L:ℝ)+1) ≤ beta k * T := by
    have : beta k * (T:ℝ) = 2 * 3^k * ((L:ℝ)+1) := by
      simp only [T, roundSchedule, beta, L]
      push_cast
      rw [div_pow]
      field_simp
    rw [this]
    have : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
    have hL0 : (0:ℝ) ≤ (L:ℝ)+1 := by positivity
    nlinarith
  have hpow : rho k ^ T ≤ Real.exp (-(beta k * T)) := by
    calc rho k ^ T ≤ (1 - beta k) ^ T := pow_le_pow_left₀ hρ0 hρ T
      _ ≤ (Real.exp (-beta k)) ^ T := by
          apply pow_le_pow_left₀ (by linarith)
          have := Real.add_one_le_exp (-beta k); linarith
      _ = Real.exp (-(beta k * T)) := by rw [← Real.exp_nat_mul]; ring_nf
  have hexp : Real.exp (-(beta k * T)) ≤ Real.exp (-((L:ℝ)+1)) := Real.exp_le_exp.2 (by linarith)
  have hkn : ((k:ℝ) * n) < Real.exp ((L:ℝ)+1) := by
    have h2 : (2:ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
    have : ((k * n + 1 : ℕ) : ℝ) < ((2 ^ (L+1) : ℕ) : ℝ) := by exact_mod_cast hL
    push_cast at this
    calc (k:ℝ) * n < 2 ^ (L+1) := by linarith
      _ ≤ (Real.exp 1) ^ (L+1) := pow_le_pow_left₀ (by norm_num) h2 _
      _ = Real.exp ((L:ℝ)+1) := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have hkn0 : (0:ℝ) ≤ (k:ℝ) * n := by positivity
  calc rho k ^ T * (k:ℝ) * n = rho k ^ T * ((k:ℝ) * n) := by ring
    _ ≤ Real.exp (-((L:ℝ)+1)) * ((k:ℝ) * n) :=
        mul_le_mul_of_nonneg_right (le_trans hpow hexp) hkn0
    _ < Real.exp (-((L:ℝ)+1)) * Real.exp ((L:ℝ)+1) :=
        mul_lt_mul_of_pos_left hkn (Real.exp_pos _)
    _ = 1 := by rw [← Real.exp_add]; simp
theorem bst_rat_abs_le_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have h1 : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  have hd : (1:ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have : |(q.num : ℚ)| = (q.num.natAbs : ℚ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  calc |q| = |(q.num : ℚ) / q.den| := by rw [h1]
    _ = (q.num.natAbs : ℚ) / q.den := by
        rw [abs_div, abs_of_pos (by positivity : (0:ℚ) < q.den), this]
    _ ≤ _ := div_le_self (Nat.cast_nonneg _) hd
theorem bst_bits_lt (x L : ℕ) (h : x.bits.length ≤ L) : x < 2 ^ L := by
  rw [Nat.size_eq_bits_len] at h
  exact Nat.size_le.1 h
theorem bst_entry_bits {n m : ℕ} (k : ℕ) (B : Fin m → QMatrix n) (a : Fin m → ℚ) (M : ℕ)
    (hint : ∀ i, ∃ z : ℤ, ((k.factorial : ℕ) : ℚ) * a i = z) (hM : ∀ i, |a i| ≤ M)
    (L : ℕ) (hL : ∀ i u v, rationalBitSize (B i u v) ≤ L) (u v : Fin n) :
    (pencilEval B a u v).den < 2 ^ (Nat.size k.factorial + L * m) ∧
    (pencilEval B a u v).num.natAbs ≤ k.factorial * (2 ^ L) ^ m * (m * M * 2 ^ L) := by
  classical
  set q := pencilEval B a u v with hq
  have hqsum : q = ∑ i, a i * B i u v := by
    simp [hq, pencilEval, Matrix.sum_apply, Matrix.smul_apply]
  set P : ℕ := ∏ j, (B j u v).den with hP
  set D : ℕ := k.factorial * P with hD
  have hPpos : 0 < P := Finset.prod_pos (fun j _ => (B j u v).den_pos)
  have hDpos : 0 < D := Nat.mul_pos (Nat.factorial_pos k) hPpos
  have hterm : ∀ i, ∃ z : ℤ, ((k.factorial : ℕ) : ℚ) * a i * (P : ℚ) * B i u v = z := by
    intro i
    obtain ⟨c, hc⟩ := hint i
    refine ⟨c * (∏ j ∈ Finset.univ.erase i, ((B j u v).den : ℤ)) * (B i u v).num, ?_⟩
    rw [hP, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    push_cast
    rw [← Rat.den_mul_eq_num, ← hc]
    ring
  choose z hz using hterm
  set Z : ℤ := ∑ i, z i
  have hDq : (D : ℚ) * q = Z := by
    rw [hqsum, Finset.mul_sum]
    simp only [Z, Int.cast_sum, ← hz, hD]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hBi : ∀ i, |B i u v| ≤ (2:ℚ) ^ L := by
    intro i
    have h1 := bst_rat_abs_le_num (B i u v)
    have h2 : (B i u v).num.natAbs < 2 ^ L :=
      bst_bits_lt _ _ (le_trans (le_max_left _ _) (hL i u v))
    have : ((B i u v).num.natAbs : ℚ) ≤ (2:ℚ) ^ L := by exact_mod_cast h2.le
    linarith
  have hdenB : ∀ i, (B i u v).den ≤ 2 ^ L := fun i =>
    (bst_bits_lt _ _ (le_trans (le_max_right _ _) (hL i u v))).le
  have hPle : P ≤ (2 ^ L) ^ m := by
    have := Finset.prod_le_pow_card Finset.univ (fun j => (B j u v).den) (2 ^ L)
      (fun j _ => hdenB j)
    simpa using this
  have hDle : D ≤ k.factorial * (2 ^ L) ^ m := Nat.mul_le_mul_left _ hPle
  have hqabs : |q| ≤ m * M * 2 ^ L := by
    rw [hqsum]
    calc |∑ i, a i * B i u v| ≤ ∑ i, |a i * B i u v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (M : ℚ) * 2 ^ L := by
          apply Finset.sum_le_sum; intro i _
          rw [abs_mul]
          exact mul_le_mul (hM i) (hBi i) (abs_nonneg _) (by positivity)
      _ = m * M * 2 ^ L := by simp; ring
  have hZabs : (Z.natAbs : ℚ) ≤ D * (m * M * 2 ^ L) := by
    rw [Nat.cast_natAbs, Int.cast_abs, ← hDq, abs_mul, abs_of_pos (by exact_mod_cast hDpos)]
    exact mul_le_mul_of_nonneg_left hqabs (by positivity)
  have hZnat : Z.natAbs ≤ D * (m * M * 2 ^ L) := by exact_mod_cast hZabs
  have hqZ : q = Rat.divInt Z D := by
    rw [Rat.divInt_eq_div]
    field_simp
    push_cast
    linarith [hDq]
  have hden : q.den ≤ D := by
    have h1 := Rat.den_dvd Z D
    rw [← hqZ] at h1
    have : (q.den : ℤ) ≤ D := Int.le_of_dvd (by exact_mod_cast hDpos) h1
    exact_mod_cast this
  have hnum : q.num.natAbs ≤ Z.natAbs := by
    by_cases hZ : Z = 0
    · have : q = 0 := by rw [hqZ, hZ]; simp
      simp [this]
    · have h1 := Rat.num_dvd Z (by exact_mod_cast hDpos.ne' : (D:ℤ) ≠ 0)
      rw [← hqZ] at h1
      exact Nat.le_of_dvd (Int.natAbs_pos.2 hZ) (Int.natAbs_dvd_natAbs.2 h1)
  refine ⟨?_, ?_⟩
  · calc q.den ≤ D := hden
      _ ≤ k.factorial * (2 ^ L) ^ m := hDle
      _ < 2 ^ Nat.size k.factorial * (2 ^ L) ^ m :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (by positivity)
      _ = 2 ^ (Nat.size k.factorial + L * m) := by rw [pow_add, pow_mul]
  · calc q.num.natAbs ≤ Z.natAbs := hnum
      _ ≤ D * (m * M * 2 ^ L) := hZnat
      _ ≤ _ := Nat.mul_le_mul_right _ hDle
section E
variable {n m : ℕ} (k : ℕ) (B : Fin m → QMatrix n)
theorem bst_dir_bounds (hk : 0 < k) {b : Fin m → ℚ} (hb : b ∈ directionList k m) (i : Fin m) :
    (∃ z : ℤ, ((k.factorial : ℕ) : ℚ) * b i = z) ∧ |b i| ≤ k := by
  obtain ⟨C, d, -, hC⟩ := Aux.lemma_5_1_math k hk
  obtain ⟨-, hbd, -⟩ := hC m
  have h := hbd b (by simpa [directionFamily] using hb) i
  set q := b i
  constructor
  · obtain ⟨c, hc⟩ := Nat.dvd_factorial q.den_pos h.2
    refine ⟨c * q.num, ?_⟩
    rw [hc]; push_cast
    rw [← Rat.den_mul_eq_num]; ring
  · have := bst_rat_abs_le_num q
    have h2 : ((q.num.natAbs : ℕ) : ℚ) ≤ k := by exact_mod_cast h.1
    linarith
theorem bst_rep_iterate (hk : 0 < k) (j : ℕ) :
    ∃ a : Fin m → ℚ, iterateMatrix k B j = pencilEval B a ∧
      ∀ i, (∃ z : ℤ, ((k.factorial : ℕ) : ℚ) * a i = z) ∧ |a i| ≤ ((1 + j*n*k : ℕ) : ℚ) := by
  induction j with
  | zero =>
    simp only [iterateMatrix, initialMatrix]
    apply bst_firstMaxRank_prop (fun X => ∃ a : Fin m → ℚ, X = pencilEval B a ∧
      ∀ i, (∃ z : ℤ, ((k.factorial : ℕ) : ℚ) * a i = z) ∧ |a i| ≤ ((1 + 0*n*k : ℕ) : ℚ))
    · refine ⟨0, by simp [pencilEval], fun i => ⟨⟨0, by simp⟩, by simp⟩⟩
    · intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨e, -, rfl⟩ := hx
      refine ⟨_, rfl, fun i => ⟨⟨if e i then -(k.factorial : ℤ) else k.factorial, ?_⟩, ?_⟩⟩
      · unfold signValue; split_ifs <;> simp
      · unfold signValue; split_ifs <;> simp
  | succ j ih =>
    obtain ⟨a, ha, hab⟩ := ih
    simp only [iterateMatrix]
    rw [ha]
    unfold updateMatrix
    apply bst_firstMaxRank_prop (fun X => ∃ a : Fin m → ℚ, X = pencilEval B a ∧
      ∀ i, (∃ z : ℤ, ((k.factorial : ℕ) : ℚ) * a i = z) ∧ |a i| ≤ ((1 + (j+1)*n*k : ℕ) : ℚ))
    · refine ⟨0, by simp [pencilEval], fun i => ⟨⟨0, by simp⟩, by positivity⟩⟩
    · intro x hx
      simp only [List.mem_flatMap, List.mem_map] at hx
      obtain ⟨b, hb, y, hy, rfl⟩ := hx
      simp at hy
      obtain ⟨l, hl, rfl⟩ := hy
      refine ⟨fun i => a i + (l:ℚ) * b i, ?_, fun i => ?_⟩
      · unfold pencilEval
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [add_smul, mul_smul]
      · obtain ⟨⟨z1, hz1⟩, h1⟩ := hab i
        obtain ⟨⟨z2, hz2⟩, h2⟩ := bst_dir_bounds k hk hb i
        refine ⟨⟨z1 + l * z2, ?_⟩, ?_⟩
        · push_cast; rw [← hz1, ← hz2]; ring
        · have hl' : (l:ℚ) ≤ n := by exact_mod_cast (by omega : l ≤ n)
          have hl0 : (0:ℚ) ≤ l := by positivity
          calc |a i + (l:ℚ) * b i| ≤ |a i| + |(l:ℚ) * b i| := abs_add_le _ _
            _ = |a i| + l * |b i| := by rw [abs_mul, abs_of_nonneg hl0]
            _ ≤ ((1 + j*n*k : ℕ) : ℚ) + n * k := by
                have : (l:ℚ) * |b i| ≤ n * k :=
                  mul_le_mul hl' h2 (abs_nonneg _) (by positivity)
                linarith
            _ = ((1 + (j+1)*n*k : ℕ) : ℚ) := by push_cast; ring
theorem bst_bits_final (hk : 0 < k) (T : ℕ) (hT : 1 ≤ T) (L : ℕ)
    (hL : ∀ i u v, rationalBitSize (B i u v) ≤ L) (u v : Fin n) :
    rationalBitSize (iterateMatrix k B T u v) ≤
      (Nat.size k.factorial + k + 2) * (m*L + m*T + logBound (m*n)) := by
  obtain ⟨a, ha, hab⟩ := bst_rep_iterate k B hk T
  set M := 1 + T*n*k
  have hlb : 1 ≤ logBound (m*n) := by unfold logBound; omega
  set K := Nat.size k.factorial
  rw [ha]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : pencilEval B a u v = 0 := by simp [pencilEval]
    rw [this]
    unfold rationalBitSize
    have h0 : 1 ≤ logBound 0 := by unfold logBound; omega
    simp
    nlinarith
  obtain ⟨hden, hnum⟩ := bst_entry_bits k B a M (fun i => (hab i).1) (fun i => (hab i).2) L hL u v
  set q := pencilEval B a u v
  have hnlt : n + 1 ≤ 2 ^ logBound (m*n) := by
    have : m * n + 2 < 2 ^ logBound (m*n) := Nat.lt_log2_self
    have : n ≤ m * n := Nat.le_mul_of_pos_left n hm
    omega
  have hMlt : M < 2 ^ T * 2 ^ logBound (m*n) * 2 ^ k := by
    have hT2 : T + 1 ≤ 2 ^ T := Nat.lt_two_pow_self
    have hk2 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    calc M < (T+1) * (n+1) * (k+1) := by simp only [M]; nlinarith
      _ ≤ 2 ^ T * 2 ^ logBound (m*n) * 2 ^ k :=
          Nat.mul_le_mul (Nat.mul_le_mul hT2 hnlt) hk2
  have hmlt : m < 2 ^ m := Nat.lt_two_pow_self
  have hRHS : K + L*m + (L + m + T + logBound (m*n) + k) ≤
      (K + k + 2) * (m*L + m*T + logBound (m*n)) := by
    have h1 : L ≤ m * L := Nat.le_mul_of_pos_left L hm
    have h2 : m ≤ m * T := Nat.le_mul_of_pos_right m hT
    have h3 : T ≤ m * T := Nat.le_mul_of_pos_left T hm
    have h4 : K + k ≤ (K + k) * (m*L + m*T + logBound (m*n)) := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  have hnum2 : q.num.natAbs < 2 ^ (K + L*m + (L + m + T + logBound (m*n) + k)) := by
    have hpos : 0 < k.factorial * (2 ^ L) ^ m := by positivity
    calc q.num.natAbs ≤ k.factorial * (2 ^ L) ^ m * (m * M * 2 ^ L) := hnum
      _ < k.factorial * (2 ^ L) ^ m * (2 ^ m * (2 ^ T * 2 ^ logBound (m*n) * 2 ^ k) * 2 ^ L) := by
          apply Nat.mul_lt_mul_of_pos_left _ hpos
          apply Nat.mul_lt_mul_of_pos_right _ (by positivity)
          exact Nat.mul_lt_mul'' hmlt hMlt
      _ ≤ 2 ^ K * (2 ^ L) ^ m * (2 ^ m * (2 ^ T * 2 ^ logBound (m*n) * 2 ^ k) * 2 ^ L) := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; exact (Nat.lt_size_self _).le
      _ = 2 ^ (K + L*m + (L + m + T + logBound (m*n) + k)) := by
          rw [← pow_mul]; simp only [← pow_add]; ring_nf
  unfold rationalBitSize
  rw [Nat.size_eq_bits_len, Nat.size_eq_bits_len]
  apply max_le
  · exact le_trans (Nat.size_le.2 hnum2) hRHS
  · exact le_trans (Nat.size_le.2 (lt_of_lt_of_le hden (Nat.pow_le_pow_right (by norm_num) (by omega)))) hRHS
end E
end CommutativeRankNC.Approximation
open CommutativeRankNC.Approximation in
theorem solution (k : ℕ) (hk : 0 < k) :
    0 < rho k ∧ rho k < 1 ∧ ∃ C : ℕ, 0 < C ∧ ∀ n : ℕ,
      roundSchedule k n ≤ C * logBound n ∧
      rho k ^ roundSchedule k n * (k : ℝ) * (n : ℝ) < 1 ∧
      ∀ (m : ℕ) (B : Fin m → QMatrix n),
        (iterateMatrix k B (roundSchedule k n)) ∈ matrixSpace B ∧
        (k : ℝ) / ((k : ℝ)+1) * (commutativeRank B : ℝ) ≤
          ((iterateMatrix k B (roundSchedule k n)).rank : ℝ) ∧
        (∀ j, (iterateMatrix k B j).rank ≤ (iterateMatrix k B (j+1)).rank) ∧
        ∀ L : ℕ, (∀ i u v, rationalBitSize (B i u v) ≤ L) →
          ∀ u v, rationalBitSize (iterateMatrix k B (roundSchedule k n) u v) ≤
            C * (m*L + m*roundSchedule k n + logBound (m*n)) := by
  refine ⟨bst_rho_pos hk, bst_rho_lt hk,
    2 * 50^k * (k+1) + (Nat.size k.factorial + k + 2), by positivity, fun n => ?_⟩
  have hT1 : 1 ≤ roundSchedule k n := by
    unfold roundSchedule; have : 1 ≤ 50 ^ k := Nat.one_le_pow _ _ (by norm_num); nlinarith
  refine ⟨le_trans (bst_schedule_le hk n) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)),
    bst_schedule_small hk n, fun m B => ⟨bst_iterate_mem k B _,
      bst_final k B hk (bst_rho_pos hk).le _ (bst_schedule_small hk n),
      bst_iterate_mono k B, fun L hL u v => ?_⟩⟩
  exact le_trans (bst_bits_final k B hk _ hT1 L hL u v)
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
