-- Prove2me | solution 1 for P07BlockDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-17T01:57:09.477334+00:00
-- url     : https://prove2.me/submissions/0eed75ed-c414-4682-a3ee-86eb8c6496e4

import Definitions.hex_46.hex_1c.Def_P07BlockCore

set_option autoImplicit false

namespace P07BlockBridge

private theorem filtered_sdiff_eq (p : Fin 8 → Prop) [DecidablePred p]
    (input output : Support) :
    (output.filter p) \ (input.filter p) = (output \ input).filter p := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨ho, hp⟩, hn⟩
    exact ⟨⟨ho, fun hi => hn ⟨hi, hp⟩⟩, hp⟩
  · rintro ⟨⟨ho, hn⟩, hp⟩
    exact ⟨⟨ho, hp⟩, fun hh => hn hh.1⟩

private theorem filtered_card_add (p : Fin 8 → Prop) [DecidablePred p]
    {input output : Support} (h : input ⊆ output) :
    (output.filter p).card = (input.filter p).card + ((output \ input).filter p).card := by
  have hs : input.filter p ⊆ output.filter p := Finset.filter_subset_filter p h
  have hc := Finset.card_sdiff_add_card_eq_card hs
  rw [filtered_sdiff_eq p input output] at hc
  omega

/-- Every nonzero entry of the real multiplication matrix advances both lane
    degrees by exactly two. This is the support statement for the nine block
    decomposition; it is not a claim about the block ranks or their sum. -/
theorem multiplication_support (f : Support → F2) (hf : Pure22 f)
    (output input : Support)
    (hne : multiplication f output input ≠ 0) :
    leftDegree output = leftDegree input + 2 ∧
      rightDegree output = rightDegree input + 2 := by
  unfold multiplication P07GlobalUpper.multiplication at hne
  split_ifs at hne with hcond
  · rcases hcond with ⟨hsub, _⟩
    have hcoeff : f (output \ input) ≠ 0 := hne
    rcases hf (output \ input) hcoeff with ⟨hleft, hright⟩
    have hleftAdd := filtered_card_add inLeftLane hsub
    have hrightAdd := filtered_card_add (fun i => ¬ inLeftLane i) hsub
    constructor
    · dsimp [leftDegree] at hleft hleftAdd ⊢
      simpa only [hleft] using hleftAdd
    · dsimp [rightDegree] at hright hrightAdd ⊢
      simpa only [hright] using hrightAdd
  · exact (hne rfl).elim

end P07BlockBridge


/-!
An upper bound for the actual square-zero multiplication matrix in the
pure (2,2) case. The proof decomposes it into nine bidegree blocks and bounds
each block by its numbers of rows and columns. It does not establish the
claimed rank spectrum, its realizations, or its connection to the separate
computational matrix-classification surrogate.
-/

namespace P07RankUpper

open scoped BigOperators
open P07BlockBridge

noncomputable section


/-- Rank is subadditive for matrices over the fixed field. -/
theorem rank_add_le {A B : Type*} [Fintype A] [Fintype B]
    (M N : Matrix A B F) : (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

/-- The rank of a finite sum is bounded by the sum of the ranks. -/
theorem rank_sum_le {A B G : Type*} [Fintype A] [Fintype B]
    (s : Finset G) (M : G → Matrix A B F) :
    (∑ g ∈ s, M g).rank ≤ ∑ g ∈ s, (M g).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert g s hg ih =>
      rw [Finset.sum_insert hg, Finset.sum_insert hg]
      exact (rank_add_le (M g) (∑ h ∈ s, M h)).trans (Nat.add_le_add_left ih _)

/-- An individual block has rank at most either its nonzero row count or
its nonzero column count. -/
theorem rank_le_row_col_support {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A B F) (rows : Finset A) (cols : Finset B)
    (hrows : ∀ a, a ∉ rows → ∀ b, M a b = 0)
    (hcols : ∀ b, b ∉ cols → ∀ a, M a b = 0) :
    M.rank ≤ min rows.card cols.card := by
  classical
  apply le_min
  · apply Matrix.rank_le_card_of_support_subset M rows
    intro a ha
    by_contra hnot
    apply ha
    funext b
    exact hrows a hnot b
  · have hr : (Matrix.transpose M).rank ≤ cols.card := by
      apply Matrix.rank_le_card_of_support_subset (Matrix.transpose M) cols
      intro b hb
      by_contra hnot
      apply hb
      funext a
      exact hcols b hnot a
    simpa using hr

theorem block_rank_le (f : Support → F) (hf : Pure22 f) (g : Fin 3 × Fin 3) :
    (block f g).rank ≤ min (grade (g.1.val + 2) (g.2.val + 2)).card
      (grade g.1.val g.2.val).card := by
  apply rank_le_row_col_support
  · intro output hout input
    by_contra hne
    have hg : leftDegree input = g.1.val ∧ rightDegree input = g.2.val := by
      by_contra hh
      simp [block, hh] at hne
    have hm : multiplication f output input ≠ 0 := by
      simpa [block, hg] using hne
    have hs := multiplication_support f hf output input hm
    have hmem : output ∈ grade (g.1.val + 2) (g.2.val + 2) := by
      simp [grade, hs, hg]
    exact hout hmem
  · intro input hinput output
    have hg : ¬ (leftDegree input = g.1.val ∧ rightDegree input = g.2.val) := by
      simpa [grade] using hinput
    simp [block, hg]

theorem left_degree_le_four (s : Support) : leftDegree s ≤ 4 := by
  calc
    leftDegree s ≤ ((Finset.univ : Finset (Fin 8)).filter inLeftLane).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = 4 := by decide

theorem right_degree_le_four (s : Support) : rightDegree s ≤ 4 := by
  calc
    rightDegree s ≤ ((Finset.univ : Finset (Fin 8)).filter fun i => ¬ inLeftLane i).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    _ = 4 := by decide

/-- The actual multiplication matrix is the sum of the nine input-bidegree
blocks; entries with either input degree above two must be zero. -/
theorem multiplication_eq_sum_blocks (f : Support → F) (hf : Pure22 f) :
    multiplication f = ∑ g : Fin 3 × Fin 3, block f g := by
  classical
  funext output input
  change multiplication f output input =
    ∑ g : Fin 3 × Fin 3, block f g output input
  by_cases hm : multiplication f output input = 0
  · simp [block, hm]
  · obtain ⟨hl, hr⟩ := multiplication_support f hf output input hm
    have hlo := left_degree_le_four output
    have hro := right_degree_le_four output
    have hli : leftDegree input < 3 := by omega
    have hri : rightDegree input < 3 := by omega
    let target : Fin 3 × Fin 3 := (⟨leftDegree input, hli⟩, ⟨rightDegree input, hri⟩)
    rw [Finset.sum_eq_single target]
    · simp [block, target]
    · intro g _ hg
      have hn : ¬ (leftDegree input = g.1.val ∧ rightDegree input = g.2.val) := by
        intro h
        apply hg
        apply Prod.ext <;> apply Fin.ext <;> simp [target] <;> omega
      simp [block, hn]
    · simp

/-- The sum of the row/column size bounds for the nine bidegree blocks. -/
theorem block_size_sum :
    (∑ g : Fin 3 × Fin 3,
      min (grade (g.1.val + 2) (g.2.val + 2)).card
        (grade g.1.val g.2.val).card) = 46 := by
  decide

/-- Every pure (2,2) quartic on the actual eight-variable square-zero algebra
has multiplication rank at most 46. No rank-realization claim is made. -/
theorem pure22_actual_rank_le_46 (f : Support → F) (hf : Pure22 f) :
    (multiplication f).rank ≤ 46 := by
  rw [multiplication_eq_sum_blocks f hf]
  calc
    (∑ g : Fin 3 × Fin 3, block f g).rank ≤
        ∑ g : Fin 3 × Fin 3, (block f g).rank := rank_sum_le _ _
    _ ≤ ∑ g : Fin 3 × Fin 3,
        min (grade (g.1.val + 2) (g.2.val + 2)).card
          (grade g.1.val g.2.val).card :=
      Finset.sum_le_sum (fun g _ => block_rank_le f hf g)
    _ = 46 := block_size_sum

end

end P07RankUpper


/-!
Exact block-rank decomposition for the actual square-zero multiplication
operator. This theorem alone does not prove the independent surrogate rank
classification or identify its matrices with these blocks.
-/

namespace P07RankExact

open scoped BigOperators
open P07BlockBridge P07RankUpper

noncomputable section

abbrev F := ZMod 2
abbrev G := Fin 3 × Fin 3

/-- Every image of an input-bidegree block is supported on its corresponding
output bidegree. -/
theorem block_image_supported (f : Support → F) (hf : Pure22 f) (g : G)
    (v : Support → F) (hv : v ∈ (block f g).mulVecLin.range)
    (out : Support)
    (hout : ¬ (leftDegree out = g.1.val + 2 ∧ rightDegree out = g.2.val + 2)) :
    v out = 0 := by
  obtain ⟨x, rfl⟩ := hv
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro input _
  have hb : block f g out input = 0 := by
    by_contra hn
    have hi : leftDegree input = g.1.val ∧ rightDegree input = g.2.val := by
      by_contra hnot
      simp [block, hnot] at hn
    have hm : multiplication f out input ≠ 0 := by simpa [block, hi] using hn
    have hs := multiplication_support f hf out input hm
    apply hout
    omega
  simp [hb]

/-- Restricting an input vector to one bidegree realizes that block's image
inside the image of the full multiplication matrix. -/
theorem block_range_le_full (f : Support → F) (g : G) :
    (block f g).mulVecLin.range ≤ (multiplication f).mulVecLin.range := by
  intro v hv
  obtain ⟨x, rfl⟩ := hv
  let restricted : Support → F := fun input =>
    if leftDegree input = g.1.val ∧ rightDegree input = g.2.val then x input else 0
  refine ⟨restricted, ?_⟩
  funext out
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro input _
  by_cases hgrade : leftDegree input = g.1.val ∧ rightDegree input = g.2.val <;>
    simp [block, restricted, hgrade]

abbrev BlockImage (f : Support → F) (g : G) := (block f g).mulVecLin.range

/-- Add the nine independently chosen block-image vectors. -/
def combine (f : Support → F) : (∀ g : G, BlockImage f g) →ₗ[F] (Support → F) where
  toFun x := ∑ g : G, (x g).val
  map_add' x y := by
    funext out
    simp [Finset.sum_add_distrib]
  map_smul' a x := by
    funext out
    simp [Finset.mul_sum]

theorem combine_injective (f : Support → F) (hf : Pure22 f) :
    Function.Injective (combine f) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  have hx0 := LinearMap.mem_ker.mp hx
  simp only [Submodule.mem_bot]
  funext g
  apply Subtype.ext
  funext out
  by_cases ho : leftDegree out = g.1.val + 2 ∧ rightDegree out = g.2.val + 2
  · have hsum : (∑ j : G, (x j).val out) = 0 := by
      simpa [combine] using congrFun hx0 out
    rw [Finset.sum_eq_single g] at hsum
    · exact hsum
    · intro j _ hj
      apply block_image_supported f hf j (x j).val (x j).property out
      intro hjout
      apply hj
      apply Prod.ext <;> apply Fin.ext
      · omega
      · omega
    · simp
  · exact block_image_supported f hf g (x g).val (x g).property out ho

theorem combine_range_le_full (f : Support → F) :
    (combine f).range ≤ (multiplication f).mulVecLin.range := by
  intro v hv
  obtain ⟨x, rfl⟩ := hv
  change (∑ g : G, (x g).val) ∈ (multiplication f).mulVecLin.range
  apply Submodule.sum_mem
  intro g _
  exact block_range_le_full f g (x g).property

/-- The rank of actual multiplication is exactly the sum of the nine actual
bidegree block ranks, with no finite enumeration of quartics. -/
theorem actual_rank_eq_sum_blocks (f : Support → F) (hf : Pure22 f) :
    (multiplication f).rank = ∑ g : G, (block f g).rank := by
  apply le_antisymm
  · rw [multiplication_eq_sum_blocks f hf]
    exact rank_sum_le _ _
  · have h := Submodule.finrank_mono (combine_range_le_full f)
    rw [LinearMap.finrank_range_of_inj (combine_injective f hf), Module.finrank_pi_fintype] at h
    exact h

end
end P07RankExact

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace P07BlockRank
abbrev F2 := ZMod 2
variable {m n p q : Type} [Fintype m] [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq m] [DecidableEq n] [DecidableEq p] [DecidableEq q]

def submoduleProductEquiv {V W : Type} [AddCommGroup V] [AddCommGroup W]
    [Module F2 V] [Module F2 W] (U : Submodule F2 V) (T : Submodule F2 W) :
    (U.prod T) ≃ₗ[F2] U × T where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun x := ⟨(x.1.1, x.2.1), x.1.2, x.2.2⟩
  left_inv x := by cases x; rfl
  right_inv x := by cases x; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_block_diagonal (A : Matrix m n F2) (B : Matrix p q F2) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let bin := (Pi.basisFun F2 n).prod (Pi.basisFun F2 q)
  let bout := (Pi.basisFun F2 m).prod (Pi.basisFun F2 p)
  have hmat : LinearMap.toMatrix bin bout (A.mulVecLin.prodMap B.mulVecLin) =
      Matrix.fromBlocks A 0 0 B := by
    ext (i | i) (j | j) <;> simp [bin, bout, LinearMap.toMatrix_apply]
  rw [← hmat, Matrix.rank_eq_finrank_range_toLin _ bout bin, Matrix.toLin_toMatrix]
  rw [LinearMap.range_prodMap]
  calc
    _ = Module.finrank F2 (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) :=
      (submoduleProductEquiv _ _).finrank_eq
    _ = A.rank + B.rank := by rw [Module.finrank_prod]; rfl

end P07BlockRank


/-! Removing known-zero rows and columns preserves the rank of a finite
matrix. This connects full bidegree blocks to smaller explicit matrices. -/

namespace P07SupportRank

open P07BlockBridge P07RankUpper

noncomputable section


/-- Exact compression to explicit row and column supports. -/
theorem rank_eq_supported_submatrix {A B : Type} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (M : Matrix A B F)
    (rows : Finset A) (cols : Finset B)
    (hrows : ∀ a, a ∉ rows → ∀ b, M a b = 0)
    (hcols : ∀ b, b ∉ cols → ∀ a, M a b = 0) :
    M.rank = (M.submatrix (fun a : {a // a ∈ rows} => a.val)
      (fun b : {b // b ∈ cols} => b.val)).rank := by
  classical
  let compressed : Matrix {a // a ∈ rows} {b // b ∈ cols} F :=
    M.submatrix Subtype.val Subtype.val
  let extended : Matrix (Unit ⊕ {a // a ∈ rows}) (Unit ⊕ {b // b ∈ cols}) F :=
    Matrix.fromBlocks 0 0 0 compressed
  let pickRow : A → Unit ⊕ {a // a ∈ rows} :=
    fun a => if h : a ∈ rows then .inr ⟨a, h⟩ else .inl ()
  let pickCol : B → Unit ⊕ {b // b ∈ cols} :=
    fun b => if h : b ∈ cols then .inr ⟨b, h⟩ else .inl ()
  have heq : M = extended.submatrix pickRow pickCol := by
    ext a b
    by_cases ha : a ∈ rows <;> by_cases hb : b ∈ cols <;>
      simp [extended, compressed, pickRow, pickCol, ha, hb, hrows, hcols]
  apply le_antisymm
  · have hi := Matrix.rank_submatrix_le extended pickRow pickCol
    rw [← heq] at hi
    have hblock : extended.rank = compressed.rank := by
      change (Matrix.fromBlocks (0 : Matrix Unit Unit F) 0 0 compressed).rank = _
      have hdiag := P07BlockRank.rank_block_diagonal (0 : Matrix Unit Unit F) compressed
      simpa only [Matrix.rank_zero, zero_add] using hdiag
    rw [hblock] at hi
    exact hi
  · exact Matrix.rank_submatrix_le M Subtype.val Subtype.val

theorem block_rank_eq_compressed (f : Support → F) (hf : Pure22 f)
    (g : Fin 3 × Fin 3) : (block f g).rank = (compressedBlock f g).rank := by
  apply rank_eq_supported_submatrix
  · intro output hout input
    by_contra hne
    have hg : leftDegree input = g.1.val ∧ rightDegree input = g.2.val := by
      by_contra hh
      simp [block, hh] at hne
    have hm : multiplication f output input ≠ 0 := by
      simpa [block, hg] using hne
    have hs := multiplication_support f hf output input hm
    have hmem : output ∈ grade (g.1.val + 2) (g.2.val + 2) := by
      simp [grade, hs, hg]
    exact hout hmem
  · intro input hinput output
    have hg : ¬ (leftDegree input = g.1.val ∧ rightDegree input = g.2.val) := by
      simpa [grade] using hinput
    simp [block, hg]

/-- The full 256×256 operator's rank is exactly the sum of nine compressed
actual bidegree matrices. -/
theorem actual_rank_eq_compressed_sum (f : Support → F) (hf : Pure22 f) :
    (multiplication f).rank = ∑ g : Fin 3 × Fin 3, (compressedBlock f g).rank := by
  rw [P07RankExact.actual_rank_eq_sum_blocks f hf]
  apply Finset.sum_congr rfl
  intro g _
  exact block_rank_eq_compressed f hf g

end
end P07SupportRank

open P07BlockBridge P07RankUpper P07SupportRank
open scoped BigOperators

theorem solution :
  (∀ f : Support → ZMod 2, Pure22 f →
    (multiplication f).rank = ∑ g : Fin 3 × Fin 3, (block f g).rank) ∧
  (∀ f : Support → ZMod 2, Pure22 f → ∀ g : Fin 3 × Fin 3,
    (block f g).rank = (compressedBlock f g).rank) := by
  constructor
  · exact P07RankExact.actual_rank_eq_sum_blocks
  · exact P07SupportRank.block_rank_eq_compressed
