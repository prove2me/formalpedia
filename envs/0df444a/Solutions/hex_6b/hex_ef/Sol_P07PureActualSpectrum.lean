-- Prove2me | solution 1 for P07PureActualSpectrum
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-15T01:09:05.67982+00:00
-- url     : https://prove2.me/submissions/893fdfc7-dc39-4f8e-b447-6c7810b86866

module
public import Definitions.hex_a2.hex_f8.Def_P07PureFinal
@[expose] public section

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

theorem P07BlockProofInternal :
  (∀ f : Support → ZMod 2, Pure22 f →
    (multiplication f).rank = ∑ g : Fin 3 × Fin 3, (block f g).rank) ∧
  (∀ f : Support → ZMod 2, Pure22 f → ∀ g : Fin 3 × Fin 3,
    (block f g).rank = (compressedBlock f g).rank) := by
  constructor
  · exact P07RankExact.actual_rank_eq_sum_blocks
  · exact P07SupportRank.block_rank_eq_compressed

#print axioms P07BlockProofInternal

theorem P07BlockDecomposition :
  (∀ f : P07BlockBridge.Support → ZMod 2, P07BlockBridge.Pure22 f →
    (P07BlockBridge.multiplication f).rank = Finset.univ.sum (fun g : Fin 3 × Fin 3 => (P07RankUpper.block f g).rank)) ∧
  (∀ f : P07BlockBridge.Support → ZMod 2, P07BlockBridge.Pure22 f → ∀ g : Fin 3 × Fin 3,
    (P07RankUpper.block f g).rank = (P07SupportRank.compressedBlock f g).rank) := P07BlockProofInternal

#print axioms P07BlockDecomposition

set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
namespace PlaneProof
open Module
abbrev Sp := Submodule K V
variable {p s n m : ℕ}
def full : ℕ := (1 <<< lanes) - 1

def high (k : ℕ) := let p := 1 <<< k; (full / ((1 <<< p) + 1)) <<< p

def val (s x : ℕ) := bv (x.testBit s)

theorem full_one (hs : s < lanes) : full.testBit s = true := by
  simp [full,Nat.shiftLeft_eq,Nat.testBit_two_pow_sub_one,hs]

theorem iffBit {x y : ℕ} (h : x.testBit s = y.testBit s) : val s x = val s y := by
  exact congrArg bv h

theorem val_zero : val s 0 = 0 := by simp [val,bv]

theorem twice (z : K) : z + z = 0 := (show ∀ x : K, x+x=0 by decide) z

theorem vxor (x y : ℕ) : val s (x ^^^ y) = val s x + val s y := by
  unfold val;rw [Nat.testBit_xor]
  exact (show ∀ x y : Bool, bv (x ^^ y) = bv x+bv y by decide) _ _

/-- Recurrence used to verify that the geometric mask really tabulates
    bit j of every suffix. -/
def pattern (j : ℕ) : ℕ → ℕ
 | 0 => 0
 | q+1 => if j = q then (2^(2^q)-1) <<< (2^q) else
     pattern j q ||| (pattern j q <<< (2^q))

theorem below_hi {x i : ℕ} (h : x < 2^i) : x.testBit i = false := Nat.testBit_lt_two_pow h

theorem lowflip (i x : ℕ) (h : x.testBit i = false) : x ^^^ 2^i = 2^i+x := by
  induction i generalizing x with
  | zero =>
    apply Nat.eq_of_testBit_eq;intro j
    rw [Nat.testBit_xor,Nat.testBit_two_pow]
    rw [Nat.testBit_zero] at h
    have he : x % 2 ≠ 1 := of_decide_eq_false h
    cases j with
    | zero => simp only [Nat.testBit_zero,pow_zero,decide_true,h];simp;omega
    | succ j => simp only [Nat.testBit_succ,pow_zero,Nat.zero_ne_add_one,decide_false,Bool.xor_false];
                rw [show (1+x)/2=x/2 by omega]
  | succ i ih =>
    rw [Nat.testBit_succ] at h
    apply Nat.eq_of_testBit_eq;intro j
    rw [Nat.testBit_xor,Nat.testBit_two_pow,pow_succ']
    cases j with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ,Nat.testBit_succ,Nat.mul_add_div (by decide : 2>0)]
      rw [← ih _ h,Nat.testBit_xor,Nat.testBit_two_pow];simp

theorem upperBit {i x : ℕ} (lo : 2^i ≤ x) (hi : x < 2^(i+1)) : x.testBit i = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have : x / 2^i = 1 := Nat.div_eq_of_lt_le (by simpa) (by rw [pow_succ'] at hi;exact hi)
  simp [this]

theorem tabHigh (j d x : ℕ) : (pattern j d).testBit x = (decide (x < 2^d) && x.testBit j) := by
  induction d generalizing x with
  | zero =>
    by_cases hx : x < 1
    · have : x = 0 := by omega
      simp [this,pattern]
    · simp [pattern,hx]
  | succ d ih =>
    rw [pattern];split
    next ej =>
      subst j
      rw [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one]
      by_cases hx : 2^d ≤ x
      · by_cases hh : x < 2^(d+1)
        · have := upperBit hx hh
          rw [pow_succ] at hh ⊢
          simp [hx,hh,this,show x-2^d < 2^d by omega]
        · rw [pow_succ] at hh ⊢;simp [hh,show ¬x-2^d < 2^d by omega]
      · simp [hx,below_hi (lt_of_not_ge hx)]
    next ne =>
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih]
      rw [pow_succ]
      by_cases hx : 2^d ≤ x
      · by_cases hh : x < 2^d*2
        · have lh : x-2^d < 2^d := by omega
          have he : x.testBit j = (x-2^d).testBit j := by
            have eq := lowflip d (x-2^d) (below_hi lh)
            rw [Nat.add_sub_cancel' hx] at eq
            have ee := congrArg (fun y => y.testBit j) eq.symm
            simpa [Nat.testBit_xor,Ne.symm ne] using ee
          simp [hx,hh,lh,he,not_lt.mpr hx]
        · simp [hh,not_lt.mpr hx,show ¬x-2^d < 2^d by omega]
      · simp [hx,show x < 2^d by omega,show x < 2^d*2 by omega]

theorem highRight (j : ℕ) (hj : j < 18) (hs : s < lanes) : (high j).testBit s = s.testBit j := by
  have checked : ∀ i : Fin 18, high i.val = pattern i.val 18 := by decide +kernel
  have eq : high j = pattern j 18 := checked ⟨j,hj⟩
  rw [eq,tabHigh,decide_eq_true (show s < 2^18 from hs),Bool.true_and]
def update (p q : Vec) : Vec × Vec :=
  let h := q.headD 0
  let z := full ^^^ h
  let t := z ||| p.headD 0
  let b := List.zipWith (fun x y => y ^^^ ((x ^^^ y) &&& z)) p q
  let r := List.zipWith (fun x y => (h &&& x) ^^^ (t &&& y)) p.tail q.tail
  (b, r)

def echelon (a : Grid) (n : Nat) : Vec :=
  match n with
  | 0 => []
  | n+1 =>
    let step := a.foldl (fun (st : Vec × Grid) q =>
      let u := update st.1 q
      (u.1, u.2 :: st.2)) (List.replicate (n+1) 0, [])
    step.1.headD 0 :: echelon step.2 n


def row (s : ℕ) (r : Vec) : V := fun i => val s (r.getD i 0)

def Space (s : ℕ) (a : Grid) : Sp := Submodule.span K (row s '' {x | x ∈ a})

theorem finiteRows (s : ℕ) (a : Grid) : Module.Finite K (Space s a) :=
  Module.Finite.span_of_finite K ((List.finite_toSet a).image _)

def within (s : ℕ) (W : Sp) (a : Grid) := ∀ q ∈ a, row s q ∈ W

theorem spaceLE (W : Sp) (a : Grid) : Space s a ≤ W ↔ within s W a := by
  rw [Space,Submodule.span_le]
  exact ⟨fun h q hq => h ⟨q,hq,rfl⟩, fun h _ ⟨q,hq,e⟩ => e ▸ h q hq⟩

def lift0 : V →ₗ[K] V where
  toFun f i := Nat.casesOn i 0 f
  map_add' f g := by funext j;cases j <;> rfl
  map_smul' c f := by funext j;cases j <;> simp

theorem lift_inj : Function.Injective lift0 := by
  intro a b eq;funext j;exact congrFun eq (j+1)

theorem row0 (v : Vec) : row s (0::v) = lift0 (row s v) := by
  funext i;cases i with
  | zero => exact val_zero
  | succ j => rfl

theorem zrow (n : ℕ) : row s (List.replicate n 0) = 0 := by
  funext i
  simp only [row,List.getD_eq_getElem?_getD,List.getElem?_replicate]
  split <;> exact val_zero

theorem hd (v : Vec) : v.getD 0 0 = v.headD 0 := by cases v <;> rfl

theorem zipD {p q : Vec} (h : p.length = q.length) (f : ℕ → ℕ → ℕ) (zero : f 0 0 = 0) (i : ℕ) :
    (List.zipWith f p q).getD i 0 = f (p.getD i 0) (q.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_zipWith]
  by_cases hi : i < p.length
  · simp [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (show i < q.length by omega)]
  · simp [List.getElem?_eq_none (show p.length ≤ i by omega),List.getElem?_eq_none (show q.length ≤ i by omega),zero]

def usable (s : ℕ) (p : Vec) := (p.headD 0).testBit s = false → row s p = 0

theorem update_pair {p q : Vec} (hs : s < lanes) (h : p.length = q.length)
    (hc : usable s p) :
    usable s (update p q).1 ∧
    ∀ W : Sp, (row s (update p q).1 ∈ W ∧ lift0 (row s (update p q).2) ∈ W) ↔
      (row s p ∈ W ∧ row s q ∈ W) := by
  have a (i : ℕ) : ((update p q).1.getD i 0).testBit s =
      if (q.headD 0).testBit s then (q.getD i 0).testBit s else (p.getD i 0).testBit s := by
    unfold update
    dsimp only
    rw [zipD h _ (by simp)]
    simp only [Nat.testBit_and,Nat.testBit_xor,full_one hs]
    cases (q.headD 0).testBit s <;> simp [Bool.xor_left_comm]
  have b (i : ℕ) : ((update p q).2.getD i 0).testBit s =
      (((q.headD 0).testBit s && (p.getD (i+1) 0).testBit s) ^^
       (((!(q.headD 0).testBit s) || (p.headD 0).testBit s) && (q.getD (i+1) 0).testBit s)) := by
    unfold update
    dsimp only
    rw [zipD (show p.tail.length = q.tail.length by simp [h]) _ (by simp)]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_tail,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,full_one hs]
    simp
  cases hq : (q.headD 0).testBit s with
  | false =>
    have e : row s (update p q).1 = row s p := by
      funext i;exact iffBit (by rw [a,hq];rfl)
    have f : lift0 (row s (update p q).2) = row s q := by
      funext i;cases i with
      | zero => change (0:K) = val s (q.getD 0 0);rw [hd,val,hq];rfl
      | succ j => exact iffBit (by rw [b,hq];simp)
    refine ⟨?_,fun W => by rw [e,f]⟩
    intro z;apply e.trans;apply hc
    have t := a 0;rw [hd,hq,hd,hd] at t
    exact (show (p.headD 0).testBit s = (List.headD (update p q).1 0).testBit s from t.symm).trans z
  | true =>
    have e : row s (update p q).1 = row s q := by
      funext i;exact iffBit (by rw [a,hq];rfl)
    constructor
    · intro z;have t := a 0;rw [hd,hq,hd] at t;rw [z,hq] at t;contradiction
    · intro W
      cases hp : (p.headD 0).testBit s with
      | false =>
        have f : lift0 (row s (update p q).2) = row s p := by
          funext i;cases i with
          | zero => change (0:K) = val s (p.getD 0 0);rw [hd,val,hp];rfl
          | succ j => exact iffBit (by rw [b,hq,hp];simp)
        rw [e,f,and_comm]
      | true =>
        have f : lift0 (row s (update p q).2) = row s p + row s q := by
          funext i;cases i with
          | zero =>
            change (0:K) = val s (p.getD 0 0)+val s (q.getD 0 0)
            rw [hd,hd];simp only [val,hp,hq,twice]
          | succ j =>
            change val s _ = val s _ + val s _
            rw [← vxor];exact iffBit (by rw [b,hq,hp,Nat.testBit_xor];simp)
        rw [e,f]
        constructor
        · rintro ⟨g,h⟩;exact ⟨(W.add_mem_iff_left g).mp h,g⟩
        · rintro ⟨g,h⟩;exact ⟨h,W.add_mem g h⟩

def sweep (p : Vec) (u a : Grid) : Vec × Grid :=
  a.foldl (fun (st : Vec × Grid) q =>
      let v := update st.1 q
      (v.1,v.2 :: st.2)) (p,u)

def shifted (s : ℕ) (W : Sp) (a : Grid) := ∀ q ∈ a, lift0 (row s q) ∈ W

theorem sw {p : Vec} (hs : s < lanes) (a u : Grid) (h : p.length = n+1)
    (ha : ∀ v ∈ a, v.length = n+1) (hu : ∀ v ∈ u, v.length = n) (hp : usable s p) :
    usable s (sweep p u a).1 ∧ (∀ v ∈ (sweep p u a).2, v.length = n) ∧
    ∀ W : Sp, (row s (sweep p u a).1 ∈ W ∧ shifted s W (sweep p u a).2) ↔
      (row s p ∈ W ∧ shifted s W u ∧ within s W a) := by
  induction a generalizing p u with
  | nil => exact ⟨hp,hu,fun W => by simp [sweep,within]⟩
  | cons q a ih =>
    have eq := ha q (by simp)
    obtain ⟨z,t⟩ := update_pair hs (h.trans eq.symm) hp
    have r : (update p q).1.length = n+1 := by simp [update,h,eq]
    have v : (update p q).2.length = n := by simp [update,h,eq]
    have sub := ih ((update p q).2::u) r (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      (List.forall_mem_cons.mpr ⟨v,hu⟩) z
    refine ⟨sub.1,sub.2.1,fun W => (sub.2.2 W).trans ?_⟩
    simp only [within,shifted,List.forall_mem_cons]
    have tx := t W
    tauto

theorem rank_split (W : Sp) [Module.Finite K W] (p : Vec) (hp : usable s p) :
    finrank K (K ∙ row s p ⊔ W.map lift0 : Sp) =
      ((p.headD 0).testBit s).toNat + finrank K W := by
  have dim := (Submodule.equivMapOfInjective lift0 lift_inj W).finrank_eq
  cases he : (p.headD 0).testBit s with
  | false => rw [hp he,Submodule.span_zero_singleton,sup_eq_right.mpr bot_le];simpa using dim.symm
  | true =>
    have h0 : row s p 0 = 1 := by rw [row,hd,val,he];rfl
    have h1 : row s p ≠ 0 := fun bad => one_ne_zero (α:=K) (h0.symm.trans (congrFun bad 0))
    have hn : row s p ∉ W.map lift0 := by
      rintro ⟨v,_,hv⟩
      exact one_ne_zero (α:=K) (h0.symm.trans (congrFun hv.symm 0))
    have dis := (Submodule.disjoint_span_singleton_of_notMem hn).symm
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ row s p) (W.map lift0)
    rw [dis.eq_bot,finrank_bot,add_zero,finrank_span_singleton h1,←dim] at eq
    exact eq

def count (s : ℕ) (xs : Vec) := (xs.map fun x => (x.testBit s).toNat).sum

theorem gauss (hs : s < lanes) (n : ℕ) (a : Grid) (ha : ∀ v ∈ a, v.length = n) :
    count s (echelon a n) = finrank K (Space s a) := by
  induction n generalizing a with
  | zero =>
    have z : Space s a = ⊥ := by
      apply bot_unique;rw [spaceLE];intro v hv
      rw [List.eq_nil_of_length_eq_zero (ha v hv)]
      exact show row s [] = 0 from zrow 0
    rw [z,finrank_bot];rfl
  | succ n ih =>
    let r := List.replicate (n+1) 0
    let st := sweep r [] a
    have h := sw hs a [] (show r.length = n+1 by simp [r]) ha (by simp) (fun _ => zrow _)
    have eq : Space s a = (K ∙ row s st.1) ⊔ (Space s st.2).map lift0 := by
      apply eq_of_forall_ge_iff
      intro W
      rw [spaceLE,sup_le_iff,Submodule.span_le,Set.singleton_subset_iff,Space,Submodule.map_span,Submodule.span_le]
      have mx : (⇑lift0 '' (row s '' {x | x ∈ st.2})) ⊆ ↑W ↔ shifted s W st.2 := by
        constructor
        · exact fun b v hv => b ⟨_,⟨v,hv,rfl⟩,rfl⟩
        · rintro b _ ⟨_,⟨v,hv,rfl⟩,rfl⟩; exact b v hv
      rw [mx]
      change within s W a ↔ row s st.1 ∈ W ∧ shifted s W st.2
      simpa only [st,r,zrow,zero_mem,shifted,List.not_mem_nil,IsEmpty.forall_iff,forall_const,true_and]
        using (h.2.2 W).symm
    have := finiteRows s st.2
    rw [eq,rank_split _ _ h.1,← ih st.2 h.2.1]
    rw [echelon]
    change ((st.1.headD 0).testBit s).toNat + count s (echelon st.2 n) = _
    rfl

def addFlag (x : ℕ) (a : Vec) : Vec :=
  List.zipWith (fun p q => p ^^^ ((p ^^^ q) &&& x)) (a ++ [0]) (0::a)

def distribution : Vec → Vec
 | [] => [full]
 | b::v => addFlag b (distribution v)

def array (p : ℕ) (i : ℕ) : ℕ :=
  if i < 18 then if p.testBit i then full else 0 else if i < 36 then high (i-18) else 0

def panel (p : ℕ) (t : Grid) : Grid := t.map (List.map (array p))

def columns (p : ℕ) (T : Grid) (n : ℕ) := echelon (panel p T) n

def score (a b c d : Vec) : Vec × Vec :=
  let coef := distribution a
  let base := (full ^^^ coef.headD 0)::(a++b++c)
  (coef, distribution (base++base++d))

def tally (p : ℕ) := score (columns p C 6) (columns p X 4) (columns p Y 4) (columns p M 16)

def select (v : Vec × Vec) (z : ℕ × ℕ) := v.1.getD z.1 0 &&& v.2.getD z.2 0

def cover (v : Vec × Vec) := spectrum.foldl (fun a z => a ||| select v z) 0

def reps : List ℕ := [0, 1, 12, 66, 76, 96, 790, 4228, 4232, 4236, 4240, 4886, 4896]

def realized (z : ℕ × ℕ) := reps.any (fun p => (select (tally p) z &&& full) != 0)

def summary (p : ℕ) := (cover (tally p) == full,
  spectrum.filter (fun z => (select (tally p) z &&& full) != 0))
private theorem summary0 : summary 0 = (true,[(0, 0), (1, 16), (1, 24), (2, 24), (2, 28), (3, 28), (3, 30), (3, 32), (3, 34)]) := by decide +kernel
private theorem summary1 : summary 1 = (true,[(1, 16), (1, 24), (2, 24), (2, 28), (2, 30), (2, 34), (3, 28), (3, 30), (3, 32), (3, 34), (3, 36), (4, 36), (4, 38), (4, 40)]) := by decide +kernel
private theorem summary12 : summary 12 = (true,[(1, 24), (1, 36), (2, 28), (2, 34), (2, 38), (3, 32), (3, 36), (3, 40), (4, 38), (4, 42)]) := by decide +kernel
private theorem summary66 : summary 66 = (true,[(2, 24), (2, 28), (3, 28), (3, 30), (3, 32), (3, 34), (3, 36), (4, 36), (4, 38), (4, 40), (5, 38), (5, 40), (5, 42)]) := by decide +kernel
private theorem summary76 : summary 76 = (true,[(2, 28), (2, 30), (2, 34), (2, 38), (3, 30), (3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44)]) := by decide +kernel
private theorem summary96 : summary 96 = (true,[(2, 28), (2, 30), (2, 34), (2, 38), (3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44)]) := by decide +kernel
private theorem summary790 : summary 790 = (true,[(2, 28), (2, 30), (2, 38), (3, 32), (3, 34), (3, 36), (3, 40), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44)]) := by decide +kernel
private theorem summary4228 : summary 4228 = (true,[(3, 32), (4, 38), (5, 40), (5, 42), (6, 44), (6, 46)]) := by decide +kernel
private theorem summary4232 : summary 4232 = (true,[(3, 28), (3, 30), (3, 32), (3, 34), (4, 36), (4, 38), (4, 40), (5, 38), (5, 40), (5, 42), (6, 36), (6, 38), (6, 40), (6, 42), (6, 44)]) := by decide +kernel
private theorem summary4236 : summary 4236 = (true,[(3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44), (6, 38), (6, 40), (6, 42), (6, 44), (6, 46)]) := by decide +kernel
private theorem summary4240 : summary 4240 = (true,[(3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 38), (5, 40), (5, 42), (5, 44), (6, 40), (6, 42), (6, 44), (6, 46)]) := by decide +kernel
private theorem summary4886 : summary 4886 = (true,[(3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44), (6, 40), (6, 42), (6, 44), (6, 46)]) := by decide +kernel
private theorem summary4896 : summary 4896 = (true,[(3, 32), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44), (6, 40), (6, 42), (6, 44), (6, 46)]) := by decide +kernel
def catalog : List (Bool × List (ℕ × ℕ)) := [(true,[(0, 0), (1, 16), (1, 24), (2, 24), (2, 28), (3, 28), (3, 30), (3, 32), (3, 34)]),
(true,[(1, 16), (1, 24), (2, 24), (2, 28), (2, 30), (2, 34), (3, 28), (3, 30), (3, 32), (3, 34), (3, 36), (4, 36), (4, 38), (4, 40)]),
(true,[(1, 24), (1, 36), (2, 28), (2, 34), (2, 38), (3, 32), (3, 36), (3, 40), (4, 38), (4, 42)]),
(true,[(2, 24), (2, 28), (3, 28), (3, 30), (3, 32), (3, 34), (3, 36), (4, 36), (4, 38), (4, 40), (5, 38), (5, 40), (5, 42)]),
(true,[(2, 28), (2, 30), (2, 34), (2, 38), (3, 30), (3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44)]),
(true,[(2, 28), (2, 30), (2, 34), (2, 38), (3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44)]),
(true,[(2, 28), (2, 30), (2, 38), (3, 32), (3, 34), (3, 36), (3, 40), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44)]),
(true,[(3, 32), (4, 38), (5, 40), (5, 42), (6, 44), (6, 46)]),
(true,[(3, 28), (3, 30), (3, 32), (3, 34), (4, 36), (4, 38), (4, 40), (5, 38), (5, 40), (5, 42), (6, 36), (6, 38), (6, 40), (6, 42), (6, 44)]),
(true,[(3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44), (6, 38), (6, 40), (6, 42), (6, 44), (6, 46)]),
(true,[(3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 38), (5, 40), (5, 42), (5, 44), (6, 40), (6, 42), (6, 44), (6, 46)]),
(true,[(3, 32), (3, 34), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44), (6, 40), (6, 42), (6, 44), (6, 46)]),
(true,[(3, 32), (3, 36), (3, 40), (4, 36), (4, 38), (4, 40), (4, 42), (5, 40), (5, 42), (5, 44), (6, 40), (6, 42), (6, 44), (6, 46)])]

theorem catalog_eq : reps.map summary = catalog := by
  simp only [reps,List.map_cons,List.map_nil,catalog,summary0,summary1,summary12,summary66,summary76,summary96,summary790,summary4228,summary4232,summary4236,summary4240,summary4886,summary4896]

theorem fullCheck : (reps.all (fun p => cover (tally p) == full)) = true ∧
    (spectrum.all realized = true) := by
  have complete : catalog.all Prod.fst = true ∧
      spectrum.all (fun z => catalog.any (fun item => item.2.contains z)) = true := by decide +kernel
  rw [← catalog_eq] at complete
  constructor
  · rw [List.all_eq_true]
    intro p h
    exact List.all_eq_true.mp complete.1 (summary p) (List.mem_map_of_mem h)
  · rw [List.all_eq_true]
    intro z hz
    obtain ⟨a,ha,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp complete.2 z hz)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    exact List.any_eq_true.mpr ⟨p,hp,(List.mem_filter.mp (List.contains_iff_mem.mp ok)).2⟩

theorem zero_append (a : Vec) (i : ℕ) : (a++[0]).getD i 0 = a.getD i 0 := by
  induction a generalizing i with
  | nil => cases i <;> rfl
  | cons x a ih => cases i with
    | zero => rfl
    | succ j => exact ih j

theorem hit (hs : s < lanes) (a : Vec) (i : ℕ) :
    ((distribution a).getD i 0).testBit s = true ↔ i = count s a := by
  induction a generalizing i with
  | nil =>
    cases i with
    | zero => exact iff_of_true (full_one hs) rfl
    | succ j => change (0:ℕ).testBit s = true ↔ j+1=0; simp
  | cons b a ih =>
    rw [distribution,addFlag,zipD (by simp) _ (by simp),zero_append,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_xor]
    have hc : count s (b::a) = (b.testBit s).toNat + count s a := rfl
    rw [hc]
    cases hb : b.testBit s with
    | false => simpa only [Bool.and_false,Bool.xor_false,Bool.toNat_false,zero_add] using ih i
    | true =>
      simp only [Bool.and_true,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor,Bool.toNat_true]
      cases i with
      | zero => change (0:ℕ).testBit s = true ↔ 0=1+count s a; simp;omega
      | succ j => rw [List.getD_cons_succ,ih];omega

theorem arrayVal (hs : s < lanes) (p i : ℕ) : val s (array p i) = coeff p s i := by
  unfold array coeff
  split
  · cases he : p.testBit i
    · exact val_zero
    · exact iffBit (y:=full) rfl |>.trans (by rw [val,full_one hs])
  · split
    · rw [val,highRight _ (by omega) hs]
    · exact val_zero

theorem space_of_panel (hs : s < lanes) (p : ℕ) (T : Grid) :
    Space s (panel p T) = Submodule.span K (Set.range (table T p s)) := by
  have eval (i : ℕ) : row s ((panel p T).getD i []) = table T p s i := by
    funext j
    have z : array p 36 = 0 := by simp [array]
    change val s ((((List.map (List.map (array p)) T).getD i (List.map (array p) [])).getD j 0)) = _
    rw [List.getD_map,← z,List.getD_map,arrayVal hs];rfl
  apply le_antisymm
  · rw [spaceLE];intro v hv
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hv
    have he := eval i
    rw [List.getD_eq_getElem _ _ hi,e] at he
    rw [he]; exact Submodule.subset_span (Set.mem_range_self _)
  · rw [Submodule.span_le,Set.range_subset_iff]
    intro i;rw [← eval]
    by_cases hi : i < (panel p T).length
    · rw [List.getD_eq_getElem _ _ hi]
      exact Submodule.subset_span ⟨_,List.getElem_mem hi,rfl⟩
    · rw [List.getD_eq_default _ _ (le_of_not_gt hi),show row s [] = 0 from zrow 0]
      exact zero_mem _

theorem rectangular (hs : s < lanes) (p : ℕ) (f : ℕ → ℕ → ℕ) :
    count s (columns p (rectangle n m f) m) = rk (rectangle n m f) p s := by
  unfold columns rk dim
  rw [← space_of_panel hs]
  apply gauss hs
  simp [panel,rectangle]

theorem cnt_add (a b : Vec) : count s (a++b) = count s a + count s b := by
  simp [count]

theorem selTrace (hs : s < lanes) (p : ℕ) (z : ℕ × ℕ) :
    (select (tally p) z).testBit s = true ↔ ranks p s = z := by
  have hc : count s (columns p C 6) = rk C p s := rectangular hs _ _
  have hx : count s (columns p X 4) = rk X p s := rectangular hs _ _
  have hy : count s (columns p Y 4) = rk Y p s := rectangular hs _ _
  have hm : count s (columns p M 16) = rk M p s := rectangular hs _ _
  have first : ((full ^^^ (distribution (columns p C 6)).headD 0).testBit s).toNat =
      if rk C p s = 0 then 0 else 1 := by
    rw [Nat.testBit_xor,full_one hs,← hd]
    have h := hit hs (columns p C 6) 0
    rw [hc] at h
    split <;> cases he : ((distribution (columns p C 6)).getD 0 0).testBit s <;>
      simp_all only [eq_comm (a:=(0:ℕ)),Bool.false_eq_true,iff_true,iff_false] <;> first | rfl | contradiction
  rcases z with ⟨u,v⟩
  change ((select (score _ _ _ _) (u,v)).testBit s = true) ↔ _
  simp only [select,score,Nat.testBit_and,Bool.and_eq_true,hit hs,cnt_add,hc,hm,ranks,Prod.mk.injEq]
  have eq (a : ℕ) (b : Vec) : count s (a::b) = (a.testBit s).toNat + count s b := rfl
  simp only [eq,cnt_add,first,hc,hx,hy,total]
  omega

theorem foldBit {α : Type} (f : α → ℕ) (xs : List α) (init : ℕ) :
    (xs.foldl (fun a z => a ||| f z) init).testBit s = true ↔
      init.testBit s = true ∨ ∃ z ∈ xs, (f z).testBit s = true := by
  induction xs generalizing init with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons,ih,Nat.testBit_or,Bool.or_eq_true]
    simp only [List.mem_cons];grind

theorem allowed (hp : p ∈ reps) (hs : s < lanes) : ranks p s ∈ spectrum := by
  have eq := beq_iff_eq.mp (List.all_eq_true.mp fullCheck.1 p hp)
  change cover (tally p) = full at eq
  have h : (cover (tally p)).testBit s = true := by rw [eq,full_one hs]
  rw [cover,foldBit (select (tally p))] at h
  rcases h with bad | ⟨z,hz,e⟩
  · simp at bad
  · rwa [(selTrace hs p z).mp e]

theorem realizedAll (z : ℕ × ℕ) (hz : z ∈ spectrum) : ∃ p < lanes, ∃ s < lanes, ranks p s = z := by
  have yes := List.all_eq_true.mp fullCheck.2 z hz
  obtain ⟨p,hp,h⟩ := List.any_eq_true.mp yes
  have ok : reps.all (fun p => decide (p < lanes)) = true := by decide +kernel
  refine ⟨p,of_decide_eq_true (List.all_eq_true.mp ok p hp),?_⟩
  by_contra neg
  have e : select (tally p) z &&& full = 0 := by
    apply Nat.eq_of_testBit_eq;intro s
    rw [Nat.testBit_and]
    by_cases hs : s < lanes
    · have hno : ranks p s ≠ z := fun e => neg ⟨s,hs,e⟩
      simp [show (select (tally p) z).testBit s = false by
        exact Bool.eq_false_iff.mpr (fun k => hno ((selTrace hs p z).mp k))]
    · have hn : full.testBit s = false := by
        rw [full,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one];simp [hs]
      simp [hn]
  exact (bne_iff_ne.mp h) e

/-- Shear certificates operate on 18 prefix bits and 18 free suffix bits.
    Slot 18 in a half is the absent source. -/
abbrev Moves := List (ℕ × ℕ)
def src : Moves → ℕ → ℕ
 | [],_ => 18
 | (u,v)::r,i => if i=u then v else src r i

def legal : Moves → Bool
 | [] => true
 | (i,j)::r => i < 18 && j < 18 && i != j && src r i == 18 && src r j == 18 && legal r

def change (i j x : ℕ) := if x.testBit j then x ^^^ 2^i else x
def action (g : Moves) (p : ℕ) := g.foldr (fun a x => change a.1 a.2 x) p

theorem changeSm {i : ℕ} (hi : i < 18) (j : ℕ) (h : p < lanes) : change i j p < lanes := by
  unfold change;split
  · exact Nat.xor_lt_two_pow h (Nat.pow_lt_pow_right (by decide : 1<2) hi)
  · exact h

theorem actionLaw {g : Moves} (hg : legal g = true) (h : p < lanes) :
    action g p < lanes ∧ ∀ i, (action g p).testBit i = (p.testBit i ^^ p.testBit (src g i)) := by
  have miss : p.testBit 18 = false := below_hi h
  induction g with
  | nil => exact ⟨h,fun i => by simp [src,miss,action]⟩
  | cons a g ih =>
    rcases a with ⟨i,j⟩
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hg
    obtain ⟨⟨⟨⟨⟨hi,hj⟩,ne⟩,ni⟩,nj⟩,hg⟩ := hg
    obtain ⟨hl,e⟩ := ih hg
    change change i j (action g p) < lanes ∧ ∀ k, (change i j (action g p)).testBit k = _
    refine ⟨changeSm hi _ hl,?_⟩
    intro k
    rw [change,src,e j,nj,miss,Bool.xor_false]
    by_cases hki : k=i
    · subst k;split <;> simp_all only [Nat.testBit_xor,Nat.testBit_two_pow,decide_true,if_true,Bool.xor_false]
    · split <;> simp [e,Ne.symm hki,Nat.testBit_xor]

def toggle (i j x : Nat) : Nat :=
  let t := (x ^^^ (x >>> (1 <<< i))) &&& high j &&& (full ^^^ high i)
  x ^^^ (t ^^^ (t <<< (1 <<< i)))

theorem switchLaw {i j : ℕ} (hi : i < 18) (hj : j < 18) (ne : i ≠ j) (h : p < lanes) (x : ℕ) :
    (toggle i j x).testBit p = x.testBit (change i j p) := by
  have shead : 1 <<< i = 2^i := by simp [Nat.shiftLeft_eq]
  let t := (x ^^^ (x >>> (2^i))) &&& high j &&& (full ^^^ high i)
  have eval (y : ℕ) (hy : y < lanes) : t.testBit y =
      (((x.testBit y ^^ x.testBit (2^i+y)) && y.testBit j) && (!y.testBit i)) := by
    unfold t
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
        Nat.testBit_xor,full_one hy,highRight _ hj hy,highRight _ hi hy];simp
  unfold toggle
  rw [shead]
  change (x ^^^ (t ^^^ (t <<< 2^i))).testBit p = _
  rw [Nat.testBit_xor,Nat.testBit_xor,Nat.testBit_shiftLeft,eval p h,change]
  have cancel : ∀ a b : Bool, (a ^^ (a ^^ b))=b ∧ (a ^^ (b ^^ a))=b := by decide
  cases hb : p.testBit i with
  | false =>
    have empty : (decide (p ≥ 2^i) && t.testBit (p-2^i)) = false := by
      by_cases hp : p ≥ 2^i
      · have hz' : p-2^i < lanes := lt_of_le_of_lt (Nat.sub_le ..) h
        have hdiff : (p-2^i).testBit i = true := by
          cases hd : (p-2^i).testBit i with
          | false =>
            have sub := lowflip i (p-2^i) hd
            rw [Nat.add_sub_cancel' hp] at sub
            have u := congrArg (fun v => v.testBit i) sub
            simp [Nat.testBit_xor,hd,hb] at u
          | true => rfl
        simp [eval _ hz',hdiff]
      · simp [hp]
    rw [empty, lowflip i p hb];cases p.testBit j <;> simp [cancel]
  | true =>
    have hp : 2^i ≤ p := le_of_not_gt (fun h => Bool.false_ne_true ((below_hi h).symm.trans hb))
    have he : (p ^^^ 2^i).testBit i = false := by simp [Nat.testBit_xor,hb]
    have sub := lowflip i _ he
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at sub
    have hd : p-2^i = p ^^^ 2^i := by omega
    have hz := Nat.xor_lt_two_pow h (Nat.pow_lt_pow_right (by decide : 1<2) hi)
    rw [decide_eq_true hp,hd,eval _ hz,he,←sub,Nat.testBit_xor,Nat.testBit_two_pow]
    cases p.testBit j <;> simp [ne,cancel]

def maskMove (g : Moves) (x : ℕ) := g.foldl (fun a uv => toggle uv.1 uv.2 a) x

theorem moveLaw {g : Moves} (hg : legal g = true) (hp : p < lanes) (x : ℕ) :
    (maskMove g x).testBit p = x.testBit (action g p) := by
  induction g generalizing x with
  | nil => rfl
  | cons a g ih =>
    rcases a with ⟨i,j⟩
    simp only [legal,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at hg
    obtain ⟨⟨⟨⟨⟨hi,hj⟩,ne⟩,ni⟩,nj⟩,hg⟩ := hg
    exact (ih hg (toggle i j x)).trans (switchLaw hi hj ne (actionLaw hg hp).1 x)

/-- A block row or column shear. The absent index is the dimension. -/
def link (g : Vec) (i : ℕ) := g.getD i g.length
def nice (g : Vec) := (List.range g.length).all fun i =>
  decide (link g i ≤ g.length) && link g (link g i) == g.length

theorem linkGood {g : Vec} (h : nice g = true) (i : ℕ) :
    link g i ≤ g.length ∧ link g (link g i) = g.length := by
  by_cases hi : i < g.length
  · have ok := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using ok
  · have hn : link g i = g.length := List.getD_eq_default _ _ (le_of_not_gt hi)
    rw [hn];exact ⟨le_rfl,List.getD_eq_default _ _ le_rfl⟩

def twist (g : Vec) {A : Type} [AddCommGroup A] (a : ℕ → A) (i : ℕ) :=
  if link g i < g.length then a i + a (link g i) else a i

theorem unfoldTwist {g : Vec} (hg : nice g = true) {A : Type} [AddCommGroup A]
    (a : ℕ → A) (ha : a g.length = 0) (i : ℕ) : twist g a i = a i + a (link g i) := by
  unfold twist;split
  · rfl
  · have := (linkGood hg i).1
    rw [show link g i = g.length by omega,ha,add_zero]

theorem twistBack {g : Vec} (hg : nice g = true) {A : Type} [AddCommGroup A]
    (two : ∀ z : A, z+z=0) (a : ℕ → A) : twist g (twist g a) = a := by
  funext i
  by_cases hi : link g i < g.length
  · simp only [twist,if_pos hi,(linkGood hg i).2,lt_self_iff_false,if_false,add_assoc,two,add_zero]
  · simp [twist,hi]

def colShift (g : Vec) : V →ₗ[K] V where
  toFun := twist g
  map_add' a b := by funext i; simp only [twist,Pi.add_apply];split <;> abel
  map_smul' c a := by funext i;simp only [twist,Pi.smul_apply,RingHom.id_apply];split <;> simp [mul_add]

theorem rowSame {g : Vec} (hg : nice g = true) (a : ℕ → V) : dim (twist g a) = dim a := by
  have sub (b : ℕ → V) : Submodule.span K (Set.range (twist g b)) ≤ Submodule.span K (Set.range b) := by
    rw [Submodule.span_le,Set.range_subset_iff]
    intro i;unfold twist;split
    · exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_range_self _))
        (Submodule.subset_span (Set.mem_range_self _))
    · exact Submodule.subset_span (Set.mem_range_self _)
  have rev := sub (twist g a)
  rw [twistBack hg (fun z : V => by funext i;exact twice _)] at rev
  unfold dim; rw [le_antisymm (sub a) rev]

theorem colSame {g : Vec} (hg : nice g = true) (a : ℕ → V) : dim (fun i => twist g (a i)) = dim a := by
  have inj : Function.Injective (colShift g) := by
    intro x y he;change twist g x = twist g y at he
    rw [← twistBack hg twice x,← twistBack hg twice y,he]
  have eq := (Submodule.equivMapOfInjective _ inj (Submodule.span K (Set.range a))).finrank_eq
  rw [Submodule.map_span,←Set.range_comp] at eq
  exact eq.symm

/-- A certificate describes a simultaneous change on both halves of
    the coefficient vector and its induced row/column changes on a block. -/
structure Shear where
  front : Moves
  back : Moves
  cr : Vec × Vec
  xr : Vec × Vec
  yr : Vec × Vec
  mr : Vec × Vec

def atom (k : ℕ) := if k < 36 then 2^k else 0

def linear (p s q : ℕ) : K := ∑ i ∈ Finset.range 36, val i q * coeff p s i

theorem lx (a b : ℕ) : linear p s (a ^^^ b) = linear p s a + linear p s b := by
  simp only [linear,vxor,add_mul,Finset.sum_add_distrib]

theorem la (k : ℕ) : linear p s (atom k) = coeff p s k := by
  unfold atom;split
  next h =>
    unfold linear
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr h)]
    · simp [val,bv]
    · intro b _ ne; simp [val,bv,Ne.symm ne]
  next h =>
    have h' : ¬ k<18 := by omega
    simp [linear,val_zero,coeff,h,h']

def code (g : Shear) (k : ℕ) := atom k ^^^
    (if k < 18 then if src g.front k < 18 then atom (src g.front k) else 0
     else if k < 36 then atom (18 + src g.back (k-18)) else 0)

theorem moved {g : Shear} (a : legal g.front = true) (b : legal g.back = true)
    (hp : p < lanes) (hs : s < lanes) (k : ℕ) :
    coeff (action g.front p) (action g.back s) k = linear p s (code g k) := by
  have out {x i : ℕ} (hx : x < lanes) (h : ¬ i<18) : x.testBit i = false :=
    below_hi (lt_of_lt_of_le (show x < 2^18 from hx) (Nat.pow_le_pow_right (by decide) (by omega)))
  have plus (x : ℕ) : coeff p s (18+x) = bv (s.testBit x) := by
    rw [coeff]
    split
    · omega
    · split
      · rw [Nat.add_sub_cancel_left]
      · rw [out hs (by omega)];rfl
  have zz : linear p s 0 = 0 := by simp [linear,val_zero]
  rw [code,lx,la]
  by_cases hk : k < 18
  · rw [if_pos hk]
    by_cases f : src g.front k < 18
    · rw [if_pos f,la,coeff,if_pos hk,coeff,if_pos hk,coeff,if_pos f,(actionLaw a hp).2]
      exact (show ∀ x y : Bool, bv (x ^^ y) = bv x + bv y by decide) _ _
    · rw [if_neg f,zz,add_zero,coeff,if_pos hk,coeff,if_pos hk,(actionLaw a hp).2,out hp f,Bool.xor_false]
  · rw [if_neg hk]
    by_cases h : k < 36
    · rw [if_pos h,la,plus,coeff,if_neg hk,if_pos h,coeff,if_neg hk,if_pos h,(actionLaw b hs).2]
      exact (show ∀ x y : Bool, bv (x ^^ y) = bv x + bv y by decide) _ _
    · rw [if_neg h,zz,add_zero,coeff,if_neg hk,if_neg h,coeff,if_neg hk,if_neg h]

def square (T : Grid) (r c : Vec) (i j : ℕ) :=
  (atom (entry T i j) ^^^ atom (entry T (link r i) j)) ^^^
  (atom (entry T i (link c j)) ^^^ atom (entry T (link r i) (link c j)))

def conforms (g : Shear) (T : Grid) (q : Vec × Vec) :=
  let r := q.1
  let c := q.2
  nice r && nice c && T.length == r.length && T.all (fun a => a.length == c.length) &&
  (List.range r.length).all fun i => (List.range c.length).all fun j =>
    code g (entry T i j) == square T r c i j

def valid (g : Shear) := legal g.front && legal g.back && conforms g C g.cr && conforms g X g.xr &&
  conforms g Y g.yr && conforms g M g.mr

theorem entryEnd {T : Grid} {m : ℕ} (ht : T.all (fun a => a.length == m) = true)
    (i j : ℕ) (h : m ≤ j) : entry T i j = 36 := by
  unfold entry
  by_cases hi : i < T.length
  · rw [List.getD_eq_getElem _ _ hi]
    have e := beq_iff_eq.mp (List.all_eq_true.mp ht _ (List.getElem_mem hi))
    exact List.getD_eq_default _ _ (e.le.trans h)
  · rw [List.getD_eq_default T [] (le_of_not_gt hi)]
    exact List.getD_eq_default _ _ (Nat.zero_le _)

theorem lastRow {T : Grid} {i : ℕ} (h : T.length ≤ i) (j : ℕ) : entry T i j = 36 := by
  unfold entry;rw [List.getD_eq_default _ _ h];exact List.getD_eq_default _ _ (Nat.zero_le _)

theorem exterior {p s : ℕ} : coeff p s 36 = 0 := by simp [coeff]

theorem compRank {g : Shear} {T : Grid} {r c : Vec}
    (a : legal g.front = true) (b : legal g.back = true) (hp : p < lanes) (hs : s < lanes)
    (ok : conforms g T (r,c) = true) :
    rk T (action g.front p) (action g.back s) = rk T p s := by
  simp only [conforms,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨hr,hc⟩,ht⟩,hlen⟩,eq⟩ := ok
  have rows (i j : ℕ) : code g (entry T i j) = square T r c i j := by
    by_cases hi : i < r.length
    · by_cases hj : j < c.length
      · exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp eq i (List.mem_range.mpr hi))
          j (List.mem_range.mpr hj))
      · have e := entryEnd hlen
        have e' : link c j = c.length := List.getD_eq_default _ _ (by omega)
        rw [square,e _ j (by omega),e _ j (by omega),e',e _ _ le_rfl,e _ _ le_rfl];rfl
    · have h : T.length ≤ i := by omega
      have l : link r i = r.length := List.getD_eq_default _ _ (by omega)
      rw [square,l,lastRow h,lastRow ht.le,lastRow h,lastRow ht.le];rfl
  have rz : table T p s r.length = 0 := by
    funext j;rw [table,lastRow ht.le];exact exterior
  have cz (i : ℕ) : table T p s i c.length = 0 := by
    rw [table,entryEnd hlen _ _ le_rfl];exact exterior
  have cz' (i : ℕ) : twist r (table T p s) i c.length = 0 := by
    rw [unfoldTwist hr _ rz,Pi.add_apply,cz,cz,add_zero]
  have e : table T (action g.front p) (action g.back s) =
      fun i => twist c (twist r (table T p s) i) := by
    funext i j
    rw [unfoldTwist hc _ (cz' i),unfoldTwist hr _ rz,Pi.add_apply,Pi.add_apply,table,
        moved a b hp hs,rows,square,lx,lx,lx,la,la,la,la]
    rfl
  unfold rk;rw [e,colSame hc,rowSame hr]

theorem invariant {g : Shear} (ok : valid g = true) (hp : p < lanes) (hs : s < lanes) :
    ranks (action g.front p) (action g.back s) = ranks p s := by
  simp only [valid,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,x⟩,y⟩,m⟩ := ok
  unfold ranks
  rw [compRank a b hp hs c,compRank a b hp hs x,compRank a b hp hs y,compRank a b hp hs m]

def single (i j : ℕ) := (List.range 4).map (fun k => if k = i then j else 4)

def paired (i j : ℕ) : Vec :=
  [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].map fun (a,b) =>
    if a=i then pairCode j b else if b=i then pairCode a j else 6

def along (a b : Vec) : Vec :=
  (List.range (a.length*b.length)).map fun i =>
    let x := i / b.length
    let y := i % b.length
    if link a x < a.length then link a x * b.length + y
    else if link b y < b.length then x * b.length + link b y
    else a.length * b.length

def half (a : Vec) (offset : ℕ) : Moves :=
  (List.range 18).filterMap fun i =>
    let j := link a (offset + i)
    if offset ≤ j ∧ j < offset + 18 then some (i, j-offset) else none

def build (left : Bool) (i j : ℕ) : Shear :=
  let e := List.replicate 4 4
  let f := List.replicate 6 6
  let a := if left then single i j else e
  let b := if left then e else single i j
  let u := if left then paired i j else f
  let v := if left then f else paired i j
  let c := along u v
  ⟨half c 0, half c 18, (u,v), (along a v,a), (along u b,b), (along a b,along a b)⟩

def group (left : Bool) (l : List ℕ) := l.flatMap fun i =>
  (l.filter fun j => i != j).map (build left i)

def gens := group true [1,2,3] ++ group false [0,1,2,3]
def front (p : List ℕ) := p.foldl (fun x i => x ||| (1 <<< i)) 0
def pass (g : List Shear) (x : ℕ) := g.foldl (fun a t => a ||| maskMove t.front a) x

private theorem shear0 : valid (build true 1 2) = true := by decide +kernel
private theorem shear1 : valid (build true 1 3) = true := by decide +kernel
private theorem shear2 : valid (build true 2 1) = true := by decide +kernel
private theorem shear3 : valid (build true 2 3) = true := by decide +kernel
private theorem shear4 : valid (build true 3 1) = true := by decide +kernel
private theorem shear5 : valid (build true 3 2) = true := by decide +kernel
private theorem shear6 : valid (build false 0 1) = true := by decide +kernel
private theorem shear7 : valid (build false 0 2) = true := by decide +kernel
private theorem shear8 : valid (build false 0 3) = true := by decide +kernel
private theorem shear9 : valid (build false 1 0) = true := by decide +kernel
private theorem shear10 : valid (build false 1 2) = true := by decide +kernel
private theorem shear11 : valid (build false 1 3) = true := by decide +kernel
private theorem shear12 : valid (build false 2 0) = true := by decide +kernel
private theorem shear13 : valid (build false 2 1) = true := by decide +kernel
private theorem shear14 : valid (build false 2 3) = true := by decide +kernel
private theorem shear15 : valid (build false 3 0) = true := by decide +kernel
private theorem shear16 : valid (build false 3 1) = true := by decide +kernel
private theorem shear17 : valid (build false 3 2) = true := by decide +kernel

theorem verifiedChanges : gens.all valid = true := by
  have eq : gens = [build true 1 2, build true 1 3, build true 2 1, build true 2 3, build true 3 1, build true 3 2, build false 0 1, build false 0 2, build false 0 3, build false 1 0, build false 1 2, build false 1 3, build false 2 0, build false 2 1, build false 2 3, build false 3 0, build false 3 1, build false 3 2] := by rfl
  rw [eq]
  simp only [List.all_cons,List.all_nil,Bool.and_true,shear0,shear1,shear2,shear3,shear4,shear5,shear6,shear7,shear8,shear9,shear10,shear11,shear12,shear13,shear14,shear15,shear16,shear17]
theorem exhausted : pass gens (pass gens (front reps)) = full := by decide +kernel

/-- Closure is on the prefix; the universally quantified suffix is changed
    by the corresponding induced action, never silently held fixed. -/
def Safe (x : ℕ) : Prop := ∀ p < lanes, x.testBit p = true → ∀ s < lanes, ranks p s ∈ spectrum

theorem passSafe (g : List Shear) (ok : g.all valid = true) {x : ℕ} (h : Safe x) :
    Safe (pass g x) := by
  induction g generalizing x with
  | nil => exact h
  | cons a g ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    apply ih ok.2
    intro p hp hx s hs
    rw [Nat.testBit_or,Bool.or_eq_true] at hx
    rcases hx with old | new
    · exact h p hp old s hs
    · have ha := ok.1
      simp only [valid,Bool.and_eq_true] at ha
      obtain ⟨⟨⟨⟨⟨f,b⟩,_⟩,_⟩,_⟩,_⟩ := ha
      rw [moveLaw f hp] at new
      rw [← invariant ok.1 hp hs]
      exact h _ (actionLaw f hp).1 new _ (actionLaw b hs).1

theorem startSafe : Safe (front reps) := by
  intro p hp h s hs
  unfold front at h
  rw [foldBit (fun i => 1 <<< i)] at h
  rcases h with bad | ⟨i,hi,he⟩
  · simp at bad
  · rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow] at he
    exact allowed ((of_decide_eq_true he : i=p) ▸ hi) hs

end PlaneProof
open PlaneProof

theorem P07PureTheorem : PlaneProof.Classification := by
  intro z
  constructor
  · rintro ⟨p,hp,s,hs,rfl⟩
    have h := passSafe gens verifiedChanges (passSafe gens verifiedChanges startSafe)
    rw [exhausted] at h
    exact h p hp (full_one hp) s hs
  · exact realizedAll z

/-! A finite-support grid's infinite row-span rank equals the rank of its
finite matrix. This is the bridge used by P07's computational surrogate. -/

namespace P07GridRank

noncomputable section

abbrev F := ZMod 2
abbrev V := ℕ → F

/-- Restrict an infinite coordinate vector to the first m coordinates. -/
def restrictCoordinates (m : ℕ) : V →ₗ[F] (Fin m → F) where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def finiteMatrix (n m : ℕ) (tab : ℕ → ℕ → F) : Matrix (Fin n) (Fin m) F :=
  fun i j => tab i.val j.val

/-- No truncation approximation: all omitted rows and coordinates are zero. -/
theorem finite_matrix_rank (n m : ℕ) (tab : ℕ → V)
    (hrow : ∀ i, n ≤ i → tab i = 0)
    (hcol : ∀ i j, m ≤ j → tab i j = 0) :
    Module.finrank F (Submodule.span F (Set.range tab)) =
      (finiteMatrix n m tab).rank := by
  classical
  let S : Submodule F V := Submodule.span F (Set.range tab)
  let finiteRows : Fin n → V := fun i => tab i.val
  have hS : S = Submodule.span F (Set.range finiteRows) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i < n
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · rw [hrow i (by omega)]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.val, rfl⟩
  have hcoords : ∀ v ∈ S, ∀ j, m ≤ j → v j = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact hcol i
    | zero => simp
    | add v w hv hw ihv ihw =>
      intro j hj
      simp [ihv j hj, ihw j hj]
    | smul a v hv ih =>
      intro j hj
      simp [ih j hj]
  let mapS : S →ₗ[F] (Fin m → F) := (restrictCoordinates m).comp S.subtype
  have hinj : Function.Injective mapS := by
    intro x y he
    apply Subtype.ext
    funext j
    by_cases hj : j < m
    · have h := congrFun he ⟨j, hj⟩
      exact h
    · rw [hcoords x.val x.property j (by omega), hcoords y.val y.property j (by omega)]
  have hrange : mapS.range = Submodule.span F (Set.range (finiteMatrix n m tab).row) := by
    have hm : mapS.range = S.map (restrictCoordinates m) := by
      ext v
      simp [mapS, LinearMap.mem_range, Submodule.mem_map]
    rw [hm, hS, Submodule.map_span, ← Set.range_comp]
    congr 1
  calc
    Module.finrank F S = Module.finrank F mapS.range :=
      (LinearMap.finrank_range_of_inj hinj).symm
    _ = (finiteMatrix n m tab).rank := by
      rw [hrange, Matrix.rank_eq_finrank_span_row]

end
end P07GridRank


/-! The row-span rank used by the existing P07 finite classification equals
an ordinary finite-matrix rank for each of its rectangular grids. -/

namespace P07GridBridge

open P07GridRank

noncomputable section

theorem rectangle_entry_outside (n m : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ)
    (hout : n ≤ i ∨ m ≤ j) :
    PlaneProof.entry (PlaneProof.rectangle n m f) i j = 36 := by
  unfold PlaneProof.entry PlaneProof.rectangle
  rcases hout with hi | hj
  · have hr : ((List.range n).map fun i => (List.range m).map (f i)).getD i [] = [] :=
      List.getD_eq_default _ _ (by simp; exact hi)
    rw [hr]
    rfl
  · by_cases hi : i < n
    · have hr : ((List.range n).map fun i => (List.range m).map (f i)).getD i [] =
          (List.range m).map (f i) := by
        rw [List.getD_eq_getElem _ _ (by simp; exact hi)]
        simp
      have hc : ((List.range m).map (f i)).getD j 36 = 36 :=
        List.getD_eq_default _ _ (by simp; exact hj)
      rw [hr, hc]
    · have hr : ((List.range n).map fun i => (List.range m).map (f i)).getD i [] = [] :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [hr]
      rfl

theorem rectangle_table_row_zero (n m : ℕ) (f : ℕ → ℕ → ℕ)
    (p s i : ℕ) (hi : n ≤ i) :
    PlaneProof.table (PlaneProof.rectangle n m f) p s i = 0 := by
  funext j
  simp [PlaneProof.table, rectangle_entry_outside n m f i j (Or.inl hi), PlaneProof.coeff]

theorem rectangle_table_col_zero (n m : ℕ) (f : ℕ → ℕ → ℕ)
    (p s i j : ℕ) (hj : m ≤ j) :
    PlaneProof.table (PlaneProof.rectangle n m f) p s i j = 0 := by
  simp [PlaneProof.table, rectangle_entry_outside n m f i j (Or.inr hj), PlaneProof.coeff]

theorem rectangle_rank_eq_finite (n m : ℕ) (f : ℕ → ℕ → ℕ) (p s : ℕ) :
    PlaneProof.rk (PlaneProof.rectangle n m f) p s =
      (finiteMatrix n m (PlaneProof.table (PlaneProof.rectangle n m f) p s)).rank := by
  exact finite_matrix_rank n m _ (rectangle_table_row_zero n m f p s)
    (rectangle_table_col_zero n m f p s)

end
end P07GridBridge


/-! Match the actual central (1,1)-input block with the M matrix. -/

set_option maxRecDepth 4000

namespace P07MiddleBridge

open P07BlockBridge P07RankUpper P07SupportRank P07GridRank P07GridBridge
open P07CoefficientBridge P07SideXBridge P07SideYBridge

noncomputable section

abbrev F := ZMod 2

def first (r : Fin 16) : Fin 4 := ⟨r.val / 4, by omega⟩
def second (r : Fin 16) : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
def outputM (r : Fin 16) : Support :=
  (allLeft \ leftOne (first r)) ∪ (allRight \ rightOne (second r))
def inputM (c : Fin 16) : Support := leftOne (first c) ∪ rightOne (second c)

abbrev OutM := {s : Support // s ∈ grade 3 3}
abbrev InM := {s : Support // s ∈ grade 1 1}
def rowM (r : Fin 16) : OutM := ⟨outputM r, by fin_cases r <;> decide⟩
def colM (c : Fin 16) : InM := ⟨inputM c, by fin_cases c <;> decide⟩

noncomputable def rowMEquiv : Fin 16 ≃ OutM := Equiv.ofBijective rowM (by
  apply (Fintype.bijective_iff_injective_and_card rowM).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

noncomputable def colMEquiv : Fin 16 ≃ InM := Equiv.ofBijective colM (by
  apply (Fintype.bijective_iff_injective_and_card colM).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

theorem grid_M_entry (p s : ℕ) (r c : Fin 16) :
    finiteMatrix 16 16 (PlaneProof.table PlaneProof.M p s) r c =
      PlaneProof.coeff p s (PlaneProof.wire
        (PlaneProof.pairCode (first c).val (first r).val)
        (PlaneProof.pairCode (second c).val (second r).val)) := by
  fin_cases r <;> fin_cases c <;> rfl

theorem actual_M_entry (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val))
    (r c : Fin 16) :
    compressedBlock f (1, 1) (rowM r) (colM c) =
      PlaneProof.coeff p s (PlaneProof.wire
        (PlaneProof.pairCode (first c).val (first r).val)
        (PlaneProof.pairCode (second c).val (second r).val)) := by
  have hg : leftDegree (inputM c) = 1 ∧ rightDegree (inputM c) = 1 := by
    fin_cases c <;> decide
  have hs : inputM c ⊆ outputM r ↔ first c ≠ first r ∧ second c ≠ second r := by
    fin_cases r <;> fin_cases c <;> decide
  by_cases hleft : first c = first r
  · have hn : ¬ inputM c ⊆ outputM r := by simpa [hleft] using hs
    have hp : PlaneProof.pairCode (first c).val (first r).val = 6 := by
      rw [← hleft]
      generalize first c = i
      fin_cases i <;> rfl
    simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
      rowM, colM, hg.1, hg.2, hn, hp, PlaneProof.wire, PlaneProof.coeff]
  · by_cases hright : second c = second r
    · have hn : ¬ inputM c ⊆ outputM r := by simpa [hright] using hs
      have hp : PlaneProof.pairCode (second c).val (second r).val = 6 := by
        rw [← hright]
        generalize second c = i
        fin_cases i <;> rfl
      simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
        rowM, colM, hg.1, hg.2, hn, hp, PlaneProof.wire, PlaneProof.coeff]
    · have hd : outputM r \ inputM c =
          codedQuartic (pairIx (first c) (first r) hleft) (pairIx (second c) (second r) hright) := by
        fin_cases r <;> fin_cases c <;> first | contradiction | decide +revert
      have hcAll (a b : Fin 6) : (codedQuartic a b).card = 4 := by
        fin_cases a <;> fin_cases b <;> decide
      have hc := hcAll (pairIx (first c) (first r) hleft) (pairIx (second c) (second r) hright)
      have hin : inputM c ⊆ outputM r := hs.mpr ⟨hleft, hright⟩
      simp only [compressedBlock, Matrix.submatrix_apply, block, rowM, colM,
        hg.1, hg.2, true_and, if_true, multiplication, P07GlobalUpper.multiplication,
        hin, hc, hd]
      exact hcoeff (pairIx (first c) (first r) hleft) (pairIx (second c) (second r) hright)

theorem middle_M_rank_bridge (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (compressedBlock f (1, 1)).rank = PlaneProof.rk PlaneProof.M p s := by
  have hmatrix : (compressedBlock f (1, 1)).submatrix rowMEquiv colMEquiv =
      finiteMatrix 16 16 (PlaneProof.table PlaneProof.M p s) := by
    ext r c
    change compressedBlock f (1, 1) (rowM r) (colM c) = _
    rw [actual_M_entry f p s hcoeff, grid_M_entry]
  have hrank := Matrix.rank_submatrix (compressedBlock f (1, 1)) rowMEquiv colMEquiv
  rw [hmatrix] at hrank
  have hgrid := rectangle_rank_eq_finite 16 16
    (fun r c => PlaneProof.wire (PlaneProof.pairCode (c/4) (r/4))
      (PlaneProof.pairCode (c%4) (r%4))) p s
  change PlaneProof.rk PlaneProof.M p s = _ at hgrid
  exact hrank.symm.trans hgrid.symm

end
end P07MiddleBridge

open P07BlockBridge P07SupportRank P07CoefficientBridge

theorem P07MiddleRankInternal (f : Support → ZMod 2) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (compressedBlock f (1, 1)).rank = PlaneProof.rk PlaneProof.M p s :=
  P07MiddleBridge.middle_M_rank_bridge f p s hcoeff

theorem P07MiddleRank (f : P07BlockBridge.Support → ZMod 2) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (P07CoefficientBridge.codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (P07SupportRank.compressedBlock f (1, 1)).rank = PlaneProof.rk PlaneProof.M p s :=
  P07MiddleRankInternal f p s hcoeff

#print axioms P07MiddleRank

/-! Identifies one of the nine actual pure-(2,2) multiplication blocks with
the coefficient matrix used by the existing finite rank classification. -/

namespace P07CoefficientBridge

open P07BlockBridge P07RankUpper P07SupportRank P07GridRank P07GridBridge

noncomputable section

abbrev F := ZMod 2

abbrev Out := {s : Support // s ∈ grade 2 4}
abbrev In := {s : Support // s ∈ grade 0 2}

def rowOf (i : Fin 6) : Out := ⟨(allLeft \ leftPair i) ∪ allRight, by fin_cases i <;> decide⟩
def colOf (j : Fin 6) : In := ⟨rightPair j, by fin_cases j <;> decide⟩

noncomputable def rowEquiv : Fin 6 ≃ Out := Equiv.ofBijective rowOf (by
  apply (Fintype.bijective_iff_injective_and_card rowOf).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

noncomputable def colEquiv : Fin 6 ≃ In := Equiv.ofBijective colOf (by
  apply (Fintype.bijective_iff_injective_and_card colOf).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

theorem actual_coefficient_entry (f : Support → F) (i j : Fin 6) :
    compressedBlock f (0, 2) (rowOf i) (colOf j) = f (codedQuartic i j) := by
  have hg : leftDegree (rightPair j) = 0 ∧ rightDegree (rightPair j) = 2 := by
    fin_cases j <;> decide
  have hs : rightPair j ⊆ (allLeft \ leftPair i) ∪ allRight := by
    fin_cases i <;> fin_cases j <;> decide
  have hd : ((allLeft \ leftPair i) ∪ allRight) \ rightPair j = codedQuartic i j := by
    fin_cases i <;> fin_cases j <;> decide
  have hc : (codedQuartic i j).card = 4 := by
    fin_cases i <;> fin_cases j <;> decide
  simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
    rowOf, colOf, hg.1, hg.2, hs, hd, hc]

theorem grid_coefficient_entry (p s : ℕ) (i j : Fin 6) :
    finiteMatrix 6 6 (PlaneProof.table PlaneProof.C p s) i j =
      PlaneProof.coeff p s (PlaneProof.wire i.val j.val) := by
  fin_cases i <;> fin_cases j <;>
    rfl

/-- Under explicit equality of all 36 coefficients, the full actual (0,2)
bidegree block has the rank computed by the surrogate's C grid. -/
theorem coefficient_block_rank_bridge (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (compressedBlock f (0, 2)).rank = PlaneProof.rk PlaneProof.C p s := by
  have hmatrix : (compressedBlock f (0, 2)).submatrix rowEquiv colEquiv =
      finiteMatrix 6 6 (PlaneProof.table PlaneProof.C p s) := by
    ext i j
    change compressedBlock f (0, 2) (rowOf i) (colOf j) = _
    rw [actual_coefficient_entry, grid_coefficient_entry, hcoeff]
  have hrank := Matrix.rank_submatrix (compressedBlock f (0, 2)) rowEquiv colEquiv
  rw [hmatrix] at hrank
  have hgrid := rectangle_rank_eq_finite 6 6 PlaneProof.wire p s
  change PlaneProof.rk PlaneProof.C p s = _ at hgrid
  exact hrank.symm.trans hgrid.symm

end
end P07CoefficientBridge


set_option maxRecDepth 4000

/-! Complementing all eight variables and transposing identifies opposite
bidegree multiplication blocks in the pure-(2,2) square-zero algebra. -/

namespace P07BlockDuality

open P07BlockBridge P07RankUpper P07SupportRank

noncomputable section

abbrev F := ZMod 2

def complement (s : Support) : Support := Finset.univ \ s

def complementEquiv : Support ≃ Support where
  toFun := complement
  invFun := complement
  left_inv s := Finset.sdiff_sdiff_eq_self (Finset.subset_univ s)
  right_inv s := Finset.sdiff_sdiff_eq_self (Finset.subset_univ s)

def flip (i : Fin 3) : Fin 3 := ⟨2 - i.val, by omega⟩
def flipGrade (g : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (flip g.1, flip g.2)

theorem complement_left_degree (s : Support) :
    leftDegree (complement s) + leftDegree s = 4 := by
  have hall : ∀ s : Support, leftDegree (complement s) + leftDegree s = 4 := by decide
  exact hall s

theorem complement_right_degree (s : Support) :
    rightDegree (complement s) + rightDegree s = 4 := by
  have hall : ∀ s : Support, rightDegree (complement s) + rightDegree s = 4 := by decide
  exact hall s

theorem complement_multiplication (f : Support → F) (output input : Support) :
    multiplication f (complement input) (complement output) = multiplication f output input := by
  have hs : complement output ⊆ complement input ↔ input ⊆ output := by
    simp only [complement, Finset.subset_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
    constructor
    · intro h x hx
      by_contra hy
      exact (h hy) hx
    · intro h x hx hy
      exact hx (h hy)
  have hd : complement input \ complement output = output \ input := by
    ext x
    simp [complement]
    tauto
  simp [multiplication, P07GlobalUpper.multiplication, hs, hd]

theorem opposite_block_entry (f : Support → F) (hf : Pure22 f)
    (g : Fin 3 × Fin 3) (output input : Support) :
    block f g output input =
      block f (flipGrade g) (complement input) (complement output) := by
  have hm := complement_multiplication f output input
  by_cases hz : multiplication f output input = 0
  · have hz' : multiplication f (complement input) (complement output) = 0 := hm.trans hz
    simp [block, hz, hz']
  · have hsupport := multiplication_support f hf output input hz
    have hl := complement_left_degree output
    have hr := complement_right_degree output
    have hgrade : (leftDegree input = g.1.val ∧ rightDegree input = g.2.val) ↔
        (leftDegree (complement output) = (flipGrade g).1.val ∧
         rightDegree (complement output) = (flipGrade g).2.val) := by
      dsimp [flipGrade, flip]
      have g1 := g.1.isLt
      have g2 := g.2.isLt
      omega
    by_cases hg : leftDegree input = g.1.val ∧ rightDegree input = g.2.val
    · simp [block, hg, hgrade.mp hg, hm]
    · have hn := mt hgrade.mpr hg
      simp [block, hg, hn, hm]

/-- Opposite (a,b) and (2−a,2−b) blocks have exactly the same rank. -/
theorem opposite_blocks_rank (f : Support → F) (hf : Pure22 f)
    (g : Fin 3 × Fin 3) :
    (block f g).rank = (block f (flipGrade g)).rank := by
  have heq : block f g = ((block f (flipGrade g)).transpose).submatrix
      complementEquiv complementEquiv := by
    ext output input
    exact opposite_block_entry f hf g output input
  rw [heq, Matrix.rank_submatrix, Matrix.rank_transpose]

/-- The nine-block sum reduces to four doubled ranks plus the central rank. -/
theorem actual_rank_five_blocks (f : Support → F) (hf : Pure22 f) :
    (multiplication f).rank =
      2 * ((block f (0,0)).rank + (block f (0,1)).rank +
           (block f (0,2)).rank + (block f (1,0)).rank) +
      (block f (1,1)).rank := by
  have h00 := opposite_blocks_rank f hf (0,0)
  have h01 := opposite_blocks_rank f hf (0,1)
  have h02 := opposite_blocks_rank f hf (0,2)
  have h10 := opposite_blocks_rank f hf (1,0)
  simp [flipGrade, flip] at h00 h01 h02 h10
  rw [P07RankExact.actual_rank_eq_sum_blocks f hf]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero, Nat.add_zero]
  norm_num at h00 h01 h02 h10 ⊢
  omega

end
end P07BlockDuality


/-! Match the actual (1,0)-input multiplication block with the X flattening
used by the pure-(2,2) finite classification. -/

set_option maxRecDepth 4000

namespace P07SideXBridge

open P07BlockBridge P07RankUpper P07SupportRank P07GridRank P07GridBridge
open P07CoefficientBridge

noncomputable section

abbrev F := ZMod 2

def missing (r : Fin 24) : Fin 4 := ⟨r.val / 6, by omega⟩
def rightIx (r : Fin 24) : Fin 6 := ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩
def outputX (r : Fin 24) : Support :=
  (allLeft \ leftOne (missing r)) ∪ (allRight \ rightPair (rightIx r))

abbrev OutX := {s : Support // s ∈ grade 3 2}
abbrev InX := {s : Support // s ∈ grade 1 0}
def rowX (r : Fin 24) : OutX := ⟨outputX r, by fin_cases r <;> decide⟩
def colX (i : Fin 4) : InX := ⟨leftOne i, by fin_cases i <;> decide⟩

noncomputable def rowXEquiv : Fin 24 ≃ OutX := Equiv.ofBijective rowX (by
  apply (Fintype.bijective_iff_injective_and_card rowX).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

noncomputable def colXEquiv : Fin 4 ≃ InX := Equiv.ofBijective colX (by
  apply (Fintype.bijective_iff_injective_and_card colX).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

theorem grid_X_entry (p s : ℕ) (r : Fin 24) (i : Fin 4) :
    finiteMatrix 24 4 (PlaneProof.table PlaneProof.X p s) r i =
      PlaneProof.coeff p s (PlaneProof.wire (PlaneProof.pairCode i.val (missing r).val)
        (rightIx r).val) := by
  fin_cases r <;> fin_cases i <;> rfl

theorem actual_X_entry (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val))
    (r : Fin 24) (i : Fin 4) :
    compressedBlock f (1, 0) (rowX r) (colX i) =
      PlaneProof.coeff p s (PlaneProof.wire (PlaneProof.pairCode i.val (missing r).val)
        (rightIx r).val) := by
  have hg : leftDegree (leftOne i) = 1 ∧ rightDegree (leftOne i) = 0 := by
    fin_cases i <;> decide
  have hs : leftOne i ⊆ outputX r ↔ i ≠ missing r := by
    fin_cases r <;> fin_cases i <;> decide
  by_cases h : i = missing r
  · have hn : ¬ leftOne i ⊆ outputX r := by simpa [h] using hs
    have hp : PlaneProof.pairCode i.val (missing r).val = 6 := by
      rw [← h]
      fin_cases i <;> rfl
    simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
      rowX, colX, hg.1, hg.2, hn, hp, PlaneProof.wire, PlaneProof.coeff]
  · have hd : outputX r \ leftOne i = codedQuartic (pairIx i (missing r) h) (rightIx r) := by
      fin_cases r <;> fin_cases i <;> first | contradiction | decide +revert
    have hcAll (a b : Fin 6) : (codedQuartic a b).card = 4 := by
      fin_cases a <;> fin_cases b <;> decide
    have hc := hcAll (pairIx i (missing r) h) (rightIx r)
    have hin : leftOne i ⊆ outputX r := hs.mpr h
    simp only [compressedBlock, Matrix.submatrix_apply, block, rowX, colX,
      hg.1, hg.2, true_and, if_true, multiplication, P07GlobalUpper.multiplication,
      hin, hc, hd]
    exact hcoeff (pairIx i (missing r) h) (rightIx r)

theorem side_X_rank_bridge (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (compressedBlock f (1, 0)).rank = PlaneProof.rk PlaneProof.X p s := by
  have hmatrix : (compressedBlock f (1, 0)).submatrix rowXEquiv colXEquiv =
      finiteMatrix 24 4 (PlaneProof.table PlaneProof.X p s) := by
    ext r i
    change compressedBlock f (1, 0) (rowX r) (colX i) = _
    rw [actual_X_entry f p s hcoeff, grid_X_entry]
  have hrank := Matrix.rank_submatrix (compressedBlock f (1, 0)) rowXEquiv colXEquiv
  rw [hmatrix] at hrank
  have hgrid := rectangle_rank_eq_finite 24 4
    (fun r i => PlaneProof.wire (PlaneProof.pairCode i (r/6)) (r%6)) p s
  change PlaneProof.rk PlaneProof.X p s = _ at hgrid
  exact hrank.symm.trans hgrid.symm

end
end P07SideXBridge


/-! Match the actual (0,1)-input multiplication block with the Y flattening. -/

set_option maxRecDepth 4000

namespace P07SideYBridge

open P07BlockBridge P07RankUpper P07SupportRank P07GridRank P07GridBridge
open P07CoefficientBridge P07SideXBridge

noncomputable section

abbrev F := ZMod 2

def missingY (r : Fin 24) : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
def leftIx (r : Fin 24) : Fin 6 := ⟨r.val / 4, by omega⟩
def outputY (r : Fin 24) : Support :=
  (allLeft \ leftPair (leftIx r)) ∪ (allRight \ rightOne (missingY r))

abbrev OutY := {s : Support // s ∈ grade 2 3}
abbrev InY := {s : Support // s ∈ grade 0 1}
def rowY (r : Fin 24) : OutY := ⟨outputY r, by fin_cases r <;> decide⟩
def colY (j : Fin 4) : InY := ⟨rightOne j, by fin_cases j <;> decide⟩

noncomputable def rowYEquiv : Fin 24 ≃ OutY := Equiv.ofBijective rowY (by
  apply (Fintype.bijective_iff_injective_and_card rowY).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

noncomputable def colYEquiv : Fin 4 ≃ InY := Equiv.ofBijective colY (by
  apply (Fintype.bijective_iff_injective_and_card colY).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

theorem grid_Y_entry (p s : ℕ) (r : Fin 24) (j : Fin 4) :
    finiteMatrix 24 4 (PlaneProof.table PlaneProof.Y p s) r j =
      PlaneProof.coeff p s (PlaneProof.wire (leftIx r).val
        (PlaneProof.pairCode (missingY r).val j.val)) := by
  fin_cases r <;> fin_cases j <;> rfl

theorem actual_Y_entry (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val))
    (r : Fin 24) (j : Fin 4) :
    compressedBlock f (0, 1) (rowY r) (colY j) =
      PlaneProof.coeff p s (PlaneProof.wire (leftIx r).val
        (PlaneProof.pairCode (missingY r).val j.val)) := by
  have hg : leftDegree (rightOne j) = 0 ∧ rightDegree (rightOne j) = 1 := by
    fin_cases j <;> decide
  have hs : rightOne j ⊆ outputY r ↔ missingY r ≠ j := by
    fin_cases r <;> fin_cases j <;> decide
  by_cases h : missingY r = j
  · have hn : ¬ rightOne j ⊆ outputY r := by simpa [h] using hs
    have hp : PlaneProof.pairCode (missingY r).val j.val = 6 := by
      rw [h]
      fin_cases j <;> rfl
    simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
      rowY, colY, hg.1, hg.2, hn, hp, PlaneProof.wire, PlaneProof.coeff]
  · have hd : outputY r \ rightOne j = codedQuartic (leftIx r) (pairIx (missingY r) j h) := by
      fin_cases r <;> fin_cases j <;> first | contradiction | decide +revert
    have hcAll (a b : Fin 6) : (codedQuartic a b).card = 4 := by
      fin_cases a <;> fin_cases b <;> decide
    have hc := hcAll (leftIx r) (pairIx (missingY r) j h)
    have hin : rightOne j ⊆ outputY r := hs.mpr h
    simp only [compressedBlock, Matrix.submatrix_apply, block, rowY, colY,
      hg.1, hg.2, true_and, if_true, multiplication, P07GlobalUpper.multiplication,
      hin, hc, hd]
    exact hcoeff (leftIx r) (pairIx (missingY r) j h)

theorem side_Y_rank_bridge (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (compressedBlock f (0, 1)).rank = PlaneProof.rk PlaneProof.Y p s := by
  have hmatrix : (compressedBlock f (0, 1)).submatrix rowYEquiv colYEquiv =
      finiteMatrix 24 4 (PlaneProof.table PlaneProof.Y p s) := by
    ext r j
    change compressedBlock f (0, 1) (rowY r) (colY j) = _
    rw [actual_Y_entry f p s hcoeff, grid_Y_entry]
  have hrank := Matrix.rank_submatrix (compressedBlock f (0, 1)) rowYEquiv colYEquiv
  rw [hmatrix] at hrank
  have hgrid := rectangle_rank_eq_finite 24 4
    (fun r j => PlaneProof.wire (r/4) (PlaneProof.pairCode (r%4) j)) p s
  change PlaneProof.rk PlaneProof.Y p s = _ at hgrid
  exact hrank.symm.trans hgrid.symm

end
end P07SideYBridge


/-! The two extreme bidegree blocks have rank zero exactly for the zero
coefficient matrix, and otherwise have rank one. -/

set_option maxRecDepth 4000

namespace P07ExtremeBridge

open P07BlockBridge P07RankUpper P07SupportRank P07CoefficientBridge

noncomputable section

abbrev F := ZMod 2
abbrev Quartic := {s : Support // s ∈ grade 2 2}

def quarticOf (ij : Fin 6 × Fin 6) : Quartic :=
  ⟨codedQuartic ij.1 ij.2, by
    rcases ij with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> decide⟩

noncomputable def quarticEquiv : (Fin 6 × Fin 6) ≃ Quartic :=
  Equiv.ofBijective quarticOf (by
    apply (Fintype.bijective_iff_injective_and_card quarticOf).mpr
    constructor
    · decide
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      decide)

theorem only_empty_input (s : Support) (h : s ∈ grade 0 0) : s = ∅ := by
  have hall : ∀ s : Support, s ∈ grade 0 0 → s = ∅ := by decide
  exact hall s h

theorem coded_quartic_card (i j : Fin 6) : (codedQuartic i j).card = 4 := by
  fin_cases i <;> fin_cases j <;> decide

def emptyInput : {s : Support // s ∈ grade 0 0} := ⟨∅, by decide⟩

theorem extreme_entry (f : Support → F) (ij : Fin 6 × Fin 6) :
    compressedBlock f (0, 0) (quarticOf ij) emptyInput = f (codedQuartic ij.1 ij.2) := by
  have hc := coded_quartic_card ij.1 ij.2
  simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
    quarticOf, emptyInput, leftDegree, rightDegree, hc]

theorem matrix_rank_zero_iff {α β : Type} [Fintype α] [Fintype β]
    (A : Matrix α β F) : A.rank = 0 ↔ A = 0 := by
  classical
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  constructor
  · intro h
    ext i j
    have hi := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hi
  · intro h
    rw [h, Matrix.mulVecLin_zero]

theorem zero_extreme_iff_coeff (f : Support → F) :
    compressedBlock f (0,0) = 0 ↔ ∀ i j, f (codedQuartic i j) = 0 := by
  constructor
  · intro h i j
    have hh := congrFun (congrFun h (quarticOf (i,j))) emptyInput
    simpa [extreme_entry] using hh
  · intro h
    ext q e
    obtain ⟨ij, hij⟩ := quarticEquiv.surjective q
    have he : e = emptyInput := by
      apply Subtype.ext
      exact only_empty_input e.val e.property
    subst e
    subst q
    change compressedBlock f (0,0) (quarticOf ij) emptyInput = 0
    rw [extreme_entry]
    exact h ij.1 ij.2

theorem zero_coefficient_block_iff_coeff (f : Support → F) :
    compressedBlock f (0,2) = 0 ↔ ∀ i j, f (codedQuartic i j) = 0 := by
  constructor
  · intro h i j
    have hh := congrFun (congrFun h (rowOf i)) (colOf j)
    simpa [actual_coefficient_entry] using hh
  · intro h
    ext r c
    obtain ⟨i, hi⟩ := rowEquiv.surjective r
    obtain ⟨j, hj⟩ := colEquiv.surjective c
    change rowOf i = r at hi
    change colOf j = c at hj
    subst r
    subst c
    simpa [actual_coefficient_entry] using h i j

theorem extreme_rank_eq_indicator (f : Support → F) :
    (compressedBlock f (0,0)).rank =
      if (compressedBlock f (0,2)).rank = 0 then 0 else 1 := by
  have hzero : (compressedBlock f (0,0)).rank = 0 ↔
      (compressedBlock f (0,2)).rank = 0 := by
    rw [matrix_rank_zero_iff, matrix_rank_zero_iff, zero_extreme_iff_coeff,
      zero_coefficient_block_iff_coeff]
  have hle : (compressedBlock f (0,0)).rank ≤ 1 := by
    calc
      (compressedBlock f (0,0)).rank ≤ Fintype.card {s : Support // s ∈ grade 0 0} :=
        Matrix.rank_le_card_width _
      _ = 1 := by rw [Fintype.card_coe]; decide
  by_cases hz : (compressedBlock f (0,2)).rank = 0
  · simp [hz, hzero.mpr hz]
  · have hn := mt hzero.mp hz
    have hr : (compressedBlock f (0,0)).rank = 1 := by omega
    simp [hz, hr]

end
end P07ExtremeBridge


/-! The existing finite classification computes the rank of the actual
square-zero multiplication matrix whenever its 36 coefficients agree. -/

namespace P07ActualSurrogate

open P07BlockBridge P07RankUpper P07SupportRank P07CoefficientBridge
open P07BlockDuality P07SideXBridge P07SideYBridge P07MiddleBridge P07ExtremeBridge

noncomputable section

abbrev F := ZMod 2

theorem actual_rank_eq_classification_rank (f : Support → F) (hf : Pure22 f)
    (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (multiplication f).rank =
      PlaneProof.total (PlaneProof.rk PlaneProof.C p s)
        (PlaneProof.rk PlaneProof.X p s) (PlaneProof.rk PlaneProof.Y p s)
        (PlaneProof.rk PlaneProof.M p s) := by
  rw [actual_rank_five_blocks f hf]
  rw [block_rank_eq_compressed f hf (0,0), block_rank_eq_compressed f hf (0,1),
    block_rank_eq_compressed f hf (0,2), block_rank_eq_compressed f hf (1,0),
    block_rank_eq_compressed f hf (1,1)]
  rw [extreme_rank_eq_indicator, coefficient_block_rank_bridge f p s hcoeff,
    side_Y_rank_bridge f p s hcoeff, side_X_rank_bridge f p s hcoeff,
    middle_M_rank_bridge f p s hcoeff]
  unfold PlaneProof.total
  omega

end
end P07ActualSurrogate


/-! A genuine, two-way 36-bit representation of every pure-(2,2) quartic. -/

namespace P07CoefficientEncoding

open P07BlockBridge P07RankUpper P07CoefficientBridge P07ExtremeBridge
open P07ActualSurrogate

noncomputable section

abbrev F := ZMod 2

/-- Bits are packed least-significant first, without any finite search. -/
def encode : (ℕ → Bool) → ℕ → ℕ
  | _, 0 => 0
  | bits, n+1 => Nat.bit (bits 0) (encode (fun i => bits (i+1)) n)

theorem encode_bit (bits : ℕ → Bool) (n i : ℕ) (hi : i < n) :
    (encode bits n).testBit i = bits i := by
  induction n generalizing bits i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [encode, Nat.testBit_bit_zero]
    | succ i =>
      simp only [encode, Nat.testBit_bit_succ]
      exact ih _ i (by omega)

theorem encode_bound (bits : ℕ → Bool) (n : ℕ) : encode bits n < 2^n := by
  induction n generalizing bits with
  | zero => simp [encode]
  | succ n ih =>
    have h := ih (fun i => bits (i+1))
    cases hb : bits 0 <;> simp [encode, hb, Nat.bit, Nat.pow_succ] <;> omega

def bitAt (f : Support → F) (k : ℕ) : Bool :=
  if h : k < 36 then
    decide (f (codedQuartic ⟨k/6, by omega⟩ ⟨k%6, Nat.mod_lt _ (by decide)⟩) = 1)
  else false

theorem bitAt_wire (f : Support → F) (i j : Fin 6) :
    bitAt f (PlaneProof.wire i.val j.val) = decide (f (codedQuartic i j) = 1) := by
  have hi := i.isLt
  have hj := j.isLt
  have hk : 6 * i.val + j.val < 36 := by omega
  have hd : (6 * i.val + j.val) / 6 = i.val := by omega
  have hm : (6 * i.val + j.val) % 6 = j.val := by omega
  simp [bitAt, PlaneProof.wire, hi, hj, hk, hd, hm]

theorem bv_decide_eq (a : F) : PlaneProof.bv (decide (a = 1)) = a := by
  fin_cases a
  · change PlaneProof.bv (decide ((0 : F) = 1)) = 0
    have hn : (0 : F) ≠ 1 := by norm_num
    simp [PlaneProof.bv, hn]
  · change PlaneProof.bv (decide ((1 : F) = 1)) = 1
    simp [PlaneProof.bv]

/-- Every actual 6×6 coefficient table has two bounded 18-bit words. -/
theorem encode_coefficients (f : Support → F) :
    ∃ p < PlaneProof.lanes, ∃ s < PlaneProof.lanes,
      ∀ i j : Fin 6,
        f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val) := by
  let p := encode (bitAt f) 18
  let s := encode (fun k => bitAt f (18+k)) 18
  have hp : p < PlaneProof.lanes := encode_bound _ 18
  have hs : s < PlaneProof.lanes := encode_bound _ 18
  refine ⟨p, hp, s, hs, ?_⟩
  intro i j
  have hw : PlaneProof.wire i.val j.val < 36 := by
    simp [PlaneProof.wire, i.isLt, j.isLt]
    omega
  unfold PlaneProof.coeff
  by_cases h : PlaneProof.wire i.val j.val < 18
  · simp only [h, if_true]
    rw [show p = encode (bitAt f) 18 from rfl, encode_bit _ 18 _ h, bitAt_wire, bv_decide_eq]
  · simp only [h, if_false, hw, if_true]
    have hi : PlaneProof.wire i.val j.val - 18 < 18 := by omega
    rw [show s = encode (fun k => bitAt f (18+k)) 18 from rfl, encode_bit _ 18 _ hi]
    have hsimpl : 18 + (PlaneProof.wire i.val j.val - 18) = PlaneProof.wire i.val j.val := by omega
    rw [hsimpl, bitAt_wire, bv_decide_eq]

def decode (p s : ℕ) (q : Support) : F :=
  if h : q ∈ grade 2 2 then
    let ij := quarticEquiv.symm ⟨q, h⟩
    PlaneProof.coeff p s (PlaneProof.wire ij.1.val ij.2.val)
  else 0

theorem decode_pure (p s : ℕ) : Pure22 (decode p s) := by
  intro q hn
  by_cases h : q ∈ grade 2 2
  · simpa [grade] using h
  · simp [decode, h] at hn

theorem decode_coefficients (p s : ℕ) (i j : Fin 6) :
    decode p s (codedQuartic i j) =
      PlaneProof.coeff p s (PlaneProof.wire i.val j.val) := by
  have hq : codedQuartic i j ∈ grade 2 2 := (quarticOf (i,j)).property
  simp only [decode, dif_pos hq]
  change PlaneProof.coeff p s
    (PlaneProof.wire (quarticEquiv.symm (quarticOf (i,j))).1.val
      (quarticEquiv.symm (quarticOf (i,j))).2.val) = _
  have heq : quarticEquiv.symm (quarticOf (i,j)) = (i,j) := by
    change quarticEquiv.symm (quarticEquiv (i,j)) = (i,j)
    exact quarticEquiv.symm_apply_apply (i,j)
  rw [heq]

end
end P07CoefficientEncoding


/-! Full 29-pair coefficient-rank/multiplication-rank spectrum for actual
pure-(2,2) quartics in the eight-variable square-zero algebra over F₂. -/

namespace P07ActualSpectrum

open P07BlockBridge P07RankUpper P07SupportRank P07CoefficientBridge
open P07ActualSurrogate P07CoefficientEncoding

noncomputable section

abbrev F := ZMod 2

/-- Each listed pair is realized by an actual quartic, and every actual
pure-(2,2) quartic has a listed pair. The first component is the rank of the
actual coefficient block, the second that of the full 256×256 multiplication
matrix. The finite classification is linked through a bijective coefficient
encoding and exact equality of all constituent block ranks. -/
theorem pure22_actual_complete_rank_pairs (z : ℕ × ℕ) :
    (∃ f : Support → F, Pure22 f ∧
      ((compressedBlock f (0,2)).rank, (multiplication f).rank) = z) ↔
      z ∈ PlaneProof.spectrum := by
  constructor
  · rintro ⟨f, hf, hpair⟩
    obtain ⟨p, hp, s, hs, hcoeff⟩ := encode_coefficients f
    apply (P07PureTheorem z).mp
    refine ⟨p, hp, s, hs, ?_⟩
    unfold PlaneProof.ranks
    rw [← actual_rank_eq_classification_rank f hf p s hcoeff,
      ← coefficient_block_rank_bridge f p s hcoeff]
    exact hpair
  · intro hz
    obtain ⟨p, hp, s, hs, hpair⟩ := (P07PureTheorem z).mpr hz
    refine ⟨decode p s, decode_pure p s, ?_⟩
    have hcoeff := decode_coefficients p s
    rw [coefficient_block_rank_bridge (decode p s) p s hcoeff,
      actual_rank_eq_classification_rank (decode p s) (decode_pure p s) p s hcoeff]
    exact hpair

end
end P07ActualSpectrum

open P07BlockBridge P07SupportRank

theorem solution (z : ℕ × ℕ) :
    (∃ f : Support → ZMod 2, Pure22 f ∧
      ((compressedBlock f (0,2)).rank, (multiplication f).rank) = z) ↔
      z ∈ PlaneProof.spectrum :=
  P07ActualSpectrum.pure22_actual_complete_rank_pairs z

#print axioms solution
