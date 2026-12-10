-- Prove2me | solution 1 for MatchVec3.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T02:43:20.757043+00:00
-- url     : https://prove2.me/submissions/8fdc195b-eb0d-4f0f-b33c-9bbd88de00f2

/- Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import Mathlib
import Definitions.hex_4f.hex_f2.Def_MatchVec3_MV

set_option autoImplicit false

/-!
Solution for MatchVec3.theorem_1_2 (idx 604).

Structure: the DeepMind formal-papers-2026 formalization of arXiv:2608.27859
(Saraogi, "Improved Subexponential Upper Bounds for 3-Restricted Matching Vector
Families") is inlined below (PaperLib + Papers.arxiv_2608_27859, ported from
Lean v4.36.0/Mathlib-later to the platform's v4.33.1/Mathlib 0df444a; see report.md
for the list of port edits), followed by bridges:
  * platform `MatchVec3.MV`/`IsRestricted` (image-card ≤ 3) equals DM
    `maxRestrictedMVFSize` (`∃ S, |S|+1 ≤ 3`) — used only for r = 3;
  * base conversion 2^x = exp(x·log 2);
  * dropping the candidate's `(m:ℝ) ≤ √n` hypothesis for n < m² via
    MV ≤ m^n ≤ m^(m²), absorbed into the constant since √(n log n) ≥ √(2 log 2) > 0.
-/

/- ===== inlined: TauCetiRankAux.lean ===== -/


namespace Matrix

theorem rank_neg_aux {m n R : Type*} [Fintype n] [CommRing R] (A : Matrix m n R) :
    (-A).rank = A.rank := by
  simpa using rank_smul_of_mem_nonZeroDivisors A (isUnit_one (M := R)).neg.mem_nonZeroDivisors

theorem rank_add_le_aux {K : Type*} [Field K] {m n : Type*} [Fintype n]
    (A B : Matrix m n K) :
    (A + B).rank ≤ A.rank + B.rank := by
  classical
  show Module.finrank K (LinearMap.range (A + B).mulVecLin) ≤ _
  rw [mulVecLin_add]
  refine (Submodule.finrank_mono ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A.mulVecLin)
      (LinearMap.range B.mulVecLin))
  exact LinearMap.range_add_le A.mulVecLin B.mulVecLin

theorem rank_hadamard_le_aux {m n K : Type*} [Fintype n] [Field K]
    (A B : Matrix m n K) :
    (A ⊙ B).rank ≤ A.rank * B.rank := by
  classical
  -- Generalize: if A = L * R through Fin a and B = L' * R' through Fin b, bound holds.
  have key : ∀ {a b : ℕ} (L : Matrix m (Fin a) K) (R : Matrix (Fin a) n K)
      (L' : Matrix m (Fin b) K) (R' : Matrix (Fin b) n K),
      ((L * R) ⊙ (L' * R')).rank ≤ a * b := by
    intro a b L R L' R'
    have h : (L * R) ⊙ (L' * R') =
        (Matrix.of fun (i : m) (q : Fin a × Fin b) => L i q.1 * L' i q.2) *
        (Matrix.of fun (q : Fin a × Fin b) (j : n) => R q.1 j * R' q.2 j) := by
      ext i j
      simp [Matrix.mul_apply, Matrix.hadamard_apply, Fintype.sum_prod_type]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro x _; apply Finset.sum_congr rfl; intro y _; ring
    rw [h]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    simp
  -- Factor each matrix through Fin (rank) using a basis of its column span.
  have fac : ∀ (X : Matrix m n K), ∃ (L : Matrix m (Fin X.rank) K) (R : Matrix (Fin X.rank) n K), X = L * R := by
    intro X
    classical
    have hspan : X.rank = Module.finrank K (Submodule.span K (Set.range X.col)) :=
      rank_eq_finrank_span_cols X
    set V := Submodule.span K (Set.range X.col) with hV
    have hcol : ∀ j, X.col j ∈ V := fun j => Submodule.subset_span ⟨j, rfl⟩
    have : Module.Finite K V := Module.Finite.span_of_finite K (Set.finite_range X.col)
    have hb : Module.finrank K V = X.rank := hspan.symm
    let b := Module.finBasisOfFinrankEq K V hb
    refine ⟨Matrix.of fun i t => (b t : m → K) i, Matrix.of fun t j => b.repr (⟨X.col j, hcol j⟩ : V) t, ?_⟩
    ext i j
    have hrep : (⟨X.col j, hcol j⟩ : V) = ∑ t, (b.repr (⟨X.col j, hcol j⟩ : V) t) • b t :=
      (b.sum_repr (⟨X.col j, hcol j⟩ : V)).symm
    have hi : X i j = ∑ t, (b t : m → K) i * b.repr (⟨X.col j, hcol j⟩ : V) t := by
      have h2 := congrArg (fun v : V => (v : m → K) i) hrep
      simp only [Submodule.coe_sum, Finset.sum_apply, Pi.smul_apply, Submodule.coe_smul, smul_eq_mul] at h2
      calc X i j = X.col j i := rfl
        _ = ∑ t, b.repr (⟨X.col j, hcol j⟩ : V) t * (b t : m → K) i := h2
        _ = ∑ t, (b t : m → K) i * b.repr (⟨X.col j, hcol j⟩ : V) t :=
            Finset.sum_congr rfl fun t _ => mul_comm _ _
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact hi
  obtain ⟨L, R, hA⟩ := fac A
  obtain ⟨L', R', hB⟩ := fac B
  conv_lhs => rw [hA, hB]
  exact key L R L' R'

end Matrix

/- ===== inlined: PaperLib/InformationTheory/Coding/LocallyDecodable.lean ===== -/



/-!
# Locally Decodable Codes and Adaptive Oracle Query Algorithms

This module formalizes adaptive `r`-query oracle decoding algorithms (`OracleQueryAlg`) and
`(r, δ, ε)`-locally decodable codes (`LocallyDecodableDecoder` and `IsLocallyDecodableCode`)
over arbitrary alphabets, together with monotonicity laws, positive witnesses for systematic and
repetition codes, an injectivity obstruction, and a concrete negative witness.

## Main declarations

* `InformationTheory.OracleQueryAlg`: adaptive decision trees making at most `r` queries to an
  oracle `y : Fin N → A`, with constructors `OracleQueryAlg.output` and `OracleQueryAlg.query`.
* `InformationTheory.OracleQueryAlg.run`, `InformationTheory.OracleQueryAlg.queriesMade`,
  `InformationTheory.OracleQueryAlg.queriesMade_le`, `InformationTheory.OracleQueryAlg.castLE`,
  `InformationTheory.OracleQueryAlg.run_castLE`, `InformationTheory.OracleQueryAlg.ofOneQuery`,
  `InformationTheory.OracleQueryAlg.ofThreeQueries`,
  `InformationTheory.OracleQueryAlg.queriedCoords`: execution semantics, query-count bounds,
  budget weakening, single-query and three-query constructors, and query localization.
* `InformationTheory.LocallyDecodableDecoder`, `InformationTheory.IsLocallyDecodableCode`,
  `InformationTheory.isLocallyDecodableCode_def`, `InformationTheory.isLocallyDecodableCode_iff`:
  randomized adaptive `(r, δ, ε)`-local decoders with a finite nonempty coin space and the
  corresponding code predicate.
* `InformationTheory.IsLocallyDecodableCode.mono_query`,
  `InformationTheory.IsLocallyDecodableCode.mono_error`,
  `InformationTheory.IsLocallyDecodableCode.mono_dist`,
  `InformationTheory.IsLocallyDecodableCode.mono`: monotonicity in the query budget `r`, error
  tolerance `ε`, and corruption radius `δ`.
* `InformationTheory.isLocallyDecodableCode_of_zero_msg`,
  `InformationTheory.isLocallyDecodableCode_of_systematic`,
  `InformationTheory.isLocallyDecodableCode_zero_error_of_trivial`,
  `InformationTheory.isLocallyDecodableCode_repetition`,
  `InformationTheory.isLocallyDecodableCode_repetition_three`: positive witnesses for trivial,
  systematic, and repetition codes.
* `InformationTheory.not_isLocallyDecodableCode_of_exists_eq_ne`,
  `InformationTheory.IsLocallyDecodableCode.injective`,
  `InformationTheory.not_isLocallyDecodableCode_zero_query`,
  `InformationTheory.not_isLocallyDecodableCode_proj`,
  `InformationTheory.not_isLocallyDecodableCode_proj_zmod_two`,
  `InformationTheory.exists_not_isLocallyDecodableCode`: general obstructions and concrete
  negative witnesses.
-/


namespace InformationTheory

/-! ### Adaptive oracle query algorithms -/

section OracleQueryAlg

universe u

/-- An adaptive oracle query algorithm over a codeword of length `N` and alphabet `A` that makes
**at most** `r` queries before outputting an element of `A`.

Using `output {r : ℕ}` allows early termination with fewer than `r` queries and remains inhabited
even when `N = 0`. -/
inductive OracleQueryAlg (N : ℕ) (A : Type u) : ℕ → Type u where
  /-- Terminate immediately and return `a : A` without making further queries. -/
  | output {r : ℕ} (a : A) : OracleQueryAlg N A r
  /-- Query coordinate `idx : Fin N` and branch adaptively using at most `r` remaining queries. -/
  | query {r : ℕ} (idx : Fin N) (next : A → OracleQueryAlg N A r) : OracleQueryAlg N A (r + 1)

namespace OracleQueryAlg

/-- Evaluate an adaptive oracle query algorithm on an oracle word `y : Fin N → A`. -/
def run {N : ℕ} {A : Type u} (y : Fin N → A) : {r : ℕ} → OracleQueryAlg N A r → A
  | _, .output a => a
  | _, .query idx next => (next (y idx)).run y

/-- Evaluating an immediate output returns its stored symbol. -/
@[simp]
theorem run_output {N r : ℕ} {A : Type u} (y : Fin N → A) (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).run y = a := by
  rfl

/-- Evaluating a query step reads `y idx` and runs the chosen continuation. -/
@[simp]
theorem run_query {N r : ℕ} {A : Type u} (y : Fin N → A) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).run y = (next (y idx)).run y := by
  rfl

/-- Exact number of adaptive queries made by an algorithm on oracle `y : Fin N → A`. -/
def queriesMade {N : ℕ} {A : Type u} (y : Fin N → A) : {r : ℕ} → OracleQueryAlg N A r → ℕ
  | _, .output _ => 0
  | _, .query idx next => 1 + (next (y idx)).queriesMade y

/-- An immediate output makes `0` queries. -/
@[simp]
theorem queriesMade_output {N r : ℕ} {A : Type u} (y : Fin N → A) (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).queriesMade y = 0 := by
  rfl

/-- A query step increases the query count on `y` by `1` over the continuation on `y idx`. -/
@[simp]
theorem queriesMade_query {N r : ℕ} {A : Type u} (y : Fin N → A) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).queriesMade y = 1 + (next (y idx)).queriesMade y := by
  rfl

/-- Any `OracleQueryAlg N A r` makes at most `r` queries on every oracle `y`. -/
theorem queriesMade_le {N r : ℕ} {A : Type u} (y : Fin N → A) (alg : OracleQueryAlg N A r) :
    alg.queriesMade y ≤ r := by
  induction alg with
  | output _ => exact Nat.zero_le _
  | query idx _ ih =>
    rw [queriesMade_query]
    have h := ih (y idx)
    omega

/-- Any `OracleQueryAlg 0 A r` over an empty codeword must terminate immediately with `output`. -/
theorem eq_output_of_zero {r : ℕ} {A : Type u} (alg : OracleQueryAlg 0 A r) :
    ∃ a : A, alg = OracleQueryAlg.output a := by
  cases alg with
  | output a => exact ⟨a, rfl⟩
  | query idx _ => exact idx.elim0

/-- On an empty codeword `N = 0`, every algorithm makes `0` queries. -/
theorem queriesMade_zero_len {r : ℕ} {A : Type u} (y : Fin 0 → A) (alg : OracleQueryAlg 0 A r) :
    alg.queriesMade y = 0 := by
  obtain ⟨a, rfl⟩ := alg.eq_output_of_zero
  rfl

/-- Weaken the query budget of an `OracleQueryAlg` from `r` to `r'` along `r ≤ r'`. -/
def castLE {N : ℕ} {A : Type u} :
    {r r' : ℕ} → r ≤ r' → OracleQueryAlg N A r → OracleQueryAlg N A r'
  | _, _, _, .output a => .output a
  | _, 0, h, .query _ _ => False.elim (Nat.not_succ_le_zero _ h)
  | _, _ + 1, h, .query idx next =>
      .query idx (fun a ↦ (next a).castLE (Nat.le_of_succ_le_succ h))

/-- Weakening the query budget of an immediate output produces the same immediate output. -/
@[simp]
theorem castLE_output {N r r' : ℕ} {A : Type u} (h : r ≤ r') (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).castLE h = OracleQueryAlg.output a := by
  cases r' <;> rfl

/-- Weakening the query budget of a query step distributes into its continuation. -/
@[simp]
theorem castLE_query {N r r' : ℕ} {A : Type u} (h : r + 1 ≤ r' + 1) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).castLE h =
      OracleQueryAlg.query idx (fun a ↦ (next a).castLE (Nat.le_of_succ_le_succ h)) := by
  rfl

/-- Weakening the query budget preserves the output of `OracleQueryAlg.run`. -/
@[simp]
theorem run_castLE {N r r' : ℕ} {A : Type u} (h : r ≤ r') (alg : OracleQueryAlg N A r)
    (y : Fin N → A) :
    (alg.castLE h).run y = alg.run y := by
  induction alg generalizing r' with
  | output a => simp
  | query idx next ih =>
    cases r' with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ r'' =>
      rw [castLE_query, run_query, run_query]
      exact ih (y idx) (Nat.le_of_succ_le_succ h)

/-- Weakening the query budget preserves the exact number of queries made on `y`. -/
@[simp]
theorem queriesMade_castLE {N r r' : ℕ} {A : Type u} (h : r ≤ r')
    (alg : OracleQueryAlg N A r) (y : Fin N → A) :
    (alg.castLE h).queriesMade y = alg.queriesMade y := by
  induction alg generalizing r' with
  | output a => simp
  | query idx next ih =>
    cases r' with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ r'' =>
      rw [castLE_query, queriesMade_query, queriesMade_query, ih (y idx)]

/-- Finset of codeword coordinates queried by `alg` on oracle `y : Fin N → A`. -/
def queriedCoords {N : ℕ} {A : Type u} (y : Fin N → A) :
    {r : ℕ} → OracleQueryAlg N A r → Finset (Fin N)
  | _, .output _ => ∅
  | _, .query idx next => insert idx ((next (y idx)).queriedCoords y)

/-- An immediate output queries no coordinates. -/
@[simp]
theorem queriedCoords_output {N r : ℕ} {A : Type u} (y : Fin N → A) (a : A) :
    (OracleQueryAlg.output a : OracleQueryAlg N A r).queriedCoords y = ∅ := by
  rfl

/-- A query step inserts the queried coordinate `idx` into the continuation's queried set. -/
@[simp]
theorem queriedCoords_query {N r : ℕ} {A : Type u} (y : Fin N → A) (idx : Fin N)
    (next : A → OracleQueryAlg N A r) :
    (OracleQueryAlg.query idx next).queriedCoords y =
      insert idx ((next (y idx)).queriedCoords y) := by
  rfl

/-- The number of distinct coordinates queried on `y` is at most `queriesMade y`. -/
theorem card_queriedCoords_le_queriesMade {N r : ℕ} {A : Type u} (y : Fin N → A)
    (alg : OracleQueryAlg N A r) :
    (alg.queriedCoords y).card ≤ alg.queriesMade y := by
  induction alg with
  | output _ => simp
  | query idx _ ih =>
    rw [queriedCoords_query, queriesMade_query]
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (ih (y idx)) 1 |>.trans_eq
      (Nat.add_comm _ 1))

/-- An `OracleQueryAlg N A r` queries at most `r` distinct coordinates on any oracle `y`. -/
theorem card_queriedCoords_le {N r : ℕ} {A : Type u} (y : Fin N → A)
    (alg : OracleQueryAlg N A r) :
    (alg.queriedCoords y).card ≤ r :=
  (alg.card_queriedCoords_le_queriesMade y).trans (alg.queriesMade_le y)

/-- If two oracles `y₁` and `y₂` agree on all coordinates queried by `alg` on `y₁`, then `alg`
produces the same output on `y₁` and `y₂`. -/
theorem run_eq_of_eqOn_queriedCoords {N r : ℕ} {A : Type u} {y₁ y₂ : Fin N → A}
    (alg : OracleQueryAlg N A r) (h : ∀ j ∈ alg.queriedCoords y₁, y₁ j = y₂ j) :
    alg.run y₁ = alg.run y₂ := by
  induction alg with
  | output a => simp
  | query idx next ih =>
    have hidx : y₁ idx = y₂ idx := h idx (by simp)
    rw [run_query, run_query, ← hidx]
    apply ih (y₁ idx)
    intro j hj
    exact h j (by simp [hj])

/-- Construct a non-adaptive `1`-query oracle algorithm querying `q` and applying
`reconstruct`. -/
def ofOneQuery {N : ℕ} {A : Type u} (q : Fin N) (reconstruct : A → A) :
    OracleQueryAlg N A 1 :=
  .query q fun a ↦ .output (reconstruct a)

/-- Running `ofOneQuery q reconstruct` on `y` evaluates `reconstruct (y q)`. -/
@[simp]
theorem run_ofOneQuery {N : ℕ} {A : Type u} (q : Fin N) (reconstruct : A → A)
    (y : Fin N → A) :
    (ofOneQuery q reconstruct).run y = reconstruct (y q) := by
  rfl

/-- Construct a non-adaptive `3`-query oracle algorithm querying `q₀, q₁, q₂` and combining the
three answers with `reconstruct`. -/
def ofThreeQueries {N : ℕ} {A : Type u} (q₀ q₁ q₂ : Fin N) (reconstruct : A → A → A → A) :
    OracleQueryAlg N A 3 :=
  .query q₀ fun a₀ ↦ .query q₁ fun a₁ ↦ .query q₂ fun a₂ ↦ .output (reconstruct a₀ a₁ a₂)

/-- Running `ofThreeQueries q₀ q₁ q₂ reconstruct` on `y` evaluates
`reconstruct (y q₀) (y q₁) (y q₂)`. -/
@[simp]
theorem run_ofThreeQueries {N : ℕ} {A : Type u} (q₀ q₁ q₂ : Fin N)
    (reconstruct : A → A → A → A) (y : Fin N → A) :
    (ofThreeQueries q₀ q₁ q₂ reconstruct).run y = reconstruct (y q₀) (y q₁) (y q₂) := by
  rfl

end OracleQueryAlg

end OracleQueryAlg

/-! ### Locally decodable decoders, code predicate, and monotonicity -/

section LocallyDecodable

/-- An `(r, δ, ε)`-locally decodable decoder for a code `C : (Fin K → A) → (Fin N → A)` over
alphabet `A`, consisting of a finite nonempty coin space `Coin : Type v` and a randomized adaptive
`r`-query oracle algorithm `alg` that recovers each message symbol `x i` with probability at least
`1 - ε` from any received word `y` within Hamming distance `δ * N` of `C x`. -/
structure LocallyDecodableDecoder.{v, u} (r : ℕ) (δ ε : ℝ) {K N : ℕ} {A : Type u}
    [DecidableEq A] (C : (Fin K → A) → (Fin N → A)) : Type (max (v + 1) u) where
  /-- Finite sample space of random coins used by the decoder. -/
  Coin : Type v
  /-- Finiteness of the coin sample space. -/
  fintypeCoin : Fintype Coin
  /-- Nonemptiness of the coin sample space (ensuring positive total weight). -/
  nonemptyCoin : Nonempty Coin
  /-- Adaptive `r`-query decoding algorithm indexed by message coordinate and coin outcome. -/
  alg : Fin K → Coin → OracleQueryAlg N A r
  /-- Success probability lower bound `1 - ε` on every word within distance `δ * N` of `C x`. -/
  prob_correct_ge :
    ∀ (x : Fin K → A) (y : Fin N → A) (i : Fin K),
      (hammingDist y (C x) : ℝ) ≤ δ * (N : ℝ) →
      1 - ε ≤
        (((@Finset.univ Coin fintypeCoin).filter fun c : Coin ↦
            (alg i c).run y = x i).card : ℝ) /
          (@Fintype.card Coin fintypeCoin : ℝ)

attribute [instance] LocallyDecodableDecoder.fintypeCoin LocallyDecodableDecoder.nonemptyCoin

namespace LocallyDecodableDecoder

/-- The coin space of a locally decodable decoder has strictly positive cardinality. -/
theorem card_coin_pos.{v, u} {r K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ ε C) :
    0 < Fintype.card D.Coin :=
  Fintype.card_pos

/-- Cleared-denominator form of `prob_correct_ge`: the number of successful coin outcomes is at
least `(1 - ε) * Fintype.card D.Coin`. -/
theorem one_sub_mul_card_le.{v, u} {r K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ ε C)
    {x : Fin K → A} {y : Fin N → A} (i : Fin K)
    (hdist : (hammingDist y (C x) : ℝ) ≤ δ * (N : ℝ)) :
    (1 - ε) * (Fintype.card D.Coin : ℝ) ≤
      ((Finset.univ.filter fun c : D.Coin ↦ (D.alg i c).run y = x i).card : ℝ) := by
  have hpos : (0 : ℝ) < (Fintype.card D.Coin : ℝ) := by
    exact_mod_cast D.card_coin_pos
  exact (le_div_iff₀ hpos).mp (D.prob_correct_ge x y i hdist)

/-- Monotonicity of `LocallyDecodableDecoder` in the query budget `r`. -/
def monoQuery.{v, u} {r₁ r₂ K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r₁ δ ε C)
    (hr : r₁ ≤ r₂) : LocallyDecodableDecoder.{v, u} r₂ δ ε C where
  Coin := D.Coin
  fintypeCoin := D.fintypeCoin
  nonemptyCoin := D.nonemptyCoin
  alg i c := (D.alg i c).castLE hr
  prob_correct_ge x y i hdist := by
    simpa [OracleQueryAlg.run_castLE] using D.prob_correct_ge x y i hdist

/-- Monotonicity of `LocallyDecodableDecoder` in the error tolerance `ε`. -/
def monoError.{v, u} {r K N : ℕ} {δ ε₁ ε₂ : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ ε₁ C)
    (hε : ε₁ ≤ ε₂) : LocallyDecodableDecoder.{v, u} r δ ε₂ C where
  Coin := D.Coin
  fintypeCoin := D.fintypeCoin
  nonemptyCoin := D.nonemptyCoin
  alg := D.alg
  prob_correct_ge x y i hdist := by
    have hprob := D.prob_correct_ge x y i hdist
    linarith

/-- Antitonicity of `LocallyDecodableDecoder` in the corruption radius `δ`. -/
def monoDist.{v, u} {r K N : ℕ} {δ₁ δ₂ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r δ₂ ε C)
    (hδ : δ₁ ≤ δ₂) : LocallyDecodableDecoder.{v, u} r δ₁ ε C where
  Coin := D.Coin
  fintypeCoin := D.fintypeCoin
  nonemptyCoin := D.nonemptyCoin
  alg := D.alg
  prob_correct_ge x y i hdist := by
    have hmul : δ₁ * (N : ℝ) ≤ δ₂ * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg N)
    exact D.prob_correct_ge x y i (hdist.trans hmul)

/-- Combined monotonicity of `LocallyDecodableDecoder` in `(r, δ, ε)`. -/
def mono.{v, u} {r₁ r₂ K N : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (D : LocallyDecodableDecoder.{v, u} r₁ δ₂ ε₁ C)
    (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    LocallyDecodableDecoder.{v, u} r₂ δ₁ ε₂ C :=
  ((D.monoQuery hr).monoDist hδ).monoError hε

end LocallyDecodableDecoder

/-- A code `C : (Fin K → A) → (Fin N → A)` is **`(r, δ, ε)`-locally decodable** (with coin
universe `v`) if there exists a `LocallyDecodableDecoder.{v, u} r δ ε C`. -/
def IsLocallyDecodableCode.{v, u} (r : ℕ) (δ ε : ℝ) {K N : ℕ} {A : Type u} [DecidableEq A]
    (C : (Fin K → A) → (Fin N → A)) : Prop :=
  Nonempty (LocallyDecodableDecoder.{v, u} r δ ε C)

/-- Definitional equality characterizing `IsLocallyDecodableCode`. -/
theorem isLocallyDecodableCode_def.{v, u} (r : ℕ) (δ ε : ℝ) {K N : ℕ} {A : Type u}
    [DecidableEq A] (C : (Fin K → A) → (Fin N → A)) :
    IsLocallyDecodableCode.{v, u} r δ ε C =
      Nonempty (LocallyDecodableDecoder.{v, u} r δ ε C) := by
  rfl

/-- Unfolding equivalence characterizing `IsLocallyDecodableCode`. -/
@[simp, grind =]
theorem isLocallyDecodableCode_iff.{v, u} {r K N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} :
    IsLocallyDecodableCode.{v, u} r δ ε C ↔
      Nonempty (LocallyDecodableDecoder.{v, u} r δ ε C) := by
  rfl

/-- Enlarging the query budget `r₁ ≤ r₂` preserves `(r, δ, ε)`-local decodability. -/
theorem IsLocallyDecodableCode.mono_query.{v, u} {r₁ r₂ K N : ℕ} {δ ε : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r₁ δ ε C) (hr : r₁ ≤ r₂) :
    IsLocallyDecodableCode.{v, u} r₂ δ ε C :=
  let ⟨D⟩ := h
  ⟨D.monoQuery hr⟩

/-- Enlarging the error tolerance `ε₁ ≤ ε₂` preserves `(r, δ, ε)`-local decodability. -/
theorem IsLocallyDecodableCode.mono_error.{v, u} {r K N : ℕ} {δ ε₁ ε₂ : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r δ ε₁ C) (hε : ε₁ ≤ ε₂) :
    IsLocallyDecodableCode.{v, u} r δ ε₂ C :=
  let ⟨D⟩ := h
  ⟨D.monoError hε⟩

/-- Shrinking the corruption radius `δ₁ ≤ δ₂` preserves `(r, δ, ε)`-local decodability. -/
theorem IsLocallyDecodableCode.mono_dist.{v, u} {r K N : ℕ} {δ₁ δ₂ ε : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r δ₂ ε C) (hδ : δ₁ ≤ δ₂) :
    IsLocallyDecodableCode.{v, u} r δ₁ ε C :=
  let ⟨D⟩ := h
  ⟨D.monoDist hδ⟩

/-- Combined monotonicity of `IsLocallyDecodableCode` in `(r, δ, ε)`. -/
theorem IsLocallyDecodableCode.mono.{v, u} {r₁ r₂ K N : ℕ} {δ₁ δ₂ ε₁ ε₂ : ℝ} {A : Type u}
    [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r₁ δ₂ ε₁ C)
    (hr : r₁ ≤ r₂) (hδ : δ₁ ≤ δ₂) (hε : ε₁ ≤ ε₂) :
    IsLocallyDecodableCode.{v, u} r₂ δ₁ ε₂ C :=
  ((h.mono_query hr).mono_dist hδ).mono_error hε

end LocallyDecodable

/-! ### Positive witnesses: trivial, systematic, and repetition codes -/

section PositiveWitnesses

/-- Any code on an empty message (`K = 0`) is vacuously `(0, δ, ε)`-locally decodable for all
`δ, ε : ℝ`, since there are no message coordinates to recover. -/
theorem isLocallyDecodableCode_of_zero_msg.{v, u} {N : ℕ} {δ ε : ℝ} {A : Type u} [DecidableEq A]
    (C : (Fin 0 → A) → (Fin N → A)) :
    IsLocallyDecodableCode.{v, u} 0 δ ε C := by
  refine ⟨⟨PUnit.{v + 1}, inferInstance, ⟨PUnit.unit⟩, fun i _ ↦ i.elim0, ?_⟩⟩
  intro x y i _
  exact i.elim0

/-- Any systematic code `C : (Fin K → A) → (Fin N → A)` admitting a coordinate map
`idx : Fin K → Fin N` with `∀ x i, C x (idx i) = x i` is `(1, 0, 0)`-locally decodable. -/
theorem isLocallyDecodableCode_of_systematic.{v, u} {K N : ℕ} {A : Type u} [DecidableEq A]
    {C : (Fin K → A) → (Fin N → A)} (idx : Fin K → Fin N)
    (hsys : ∀ (x : Fin K → A) (i : Fin K), C x (idx i) = x i) :
    IsLocallyDecodableCode.{v, u} 1 0 0 C := by
  refine ⟨⟨PUnit.{v + 1}, inferInstance, ⟨PUnit.unit⟩,
    fun i _ ↦ OracleQueryAlg.ofOneQuery (idx i) id, ?_⟩⟩
  intro x y i hdist
  have hzero : hammingDist y (C x) = 0 := by
    have hle : (hammingDist y (C x) : ℝ) ≤ 0 := by simpa using hdist
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
  have hy : y = C x := eq_of_hammingDist_eq_zero hzero
  have hrun : (OracleQueryAlg.ofOneQuery (idx i) id).run y = x i := by
    rw [OracleQueryAlg.run_ofOneQuery, id_eq, hy, hsys]
  simp [hrun]

/-- The identity code `id : (Fin N → A) → (Fin N → A)` is `(1, 0, 0)`-locally decodable. -/
theorem isLocallyDecodableCode_zero_error_of_trivial.{v, u} (N : ℕ) {A : Type u} [DecidableEq A] :
    IsLocallyDecodableCode.{v, u} 1 0 0 (id : (Fin N → A) → (Fin N → A)) :=
  isLocallyDecodableCode_of_systematic.{v, u} id fun _ _ ↦ rfl

private lemma card_filter_eq_add_hammingDist.{u} {N : ℕ} {A : Type u} [DecidableEq A]
    (y : Fin N → A) (a : A) :
    (Finset.univ.filter fun j : Fin N ↦ y j = a).card +
      hammingDist y (fun _ : Fin N ↦ a) = N := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (fun j ↦ y j = a)
  simpa [hammingDist, Finset.card_univ, Fintype.card_fin] using hpart

/-- The `N`-fold repetition code `fun (x : Fin 1 → A) (_ : Fin N) ↦ x 0` (`0 < N`) is
`(1, δ, δ)`-locally decodable for any `δ : ℝ` via a single uniformly random coordinate query. -/
theorem isLocallyDecodableCode_repetition.{v, u} {N : ℕ} (hN : 0 < N) {A : Type u}
    [DecidableEq A] (δ : ℝ) :
    IsLocallyDecodableCode.{v, u} 1 δ δ (fun (x : Fin 1 → A) (_ : Fin N) ↦ x 0) := by
  let e : ULift.{v} (Fin N) ≃ Fin N := Equiv.ulift
  refine ⟨⟨ULift.{v} (Fin N), Fintype.ofEquiv (Fin N) e.symm, ⟨⟨⟨0, hN⟩⟩⟩,
    fun _ c ↦ OracleQueryAlg.ofOneQuery c.down id, ?_⟩⟩
  intro x y i hdist
  have hcard_coin : Fintype.card (ULift.{v} (Fin N)) = N := by
    rw [Fintype.card_ulift, Fintype.card_fin]
  have hfilter :
      (Finset.univ.filter fun c : ULift.{v} (Fin N) ↦
          (OracleQueryAlg.ofOneQuery c.down id).run y = x i).card =
        (Finset.univ.filter fun j : Fin N ↦ y j = x 0).card := by
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    refine Finset.card_bij (fun c _ ↦ c.down) ?_ ?_ ?_
    · intro c hc
      simpa using hc
    · intro c₁ _ c₂ _ h
      exact ULift.down_injective h
    · intro j hj
      exact ⟨⟨j⟩, by simpa using hj, rfl⟩
  have hsum :
      (Finset.univ.filter fun j : Fin N ↦ y j = x 0).card +
        hammingDist y (fun _ : Fin N ↦ x 0) = N :=
    card_filter_eq_add_hammingDist y (x 0)
  have hsumR :
      ((Finset.univ.filter fun j : Fin N ↦ y j = x 0).card : ℝ) +
        (hammingDist y (fun _ : Fin N ↦ x 0) : ℝ) = (N : ℝ) := by
    exact_mod_cast hsum
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnum : (1 - δ) * (N : ℝ) ≤
      ((Finset.univ.filter fun j : Fin N ↦ y j = x 0).card : ℝ) := by
    linarith
  rw [hfilter, hcard_coin]
  exact (le_div_iff₀ hNpos).mpr hnum

/-- The `3`-fold repetition code `fun (x : Fin 1 → A) (_ : Fin 3) ↦ x 0` is deterministically
`(3, 1 / 3, 0)`-locally decodable via three-query majority vote. -/
theorem isLocallyDecodableCode_repetition_three.{v, u} {A : Type u} [DecidableEq A] :
    IsLocallyDecodableCode.{v, u} 3 (1 / 3) 0 (fun (x : Fin 1 → A) (_ : Fin 3) ↦ x 0) := by
  let maj : A → A → A → A := fun a b c ↦ if a = b then a else c
  refine ⟨⟨PUnit.{v + 1}, inferInstance, ⟨PUnit.unit⟩,
    fun _ _ ↦ OracleQueryAlg.ofThreeQueries 0 1 2 maj, ?_⟩⟩
  intro x y i hdist
  have hi : i = 0 := Fin.eq_zero i
  subst hi
  have hdist_nat : hammingDist y (fun _ : Fin 3 ↦ x 0) ≤ 1 := by
    have hle : (hammingDist y (fun _ : Fin 3 ↦ x 0) : ℝ) ≤ 1 := by
      have h3 : (1 / 3 : ℝ) * ((3 : ℕ) : ℝ) = 1 := by norm_num
      exact hdist.trans_eq h3
    exact_mod_cast hle
  have hmaj : maj (y 0) (y 1) (y 2) = x 0 := by
    dsimp [maj]
    split_ifs with h01
    · by_contra hne0
      have hne1 : y 1 ≠ x 0 := h01 ▸ hne0
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0 := by
        intro j hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> simp [hne0, hne1]
      have hcard : 2 ≤ hammingDist y (fun _ : Fin 3 ↦ x 0) := by
        calc
          2 = ({0, 1} : Finset (Fin 3)).card := by decide
          _ ≤ (Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0).card :=
            Finset.card_le_card hsub
          _ = hammingDist y (fun _ : Fin 3 ↦ x 0) := rfl
      omega
    · by_contra hne2
      by_cases h0 : y 0 = x 0
      · have h1 : y 1 ≠ x 0 := fun h1 ↦ h01 (h0.trans h1.symm)
        have hsub : ({1, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [h1, hne2]
        have hcard : 2 ≤ hammingDist y (fun _ : Fin 3 ↦ x 0) := by
          calc
            2 = ({1, 2} : Finset (Fin 3)).card := by decide
            _ ≤ (Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0).card :=
              Finset.card_le_card hsub
            _ = hammingDist y (fun _ : Fin 3 ↦ x 0) := rfl
        omega
      · have hsub : ({0, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0 := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl <;> simp [h0, hne2]
        have hcard : 2 ≤ hammingDist y (fun _ : Fin 3 ↦ x 0) := by
          calc
            2 = ({0, 2} : Finset (Fin 3)).card := by decide
            _ ≤ (Finset.univ.filter fun j : Fin 3 ↦ y j ≠ x 0).card :=
              Finset.card_le_card hsub
            _ = hammingDist y (fun _ : Fin 3 ↦ x 0) := rfl
        omega
  have hrun : (OracleQueryAlg.ofThreeQueries 0 1 2 maj).run y = x 0 := by
    rw [OracleQueryAlg.run_ofThreeQueries]
    exact hmaj
  simp [hrun]

end PositiveWitnesses

/-! ### Structural obstructions and negative witnesses -/

section Obstructions

private lemma not_prob_ge_two_distinct.{v, u} {Coin : Type v} [Fintype Coin] [Nonempty Coin]
    {A : Type u} [DecidableEq A] (f : Coin → A) {a₀ a₁ : A} (hne : a₀ ≠ a₁) {ε : ℝ}
    (hε : ε < 1 / 2)
    (h0 : (1 - ε) * (Fintype.card Coin : ℝ) ≤
      ((Finset.univ.filter fun c : Coin ↦ f c = a₀).card : ℝ))
    (h1 : (1 - ε) * (Fintype.card Coin : ℝ) ≤
      ((Finset.univ.filter fun c : Coin ↦ f c = a₁).card : ℝ)) : False := by
  classical
  let S₀ : Finset Coin := Finset.univ.filter fun c : Coin ↦ f c = a₀
  let S₁ : Finset Coin := Finset.univ.filter fun c : Coin ↦ f c = a₁
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro c hc₀ hc₁
    simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hc₀ hc₁
    exact hne (hc₀.symm.trans hc₁)
  have hcard_le : S₀.card + S₁.card ≤ Fintype.card Coin := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  have hcardR : (S₀.card : ℝ) + (S₁.card : ℝ) ≤ (Fintype.card Coin : ℝ) := by
    exact_mod_cast hcard_le
  have hpos : (0 : ℝ) < (Fintype.card Coin : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmul : 2 * (1 - ε) * (Fintype.card Coin : ℝ) ≤ 1 * (Fintype.card Coin : ℝ) := by
    linarith
  have h2 : 2 * (1 - ε) ≤ 1 := le_of_mul_le_mul_right hmul hpos
  linarith

/-- No code mapping two distinct messages `x₀, x₁` with `x₀ i ≠ x₁ i` to the same codeword
`C x₀ = C x₁` can be `(r, δ, ε)`-locally decodable when `0 ≤ δ` and `ε < 1 / 2`. -/
theorem not_isLocallyDecodableCode_of_exists_eq_ne.{v, u} {r K N : ℕ} {δ ε : ℝ}
    {A : Type u} [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (hδ : 0 ≤ δ) (hε : ε < 1 / 2)
    (hcoll : ∃ (x₀ x₁ : Fin K → A) (i : Fin K), C x₀ = C x₁ ∧ x₀ i ≠ x₁ i) :
    ¬ IsLocallyDecodableCode.{v, u} r δ ε C := by
  rintro ⟨D⟩
  rcases hcoll with ⟨x₀, x₁, i, hCeq, hne⟩
  have hdist0 : (hammingDist (C x₀) (C x₀) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have hdist1 : (hammingDist (C x₀) (C x₁) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hCeq, hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have h0 := D.one_sub_mul_card_le i hdist0
  have h1 := D.one_sub_mul_card_le i hdist1
  exact not_prob_ge_two_distinct (fun c ↦ (D.alg i c).run (C x₀)) hne hε h0 h1

/-- Any `(r, δ, ε)`-locally decodable code with `0 ≤ δ` and `ε < 1 / 2` is injective. -/
theorem IsLocallyDecodableCode.injective.{v, u} {r K N : ℕ} {δ ε : ℝ}
    {A : Type u} [DecidableEq A] {C : (Fin K → A) → (Fin N → A)}
    (h : IsLocallyDecodableCode.{v, u} r δ ε C) (hδ : 0 ≤ δ) (hε : ε < 1 / 2) :
    Function.Injective C := by
  by_contra hinj
  rw [Function.Injective] at hinj
  push Not at hinj
  rcases hinj with ⟨x₀, x₁, hCeq, hne⟩
  have hex : ∃ i : Fin K, x₀ i ≠ x₁ i := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨i, hi⟩
  exact not_isLocallyDecodableCode_of_exists_eq_ne hδ hε ⟨x₀, x₁, i, hCeq, hi⟩ h

/-- Over any nontrivial alphabet `A`, no code with `1 ≤ K` message coordinates can be
`(0, δ, ε)`-locally decodable when `0 ≤ δ` and `ε < 1 / 2`. -/
theorem not_isLocallyDecodableCode_zero_query.{v, u} {K N : ℕ} (hK : 0 < K) {δ ε : ℝ}
    {A : Type u} [DecidableEq A] [Nontrivial A] (C : (Fin K → A) → (Fin N → A))
    (hδ : 0 ≤ δ) (hε : ε < 1 / 2) :
    ¬ IsLocallyDecodableCode.{v, u} 0 δ ε C := by
  rintro ⟨D⟩
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  let x₀ : Fin K → A := fun _ ↦ a₀
  let x₁ : Fin K → A := fun _ ↦ a₁
  let i₀ : Fin K := ⟨0, hK⟩
  have hdist0 : (hammingDist (C x₀) (C x₀) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have hdist1 : (hammingDist (C x₁) (C x₁) : ℝ) ≤ δ * (N : ℝ) := by
    simp only [hammingDist_self, Nat.cast_zero]
    exact mul_nonneg hδ (Nat.cast_nonneg N)
  have hout : ∀ c : D.Coin, (D.alg i₀ c).run (C x₁) = (D.alg i₀ c).run (C x₀) := by
    intro c
    cases h : D.alg i₀ c with
    | output a => simp [OracleQueryAlg.run_output]
  have h0 := D.one_sub_mul_card_le i₀ hdist0
  have h1 := D.one_sub_mul_card_le i₀ hdist1
  have h1' : (1 - ε) * (Fintype.card D.Coin : ℝ) ≤
      ((Finset.univ.filter fun c : D.Coin ↦ (D.alg i₀ c).run (C x₀) = x₁ i₀).card : ℝ) := by
    simpa [hout] using h1
  exact not_prob_ge_two_distinct (fun c ↦ (D.alg i₀ c).run (C x₀)) hne hε h0 h1'

/-- Over any nontrivial alphabet `A`, the coordinate-dropping projection
`fun (x : Fin 2 → A) (_ : Fin 1) ↦ x 0` is not `(r, δ, ε)`-locally decodable whenever `0 ≤ δ`
and `ε < 1 / 2`. -/
theorem not_isLocallyDecodableCode_proj.{v, u} {r : ℕ} {δ ε : ℝ} {A : Type u}
    [DecidableEq A] [Nontrivial A] (hδ : 0 ≤ δ) (hε : ε < 1 / 2) :
    ¬ IsLocallyDecodableCode.{v, u} r δ ε (fun (x : Fin 2 → A) (_ : Fin 1) ↦ x 0) := by
  obtain ⟨a₀, a₁, hne⟩ := exists_pair_ne A
  let x₀ : Fin 2 → A := fun _ ↦ a₀
  let x₁ : Fin 2 → A := fun j ↦ if j = 0 then a₀ else a₁
  have hC : (fun _ : Fin 1 ↦ x₀ 0) = (fun _ : Fin 1 ↦ x₁ 0) := by
    ext j
    simp [x₀, x₁]
  exact not_isLocallyDecodableCode_of_exists_eq_ne hδ hε ⟨x₀, x₁, 1, hC, by simp [x₀, x₁, hne]⟩

/-- Concrete binary negative witness: `fun (x : Fin 2 → ZMod 2) (_ : Fin 1) ↦ x 0` is not
`(3, 0, 1 / 4)`-locally decodable. -/
theorem not_isLocallyDecodableCode_proj_zmod_two.{v} :
    ¬ IsLocallyDecodableCode.{v} 3 0 (1 / 4)
        (fun (x : Fin 2 → ZMod 2) (_ : Fin 1) ↦ x 0) := by
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  let x₀ : Fin 2 → ZMod 2 := fun _ ↦ 0
  let x₁ : Fin 2 → ZMod 2 := fun j ↦ if j = 0 then 0 else 1
  have hC : (fun _ : Fin 1 ↦ x₀ 0) = (fun _ : Fin 1 ↦ x₁ 0) := by
    ext j
    simp [x₀, x₁]
  exact not_isLocallyDecodableCode_of_exists_eq_ne (le_refl 0) (by norm_num)
    ⟨x₀, x₁, 1, hC, by simp [x₀, x₁, h01]⟩

/-- Existence of a binary `(Fin 2 → ZMod 2) → (Fin 1 → ZMod 2)` encoding that is not
`(3, 0, 1 / 4)`-locally decodable. -/
theorem exists_not_isLocallyDecodableCode.{v} :
    ∃ (C : (Fin 2 → ZMod 2) → (Fin 1 → ZMod 2)),
      ¬ IsLocallyDecodableCode.{v} 3 0 (1 / 4) C :=
  ⟨fun x _ ↦ x 0, not_isLocallyDecodableCode_proj_zmod_two.{v}⟩

end Obstructions

end InformationTheory

/- ===== inlined: PaperLib/InformationTheory/Coding/MatchingVectorCode.lean ===== -/



/-!
# Matching Vector Families and 3-Query Matching Vector Codes

This module formalizes `S`-matching vector families, unrestricted and `r`-restricted matching
vector families over `ZMod m`, extremal family sizes `MV(m, n)` (`maxMVFSize`) and
`MV(m, n, r)` (`maxRestrictedMVFSize`), the divisor-minimality prime-factor bound modulo `m`,
Yekhanin's `3`-query matching vector codes with their `(3, δ, 3 * δ)`- and `(3, 1 / 12, 1 / 4)`-
local decoding guarantees, Dirichlet's finite-field instantiation of `3`-restricted matching
vector families, and concrete positive and negative witnesses in `(ZMod 6)^4`.

## Main declarations

* `InformationTheory.IsSMatchingVectorFamily`, `InformationTheory.isSMatchingVectorFamily_def`,
  `InformationTheory.isSMatchingVectorFamily_iff`: `S`-matching vector families modulo `m`,
  together with basic dot-product, monotonicity, injectivity, cardinality, and modulus bounds.
* `InformationTheory.IsMatchingVectorFamily`, `InformationTheory.isMatchingVectorFamily_def`,
  `InformationTheory.isMatchingVectorFamily_iff`: unrestricted matching vector families modulo `m`
  and equivalence with `S = Finset.univ.erase 0`.
* `InformationTheory.IsRestrictedMVF`, `InformationTheory.isRestrictedMVF_def`,
  `InformationTheory.isRestrictedMVF_iff`: `r`-restricted matching vector families
  (`|S| + 1 ≤ r`).
* `InformationTheory.maxMVFSize`, `InformationTheory.maxMVFSize_def`,
  `InformationTheory.maxRestrictedMVFSize`, `InformationTheory.maxRestrictedMVFSize_def`:
  extremal matching vector family sizes, upper bounds `≤ m ^ n`, and lower bounds `1 ≤`.
* `InformationTheory.reduceFamilyMod`, `InformationTheory.reduceFamilyMod_def`,
  `InformationTheory.reduceFamilyMod_apply`, `InformationTheory.reduceFamilyMod_dotProduct`,
  `InformationTheory.primeFactors_card_le_of_minimal_sMVF`: modular reduction of vector families
  and the prime-factor bound `m.primeFactors.card ≤ S.card` for divisor-minimal families.
* `InformationTheory.mvCodeEncode`, `InformationTheory.mvCodeEncode_def`,
  `InformationTheory.mvCodeEncode_apply`, `InformationTheory.ThreeQueryMVCode`,
  `InformationTheory.ThreeQueryMVCode.encode`, `InformationTheory.ThreeQueryMVCode.encode_def`,
  `InformationTheory.ThreeQueryMVCode.encode_apply`: Yekhanin's matching vector code encoding and
  `3`-query matching vector code structure.
* `InformationTheory.ThreeQueryMVCode.isLocallyDecodableCode`,
  `InformationTheory.ThreeQueryMVCode.isLocallyDecodableCode_quarter`: `(3, δ, 3 * δ)`- and
  `(3, 1 / 12, 1 / 4)`-local decodability of `ThreeQueryMVCode` using `ULift` coin spaces.
* `InformationTheory.exists_threeQueryMVCode_of_isRestrictedMVF`: Dirichlet prime-field existence
  of a `ThreeQueryMVCode` realizing any `3`-restricted matching vector family modulo `m ≥ 1`.
* `InformationTheory.exists_minimal_threeRestrictedMVF_mod_six`,
  `InformationTheory.exists_threeQueryMVCode_mod_six_zmod_seven`,
  `InformationTheory.exists_not_isMatchingVectorFamily_mod_six`,
  `InformationTheory.exists_isMatchingVectorFamily_not_isRestrictedMVF_mod_six`: concrete
  divisor-minimal positive witness, finite-field code witness, and negative witnesses for
  `m = 6`, `n = 4`, `K = 3`.
-/


namespace InformationTheory

open scoped BigOperators

/-! ### Matching vector families and extremal bounds -/

section MatchingVectorFamilies

/-- An `S`-matching vector family in `(ZMod m)^n` of size `K`: a pair of vector families
`u, v : Fin K → Fin n → ZMod m` with `0 ∉ S`, `u i ⬝ᵥ v i = 0` for all `i`, and
`u i ⬝ᵥ v j ∈ S` for all `i ≠ j`. -/
def IsSMatchingVectorFamily {m n K : ℕ} (S : Finset (ZMod m))
    (u v : Fin K → Fin n → ZMod m) : Prop :=
  (0 : ZMod m) ∉ S ∧
  (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
  (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ∈ S)

/-- Definitional equality characterizing `IsSMatchingVectorFamily`. -/
theorem isSMatchingVectorFamily_def {m n K : ℕ} (S : Finset (ZMod m))
    (u v : Fin K → Fin n → ZMod m) :
    IsSMatchingVectorFamily S u v =
      ((0 : ZMod m) ∉ S ∧
      (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ∈ S)) := by
  rfl

/-- Unfolding equivalence characterizing `IsSMatchingVectorFamily`. -/
theorem isSMatchingVectorFamily_iff {m n K : ℕ} (S : Finset (ZMod m))
    (u v : Fin K → Fin n → ZMod m) :
    IsSMatchingVectorFamily S u v ↔
      (0 : ZMod m) ∉ S ∧
      (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ∈ S) := by
  rfl

/-- In an `S`-matching vector family, zero cannot belong to `S`. -/
theorem IsSMatchingVectorFamily.zero_notMem {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    (0 : ZMod m) ∉ S :=
  h.1

/-- Every diagonal inner product `u i ⬝ᵥ v i` in an `S`-matching vector family is `0`. -/
theorem IsSMatchingVectorFamily.dotProduct_self {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) (i : Fin K) :
    u i ⬝ᵥ v i = 0 :=
  h.2.1 i

/-- Every off-diagonal inner product `u i ⬝ᵥ v j` (`i ≠ j`) in an `S`-matching vector family
belongs to `S`. -/
theorem IsSMatchingVectorFamily.dotProduct_mem_of_ne {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v)
    {i j : Fin K} (hij : i ≠ j) :
    u i ⬝ᵥ v j ∈ S :=
  h.2.2 i j hij

/-- Every off-diagonal inner product `u i ⬝ᵥ v j` (`i ≠ j`) in an `S`-matching vector family
is nonzero. -/
theorem IsSMatchingVectorFamily.dotProduct_ne_zero_of_ne {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v)
    {i j : Fin K} (hij : i ≠ j) :
    u i ⬝ᵥ v j ≠ 0 := by
  intro h0
  exact h.zero_notMem (h0 ▸ h.dotProduct_mem_of_ne hij)

/-- Enlarging the residue set `S ⊆ S'` while avoiding `0` preserves `IsSMatchingVectorFamily`. -/
theorem IsSMatchingVectorFamily.mono {m n K : ℕ} {S S' : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v)
    (hSS' : S ⊆ S') (h0 : (0 : ZMod m) ∉ S') :
    IsSMatchingVectorFamily S' u v :=
  ⟨h0, h.2.1, fun i j hij ↦ hSS' (h.2.2 i j hij)⟩

/-- The left family `u` of any `S`-matching vector family is injective. -/
theorem IsSMatchingVectorFamily.injective_left {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    Function.Injective u := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.dotProduct_ne_zero_of_ne hne
  rw [hij, h.dotProduct_self j] at h1
  exact h1 rfl

/-- The right family `v` of any `S`-matching vector family is injective. -/
theorem IsSMatchingVectorFamily.injective_right {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.dotProduct_ne_zero_of_ne hne
  rw [← hij, h.dotProduct_self i] at h1
  exact h1 rfl

/-- Any `S`-matching vector family in `(ZMod m)^n` (`m ≥ 1`) has size `K ≤ m ^ n`. -/
theorem IsSMatchingVectorFamily.card_le_pow {m n K : ℕ} [NeZero m] {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    K ≤ m ^ n := by
  simpa [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective u h.injective_left

/-- Any `S`-matching vector family of size `K ≥ 2` forces `m ≠ 1`. -/
theorem IsSMatchingVectorFamily.modulus_ne_one {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) (hK : 2 ≤ K) :
    m ≠ 1 := by
  rintro rfl
  let i0 : Fin K := ⟨0, by omega⟩
  let i1 : Fin K := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by
    intro heq
    have : (0 : ℕ) = 1 := congrArg Fin.val heq
    omega
  exact h.dotProduct_ne_zero_of_ne hne (Subsingleton.elim _ _)

/-- An unrestricted matching vector family in `(ZMod m)^n`: `u i ⬝ᵥ v i = 0` for all `i` and
`u i ⬝ᵥ v j ≠ 0` for all `i ≠ j`. -/
def IsMatchingVectorFamily {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) : Prop :=
  (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
  (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ≠ 0)

/-- Definitional equality characterizing `IsMatchingVectorFamily`. -/
theorem isMatchingVectorFamily_def {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsMatchingVectorFamily u v =
      ((∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ≠ 0)) := by
  rfl

/-- Unfolding equivalence characterizing `IsMatchingVectorFamily`. -/
theorem isMatchingVectorFamily_iff {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsMatchingVectorFamily u v ↔
      (∀ i : Fin K, u i ⬝ᵥ v i = 0) ∧
      (∀ i j : Fin K, i ≠ j → u i ⬝ᵥ v j ≠ 0) := by
  rfl

/-- Every `S`-matching vector family is an unrestricted matching vector family. -/
theorem IsSMatchingVectorFamily.isMatchingVectorFamily {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (h : IsSMatchingVectorFamily S u v) :
    IsMatchingVectorFamily u v :=
  ⟨h.dotProduct_self, fun _ _ hij ↦ h.dotProduct_ne_zero_of_ne hij⟩

/-- For `m ≥ 1`, unrestricted matching vector families coincide with `(ZMod m \ {0})`-matching
vector families. -/
theorem isMatchingVectorFamily_iff_isSMatchingVectorFamily {m n K : ℕ} [NeZero m]
    (u v : Fin K → Fin n → ZMod m) :
    IsMatchingVectorFamily u v ↔
      IsSMatchingVectorFamily (Finset.univ.erase 0) u v := by
  constructor
  · rintro ⟨hdiag, hoff⟩
    refine ⟨Finset.notMem_erase 0 Finset.univ, hdiag, fun i j hij ↦ ?_⟩
    exact Finset.mem_erase.mpr ⟨hoff i j hij, Finset.mem_univ _⟩
  · exact IsSMatchingVectorFamily.isMatchingVectorFamily

/-- The left family `u` of any matching vector family is injective. -/
theorem IsMatchingVectorFamily.injective_left {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsMatchingVectorFamily u v) :
    Function.Injective u := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.2 i j hne
  rw [hij, h.1 j] at h1
  exact h1 rfl

/-- The right family `v` of any matching vector family is injective. -/
theorem IsMatchingVectorFamily.injective_right {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsMatchingVectorFamily u v) :
    Function.Injective v := by
  intro i j hij
  by_contra hne
  have h1 : u i ⬝ᵥ v j ≠ 0 := h.2 i j hne
  rw [← hij, h.1 i] at h1
  exact h1 rfl

/-- Any matching vector family in `(ZMod m)^n` (`m ≥ 1`) has size `K ≤ m ^ n`. -/
theorem IsMatchingVectorFamily.card_le_pow {m n K : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} (h : IsMatchingVectorFamily u v) :
    K ≤ m ^ n := by
  simpa [Fintype.card_fin, ZMod.card] using Fintype.card_le_of_injective u h.injective_left

/-- An `r`-restricted matching vector family in `(ZMod m)^n` is an `S`-matching vector family
for some residue set `S ⊆ ZMod m \ {0}` satisfying `S.card + 1 ≤ r`. -/
def IsRestrictedMVF (r : ℕ) {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) : Prop :=
  ∃ S : Finset (ZMod m), S.card + 1 ≤ r ∧ IsSMatchingVectorFamily S u v

/-- Definitional equality characterizing `IsRestrictedMVF`. -/
theorem isRestrictedMVF_def (r : ℕ) {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsRestrictedMVF r u v =
      (∃ S : Finset (ZMod m), S.card + 1 ≤ r ∧ IsSMatchingVectorFamily S u v) := by
  rfl

/-- Unfolding equivalence characterizing `IsRestrictedMVF`. -/
theorem isRestrictedMVF_iff (r : ℕ) {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsRestrictedMVF r u v ↔
      ∃ S : Finset (ZMod m), S.card + 1 ≤ r ∧ IsSMatchingVectorFamily S u v := by
  rfl

/-- Every `r`-restricted matching vector family is an unrestricted matching vector family. -/
theorem IsRestrictedMVF.isMatchingVectorFamily {r m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsRestrictedMVF r u v) :
    IsMatchingVectorFamily u v := by
  rcases h with ⟨S, _, hS⟩
  exact hS.isMatchingVectorFamily

/-- Monotonicity of `IsRestrictedMVF` in the query parameter `r ≤ r'`. -/
theorem IsRestrictedMVF.mono {r r' m n K : ℕ} (hrr' : r ≤ r')
    {u v : Fin K → Fin n → ZMod m} (h : IsRestrictedMVF r u v) :
    IsRestrictedMVF r' u v := by
  rcases h with ⟨S, hcard, hS⟩
  exact ⟨S, hcard.trans hrr', hS⟩

/-- Any `r`-restricted matching vector family in `(ZMod m)^n` (`m ≥ 1`) has size
`K ≤ m ^ n`. -/
theorem IsRestrictedMVF.card_le_pow {r m n K : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} (h : IsRestrictedMVF r u v) :
    K ≤ m ^ n :=
  h.isMatchingVectorFamily.card_le_pow

/-- Extremal size `MV(m, n)` of the largest matching vector family in `(ZMod m)^n`. -/
noncomputable def maxMVFSize (m n : ℕ) : ℕ :=
  sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsMatchingVectorFamily u v}

/-- Definitional equality characterizing `maxMVFSize`. -/
theorem maxMVFSize_def (m n : ℕ) :
    maxMVFSize m n =
      sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsMatchingVectorFamily u v} := by
  rfl

/-- Extremal size `MV(m, n, r)` of the largest `r`-restricted matching vector family in
`(ZMod m)^n`. -/
noncomputable def maxRestrictedMVFSize (m n r : ℕ) : ℕ :=
  sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v}

/-- Definitional equality characterizing `maxRestrictedMVFSize`. -/
theorem maxRestrictedMVFSize_def (m n r : ℕ) :
    maxRestrictedMVFSize m n r =
      sSup {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v} := by
  rfl

/-- For `m ≥ 1`, the set of achievable matching vector family sizes in `(ZMod m)^n` is bounded
above by `m ^ n`. -/
theorem bddAbove_mvfSizeSet (m n : ℕ) [NeZero m] :
    BddAbove {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsMatchingVectorFamily u v} :=
  ⟨m ^ n, fun _ ⟨_, _, h⟩ ↦ h.card_le_pow⟩

/-- For `m ≥ 1`, the set of achievable `r`-restricted matching vector family sizes in
`(ZMod m)^n` is bounded above by `m ^ n`. -/
theorem bddAbove_restrictedMVFSizeSet (m n r : ℕ) [NeZero m] :
    BddAbove {K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v} :=
  ⟨m ^ n, fun _ ⟨_, _, h⟩ ↦ h.card_le_pow⟩

/-- Every matching vector family of size `K` in `(ZMod m)^n` (`m ≥ 1`) satisfies
`K ≤ maxMVFSize m n`. -/
theorem le_maxMVFSize {m n K : ℕ} [NeZero m] {u v : Fin K → Fin n → ZMod m}
    (h : IsMatchingVectorFamily u v) :
    K ≤ maxMVFSize m n :=
  le_csSup (bddAbove_mvfSizeSet m n) ⟨u, v, h⟩

/-- Every `r`-restricted matching vector family of size `K` in `(ZMod m)^n` (`m ≥ 1`) satisfies
`K ≤ maxRestrictedMVFSize m n r`. -/
theorem le_maxRestrictedMVFSize {m n r K : ℕ} [NeZero m] {u v : Fin K → Fin n → ZMod m}
    (h : IsRestrictedMVF r u v) :
    K ≤ maxRestrictedMVFSize m n r :=
  le_csSup (bddAbove_restrictedMVFSizeSet m n r) ⟨u, v, h⟩

/-- Upper bound criterion for `maxRestrictedMVFSize`: if every `r`-restricted matching vector
family in `(ZMod m)^n` has size `≤ B`, then `maxRestrictedMVFSize m n r ≤ B`. -/
theorem maxRestrictedMVFSize_le_of_forall {m n r B : ℕ}
    (hB : ∀ (K : ℕ) (u v : Fin K → Fin n → ZMod m), IsRestrictedMVF r u v → K ≤ B) :
    maxRestrictedMVFSize m n r ≤ B := by
  rw [maxRestrictedMVFSize_def]
  by_cases hne : ({K : ℕ | ∃ u v : Fin K → Fin n → ZMod m, IsRestrictedMVF r u v}).Nonempty
  · exact csSup_le hne (fun K ⟨u, v, huv⟩ ↦ hB K u v huv)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le B

/-- Trivial exponential upper bound `maxRestrictedMVFSize m n r ≤ m ^ n` for `m ≥ 1`. -/
theorem maxRestrictedMVFSize_le_pow (m n r : ℕ) [NeZero m] :
    maxRestrictedMVFSize m n r ≤ m ^ n :=
  maxRestrictedMVFSize_le_of_forall (fun _ _ _ h ↦ h.card_le_pow)

/-- For `m ≥ 1`, there always exists a matching vector family of size `1` in `(ZMod m)^n`, so
`1 ≤ maxMVFSize m n`. -/
theorem one_le_maxMVFSize (m n : ℕ) [NeZero m] :
    1 ≤ maxMVFSize m n := by
  refine le_maxMVFSize (u := (0 : Fin 1 → Fin n → ZMod m))
    (v := (0 : Fin 1 → Fin n → ZMod m)) ?_
  refine ⟨fun _ ↦ by simp, fun i j hij ↦ ?_⟩
  exact False.elim (hij (Subsingleton.elim i j))

/-- For `m ≥ 1` and `1 ≤ r`, the singleton zero pair witnesses
`1 ≤ maxRestrictedMVFSize m n r`. -/
theorem one_le_maxRestrictedMVFSize (m n r : ℕ) [NeZero m] (hr : 1 ≤ r) :
    1 ≤ maxRestrictedMVFSize m n r := by
  refine le_maxRestrictedMVFSize (r := r) (u := (0 : Fin 1 → Fin n → ZMod m))
    (v := (0 : Fin 1 → Fin n → ZMod m)) ?_
  refine ⟨∅, by simpa using hr, Finset.notMem_empty 0, fun _ ↦ by simp, fun i j hij ↦ ?_⟩
  exact False.elim (hij (Subsingleton.elim i j))

end MatchingVectorFamilies

/-! ### Reduction modulo divisors and prime-factor bound -/

section ModularReduction

/-- Entrywise reduction of a vector family `u : Fin K → Fin n → ZMod m` modulo `m'`. -/
def reduceFamilyMod (m' : ℕ) {m n K : ℕ} (u : Fin K → Fin n → ZMod m) :
    Fin K → Fin n → ZMod m' :=
  fun i j ↦ ZMod.cast (u i j)

/-- Definitional equality characterizing `reduceFamilyMod`. -/
theorem reduceFamilyMod_def (m' : ℕ) {m n K : ℕ} (u : Fin K → Fin n → ZMod m) :
    reduceFamilyMod m' u = fun i j ↦ ZMod.cast (u i j) := by
  rfl

/-- Evaluation of `reduceFamilyMod` at vector index `i` and coordinate `j`. -/
@[simp]
theorem reduceFamilyMod_apply (m' : ℕ) {m n K : ℕ} (u : Fin K → Fin n → ZMod m)
    (i : Fin K) (j : Fin n) :
    reduceFamilyMod m' u i j = ZMod.cast (u i j) := by
  rfl

/-- When `m' ∣ m`, reducing two vector families modulo `m'` commutes with inner products. -/
theorem reduceFamilyMod_dotProduct {m' m n K : ℕ} (h : m' ∣ m)
    (u v : Fin K → Fin n → ZMod m) (i j : Fin K) :
    reduceFamilyMod m' u i ⬝ᵥ reduceFamilyMod m' v j = ZMod.cast (u i ⬝ᵥ v j) := by
  simp only [dotProduct, reduceFamilyMod_apply, ← ZMod.castHom_apply (h := h) (R := ZMod m')]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul]

private theorem zmod_cast_eq_zero_iff_dvd {m m' : ℕ} [NeZero m] (x : ZMod m) :
    (ZMod.cast x : ZMod m') = 0 ↔ m' ∣ x.val := by
  rw [ZMod.cast_eq_val, CharP.cast_eq_zero_iff (ZMod m') m' x.val]

/-- If `(u, v)` is an `S`-matching vector family modulo `m` and remains a matching vector
family modulo a divisor `m' ∣ m`, then `(u, v) mod m'` is `(S.card + 1)`-restricted modulo
`m'`. -/
theorem IsSMatchingVectorFamily.isRestrictedMVF_reduceFamilyMod_of_isMatchingVectorFamily
    {m m' n K : ℕ} {S : Finset (ZMod m)} {u v : Fin K → Fin n → ZMod m}
    (hS : IsSMatchingVectorFamily S u v) (hdvd : m' ∣ m)
    (hMVF : IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v)) :
    IsRestrictedMVF (S.card + 1) (reduceFamilyMod m' u) (reduceFamilyMod m' v) := by
  classical
  refine ⟨(S.image (ZMod.cast : ZMod m → ZMod m')).erase 0, ?_, ?_⟩
  · have h1 : ((S.image (ZMod.cast : ZMod m → ZMod m')).erase 0).card ≤
        (S.image (ZMod.cast : ZMod m → ZMod m')).card := Finset.card_erase_le
    have h2 : (S.image (ZMod.cast : ZMod m → ZMod m')).card ≤ S.card := Finset.card_image_le
    omega
  · refine ⟨Finset.notMem_erase 0 _, hMVF.1, fun i j hij ↦ ?_⟩
    rw [Finset.mem_erase]
    refine ⟨hMVF.2 i j hij, ?_⟩
    rw [reduceFamilyMod_dotProduct hdvd]
    exact Finset.mem_image_of_mem _ (hS.dotProduct_mem_of_ne hij)

/-- If `(u, v)` is an `S`-matching vector family modulo `m` that fails to be a matching vector
family modulo every proper divisor `m' ∣ m` (`m' < m`), then `m` has at most `S.card` distinct
prime factors. -/
theorem primeFactors_card_le_of_minimal_sMVF {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (hMVF : IsSMatchingVectorFamily S u v)
    (hmin : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v)) :
    m.primeFactors.card ≤ S.card := by
  classical
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have : NeZero m := ⟨hm0⟩
  have hex : ∀ p ∈ m.primeFactors, ∃ s ∈ S, (m / p) ∣ s.val := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp
    have hmp_dvd : (m / p) ∣ m := Nat.div_dvd_of_dvd hp_dvd
    have hmp_lt : m / p < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hp_prime.one_lt
    have hnot := hmin (m / p) hmp_dvd hmp_lt
    rw [isMatchingVectorFamily_iff, not_and_or] at hnot
    have hdiag : ∀ i : Fin K,
        reduceFamilyMod (m / p) u i ⬝ᵥ reduceFamilyMod (m / p) v i = 0 := by
      intro i
      rw [reduceFamilyMod_dotProduct hmp_dvd, hMVF.dotProduct_self i, ZMod.cast_zero]
    rcases hnot with hnot_diag | hnot_off
    · exact False.elim (hnot_diag hdiag)
    · push Not at hnot_off
      rcases hnot_off with ⟨i, j, hij, hzero⟩
      rw [reduceFamilyMod_dotProduct hmp_dvd, zmod_cast_eq_zero_iff_dvd] at hzero
      exact ⟨u i ⬝ᵥ v j, hMVF.dotProduct_mem_of_ne hij, hzero⟩
  choose f hf_mem hf_dvd using hex
  have hinj : Set.InjOn (fun p : ℕ ↦ if hp : p ∈ m.primeFactors then f p hp else 0)
      (m.primeFactors : Set ℕ) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rw [Finset.mem_coe] at hp₁ hp₂
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    by_contra hne
    have hp₁_prime : p₁.Prime := Nat.prime_of_mem_primeFactors hp₁
    have hp₂_prime : p₂.Prime := Nat.prime_of_mem_primeFactors hp₂
    have hp₁_dvd : p₁ ∣ m := Nat.dvd_of_mem_primeFactors hp₁
    have hp₂_dvd : p₂ ∣ m := Nat.dvd_of_mem_primeFactors hp₂
    have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁_prime hp₂_prime).mpr hne
    have hpq_dvd : p₁ * p₂ ∣ m := hcop.mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
    rcases hpq_dvd with ⟨r, hr⟩
    have hr_pos : 0 < r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · simp only [mul_zero] at hr
        exact False.elim (hm0 hr)
      · exact hpos
    have hmp₁ : m / p₁ = p₂ * r := by
      rw [hr, mul_assoc]
      exact Nat.mul_div_right (p₂ * r) hp₁_prime.pos
    have hmp₂ : m / p₂ = p₁ * r := by
      have hr' : m = p₂ * (p₁ * r) := by rw [hr]; ring
      rw [hr']
      exact Nat.mul_div_right (p₁ * r) hp₂_prime.pos
    let s := f p₁ hp₁
    have hd₁ : p₂ * r ∣ s.val := hmp₁ ▸ hf_dvd p₁ hp₁
    have hd₂ : p₁ * r ∣ s.val := by
      have : (m / p₂) ∣ (f p₂ hp₂).val := hf_dvd p₂ hp₂
      rwa [hmp₂, ← heq] at this
    rcases hd₁ with ⟨k, hk⟩
    have hd₂' : r * p₁ ∣ r * (p₂ * k) := by
      have h1 : r * p₁ = p₁ * r := mul_comm r p₁
      have h2 : r * (p₂ * k) = s.val := by rw [hk]; ring
      rw [h1, h2]
      exact hd₂
    have hp₁_dvd_p₂k : p₁ ∣ p₂ * k := (Nat.mul_dvd_mul_iff_left hr_pos).mp hd₂'
    have hp₁_dvd_k : p₁ ∣ k := hcop.dvd_of_dvd_mul_left hp₁_dvd_p₂k
    rcases hp₁_dvd_k with ⟨t, rfl⟩
    have hm_dvd_s : m ∣ s.val := ⟨t, by rw [hk, hr]; ring⟩
    have hs_pos : 0 < s.val := by
      by_contra hs0
      have hs_eq0 : s = 0 :=
        (ZMod.val_eq_zero s).mp (Nat.le_zero.mp (not_lt.mp hs0))
      exact hMVF.zero_notMem (hs_eq0 ▸ hf_mem p₁ hp₁)
    exact Nat.not_le_of_gt (ZMod.val_lt s) (Nat.le_of_dvd hs_pos hm_dvd_s)
  refine Finset.card_le_card_of_injOn
    (fun p : ℕ ↦ if hp : p ∈ m.primeFactors then f p hp else 0) ?_ hinj
  intro p hp
  rw [Finset.mem_coe] at hp
  simpa [hp] using hf_mem p hp

end ModularReduction
end InformationTheory

/- ===== inlined: PaperLib/Combinatorics/SetFamily/ErdosKoRado.lean ===== -/



/-!
# Katona's Circle Method and the Erdős–Ko–Rado Theorem

This module formalizes Katona's circle method and the Erdős–Ko–Rado theorem on `r`-uniform
intersecting families of finite subsets, together with extremal star-family sharpness, threshold
sharpness above `n < 2 * r`, and middle-slice non-star extremal witnesses:
1. **Cyclic arcs, cyclic shifts, and star families**: contiguous cyclic arcs
   `PaperLib.Finset.finCyclicArc n r a` on `Fin n`, explicit cyclic shift permutations
   `PaperLib.Finset.finCyclicShift c : Equiv.Perm (Fin n)`, and `r`-uniform star families
   `PaperLib.Finset.starFamily x₀ r` on any `[Fintype X]`, with complete `@[simp, grind =]` APIs,
   rotation equivariance, and disjoint arc pairings under `2 * r ≤ n`.
2. **Katona's intersecting cyclic-arc bound**: for `2 * r ≤ n`, any intersecting family on `Fin n`
   contains at most `r` cyclic arcs of length `r`.
3. **Erdős–Ko–Rado theorem**: double counting incidences over `Numbering X` yields the universal
   multiplicative bound `#𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r` for all
   `2 * r ≤ Fintype.card X`, and the binomial bound `#𝒜 ≤ (Fintype.card X - 1).choose (r - 1)` when
   `1 ≤ r`, both for `(𝒜 : Set (Finset X)).Intersecting` and in `[DecidableEq X]`-free
   `Set (Set X)` form via `PaperLib.Finset.intersecting_image_coe` (using `classical` internally).
4. **Sharpness and boundary witnesses**: star families attain `(Fintype.card X - 1).choose (r - 1)`
   whenever `1 ≤ r` and `2 * r ≤ Fintype.card X`; when `r < Fintype.card X < 2 * r`, the complete
   slice `Finset.univ.powersetCard r` is intersecting of size strictly exceeding
   `(Fintype.card X - 1).choose (r - 1)`; and at `n = 2 * r = 4`, a non-star triangle on `Fin 4`
   attains the maximum size `3` with empty total intersection.

## Main declarations

- `PaperLib.Finset.finCyclicArc`, `PaperLib.Finset.finCyclicArc_def`,
  `PaperLib.Finset.mem_finCyclicArc`, `PaperLib.Finset.finCyclicArc_zero_right`: cyclic arcs of
  length `r` on `Fin n` and membership API.
- `PaperLib.Finset.finCyclicShift`, `PaperLib.Finset.finCyclicShift_def`,
  `PaperLib.Finset.finCyclicShift_apply`, `PaperLib.Finset.finCyclicShift_symm_apply`,
  `PaperLib.Finset.val_finCyclicShift_apply`, `PaperLib.Finset.val_finCyclicShift_symm_apply`,
  `PaperLib.Finset.finCyclicShift_zero`, `PaperLib.Finset.finCyclicShift_apply_zero`,
  `PaperLib.Finset.finCyclicShift_trans`: cyclic shift permutations on `Fin n`.
- `PaperLib.Finset.starFamily`, `PaperLib.Finset.starFamily_def`, `PaperLib.Finset.mem_starFamily`,
  `PaperLib.Finset.starFamily_zero`, `PaperLib.Finset.starFamily_eq_empty_of_card_lt`: `r`-uniform
  star families centered at a point `x₀ ∈ X`.
- `PaperLib.Finset.card_finCyclicArc`, `PaperLib.Finset.finCyclicArc_zero_left`,
  `PaperLib.Finset.map_finCyclicShift_finCyclicArc`,
  `PaperLib.Finset.disjoint_finCyclicArc_zero_of_le`, `PaperLib.Finset.disjoint_finCyclicArc_pair`:
  cardinality, initial-segment form, rotation equivariance, and disjoint pairings of cyclic arcs.
- `PaperLib.Finset.card_filter_finCyclicArc_le`, `PaperLib.Finset.card_filter_mem_finCyclicArc_le`:
  Katona's `≤ r` bound on cyclic arcs belonging to an intersecting family when `2 * r ≤ n`.
- `PaperLib.Finset.intersecting_image_coe`,
  `PaperLib.Finset.card_mul_le_choose_mul_of_sized_intersecting`,
  `PaperLib.Finset.card_mul_le_choose_mul_of_sized_of_intersecting_coe`,
  `PaperLib.Finset.card_le_choose_pred_of_sized_intersecting`,
  `PaperLib.Finset.card_le_choose_pred_of_sized_of_intersecting_coe`: universal multiplicative and
  binomial forms of the Erdős–Ko–Rado theorem on arbitrary finite types.
- `PaperLib.Finset.sized_starFamily`, `PaperLib.Finset.intersecting_starFamily`,
  `PaperLib.Finset.card_starFamily`,
  `PaperLib.Finset.exists_sized_intersecting_card_eq_choose_pred`,
  `PaperLib.Finset.exists_sized_intersecting_coe_card_eq_choose_pred`,
  `PaperLib.Finset.intersecting_powersetCard_of_lt_two_mul`,
  `PaperLib.Finset.intersecting_coe_powersetCard_of_lt_two_mul`,
  `PaperLib.Nat.choose_pred_lt_choose`,
  `PaperLib.Finset.exists_sized_intersecting_gt_choose_pred`,
  `PaperLib.Finset.exists_sized_intersecting_coe_gt_choose_pred`,
  `PaperLib.Finset.exists_nontrivial_starFamily_and_non_intersecting_fin_four`,
  `PaperLib.Finset.exists_nontrivial_non_star_sized_intersecting_fin_four`,
  `PaperLib.Finset.exists_nontrivial_threshold_sharpness_fin_three`: extremal star families,
  threshold sharpness, and nontrivial witnesses.
-/


open scoped Finset Nat

namespace PaperLib.Finset

section CyclicArcsAndShifts

/-- The contiguous cyclic arc `I_{n, r}(a) = {(a + i) mod n | i ∈ Fin r}` of length `r` starting at
`a` on `Fin n`. -/
@[expose]
def finCyclicArc (n r : ℕ) (a : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin r)).image
    (fun i : Fin r ↦ (⟨(a.val + i.val) % n, Nat.mod_lt _ a.pos⟩ : Fin n))

/-- Definitional unfolding of `finCyclicArc`. -/
theorem finCyclicArc_def (n r : ℕ) (a : Fin n) :
    finCyclicArc n r a =
      (Finset.univ : Finset (Fin r)).image
        (fun i : Fin r ↦ (⟨(a.val + i.val) % n, Nat.mod_lt _ a.pos⟩ : Fin n)) := rfl

/-- Membership in `finCyclicArc n r a`: `x` lies in the cyclic arc of length `r` starting at `a`
if and only if `x.val = (a.val + i.val) % n` for some `i : Fin r`. -/
@[simp, grind =]
theorem mem_finCyclicArc {n r : ℕ} {a x : Fin n} :
    x ∈ finCyclicArc n r a ↔ ∃ i : Fin r, (a.val + i.val) % n = x.val := by
  simp [finCyclicArc_def, Fin.ext_iff]

/-- Every cyclic arc of length `0` is empty. -/
@[simp, grind =]
theorem finCyclicArc_zero_right (n : ℕ) (a : Fin n) : finCyclicArc n 0 a = ∅ := by
  ext x
  simp

/-- The cyclic shift `τ_c : Fin n ≃ Fin n` sending `x ↦ (c + x) mod n`, with explicit inverse
`y ↦ (y + (n - c)) mod n`. -/
@[expose]
def finCyclicShift {n : ℕ} (c : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨(c.val + x.val) % n, Nat.mod_lt _ c.pos⟩
  invFun y := ⟨(y.val + (n - c.val)) % n, Nat.mod_lt _ c.pos⟩
  left_inv x := by
    ext
    dsimp only
    have _hc : c.val ≤ n := c.isLt.le
    rw [Nat.mod_add_mod, show c.val + x.val + (n - c.val) = x.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv y := by
    ext
    dsimp only
    have _hc : c.val ≤ n := c.isLt.le
    rw [Nat.add_mod_mod, show c.val + (y.val + (n - c.val)) = y.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

/-- Definitional unfolding of `finCyclicShift`. -/
theorem finCyclicShift_def {n : ℕ} (c : Fin n) :
    finCyclicShift c =
      { toFun := fun x ↦ ⟨(c.val + x.val) % n, Nat.mod_lt _ c.pos⟩
        invFun := fun y ↦ ⟨(y.val + (n - c.val)) % n, Nat.mod_lt _ c.pos⟩
        left_inv := (finCyclicShift c).left_inv
        right_inv := (finCyclicShift c).right_inv } := rfl

/-- Evaluation formula for `finCyclicShift c` on `Fin n`. -/
theorem finCyclicShift_apply {n : ℕ} (c x : Fin n) :
    finCyclicShift c x = ⟨(c.val + x.val) % n, Nat.mod_lt _ c.pos⟩ := rfl

/-- Evaluation formula for `(finCyclicShift c).symm` on `Fin n`. -/
theorem finCyclicShift_symm_apply {n : ℕ} (c y : Fin n) :
    (finCyclicShift c).symm y = ⟨(y.val + (n - c.val)) % n, Nat.mod_lt _ c.pos⟩ := rfl

/-- Value of `finCyclicShift c x` in `ℕ`: `(c.val + x.val) % n`. -/
@[simp, grind =]
theorem val_finCyclicShift_apply {n : ℕ} (c x : Fin n) :
    (finCyclicShift c x).val = (c.val + x.val) % n := rfl

/-- Value of `(finCyclicShift c).symm y` in `ℕ`: `(y.val + (n - c.val)) % n`. -/
@[simp, grind =]
theorem val_finCyclicShift_symm_apply {n : ℕ} (c y : Fin n) :
    ((finCyclicShift c).symm y).val = (y.val + (n - c.val)) % n := rfl

/-- Shifting by `0` on `Fin n` is the identity permutation `Equiv.refl (Fin n)`. -/
@[simp]
theorem finCyclicShift_zero {n : ℕ} [NeZero n] :
    finCyclicShift (0 : Fin n) = Equiv.refl (Fin n) := by
  ext x
  simp [Nat.mod_eq_of_lt x.isLt]

/-- Shifting `0 ∈ Fin n` by `finCyclicShift c` yields `c`. -/
theorem finCyclicShift_apply_zero {n : ℕ} (hn : 0 < n) (c : Fin n) :
    finCyclicShift c ⟨0, hn⟩ = c := by
  ext
  simp [Nat.mod_eq_of_lt c.isLt]

/-- Composing cyclic shifts by `c₁` and `c₂` equals the cyclic shift by `finCyclicShift c₂ c₁`. -/
@[simp]
theorem finCyclicShift_trans {n : ℕ} (c₁ c₂ : Fin n) :
    (finCyclicShift c₁).trans (finCyclicShift c₂) = finCyclicShift (finCyclicShift c₂ c₁) := by
  ext x
  simp only [Equiv.trans_apply, val_finCyclicShift_apply, Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.add_assoc]

private lemma add_mod_eq_ite_of_lt {n a k : ℕ} (ha : a < n) (hk : k < n) :
    (a + k) % n = if a + k < n then a + k else a + k - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlt : a + k - n < n := by omega
    conv_lhs => rw [show a + k = a + k - n + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Whenever `r ≤ n`, every cyclic arc `finCyclicArc n r a` on `Fin n` has cardinality `r`. -/
theorem card_finCyclicArc {n r : ℕ} (hr : r ≤ n) (a : Fin n) :
    #(finCyclicArc n r a) = r := by
  rw [finCyclicArc_def, Finset.card_image_of_injective, Finset.card_fin]
  intro i j hij
  have hval : (a.val + i.val) % n = (a.val + j.val) % n := congrArg Fin.val hij
  rw [add_mod_eq_ite_of_lt a.isLt (i.isLt.trans_le hr),
    add_mod_eq_ite_of_lt a.isLt (j.isLt.trans_le hr)] at hval
  ext
  split_ifs at hval <;> omega

/-- For `0 < n` and `r ≤ n`, the cyclic arc of length `r` starting at `0 ∈ Fin n` is the initial
segment `{x : Fin n | x.val < r}`. -/
theorem finCyclicArc_zero_left {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    finCyclicArc n r ⟨0, hn⟩ = Finset.univ.filter (fun x : Fin n ↦ x.val < r) := by
  ext x
  simp only [mem_finCyclicArc, zero_add, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hx ↦ ⟨⟨x.val, hx⟩, Nat.mod_eq_of_lt (hx.trans_le hr)⟩⟩
  rintro ⟨i, hi⟩
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le hr)] at hi
  exact hi ▸ i.isLt

/-- Rotation equivariance of cyclic arcs: mapping `finCyclicArc n r b` under `finCyclicShift c`
produces `finCyclicArc n r (finCyclicShift c b)`. -/
theorem map_finCyclicShift_finCyclicArc {n r : ℕ} (c b : Fin n) :
    (finCyclicArc n r b).map (finCyclicShift c).toEmbedding =
      finCyclicArc n r (finCyclicShift c b) := by
  rw [finCyclicArc_def, finCyclicArc_def, Finset.map_eq_image, Finset.image_image]
  refine Finset.image_congr fun i _ ↦ ?_
  ext
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, val_finCyclicShift_apply, Nat.add_mod_mod,
    Nat.mod_add_mod, Nat.add_assoc]

/-- If `0 < n`, `r ≤ b.val`, and `b.val + r ≤ n`, then the initial arc `finCyclicArc n r ⟨0, hn⟩`
and `finCyclicArc n r b` are disjoint. -/
theorem disjoint_finCyclicArc_zero_of_le {n r : ℕ} (hn : 0 < n) {b : Fin n}
    (hrb : r ≤ b.val) (hbn : b.val + r ≤ n) :
    Disjoint (finCyclicArc n r ⟨0, hn⟩) (finCyclicArc n r b) := by
  rw [finCyclicArc_zero_left hn (by omega), Finset.disjoint_left]
  intro x hx₀ hxb
  rw [Finset.mem_filter] at hx₀
  obtain ⟨j, hj⟩ := mem_finCyclicArc.mp hxb
  rw [Nat.mod_eq_of_lt (by omega : b.val + j.val < n)] at hj
  omega

/-- Under `2 * r ≤ n`, for every `k` with `k + 1 < r`, the cyclic arcs of length `r` starting at
`k + 1` and at `n - r + 1 + k` are disjoint. -/
theorem disjoint_finCyclicArc_pair {n r k : ℕ} (h2r : 2 * r ≤ n) (hk : k + 1 < r) :
    Disjoint (finCyclicArc n r ⟨k + 1, by omega⟩) (finCyclicArc n r ⟨n - r + 1 + k, by omega⟩) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := mem_finCyclicArc.mp hx₁
  obtain ⟨j, hj⟩ := mem_finCyclicArc.mp hx₂
  have hi_lt : k + 1 + i.val < n := by omega
  rw [Nat.mod_eq_of_lt hi_lt] at hi
  rw [add_mod_eq_ite_of_lt (by omega : n - r + 1 + k < n) (by omega : j.val < n)] at hj
  split_ifs at hj <;> omega

end CyclicArcsAndShifts

section StarFamilies

/-- The `r`-uniform star family `𝒮(x₀, r) = {A ⊆ X | #A = r ∧ x₀ ∈ A}` centered at `x₀ ∈ X`. -/
@[expose]
def starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) : Finset (Finset X) :=
  (Finset.univ.powersetCard r).filter (x₀ ∈ ·)

/-- Definitional unfolding of `starFamily`. -/
theorem starFamily_def {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    starFamily x₀ r = (Finset.univ.powersetCard r).filter (x₀ ∈ ·) := rfl

/-- Membership in `starFamily x₀ r`: `A` belongs to the star family iff `#A = r` and `x₀ ∈ A`. -/
@[simp, grind =]
theorem mem_starFamily {X : Type*} [Fintype X] [DecidableEq X] {x₀ : X} {r : ℕ} {A : Finset X} :
    A ∈ starFamily x₀ r ↔ #A = r ∧ x₀ ∈ A := by
  simp [starFamily_def]

/-- The `0`-uniform star family centered at `x₀` is empty. -/
@[simp]
theorem starFamily_zero {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    starFamily x₀ 0 = ∅ := by
  ext A
  simp only [mem_starFamily, Finset.card_eq_zero, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact Finset.notMem_empty x₀

/-- When `Fintype.card X < r`, no `r`-element subset of `X` exists, so `starFamily x₀ r = ∅`. -/
theorem starFamily_eq_empty_of_card_lt {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {r : ℕ}
    (hr : Fintype.card X < r) : starFamily x₀ r = ∅ := by
  ext A
  simp only [mem_starFamily, Finset.notMem_empty, iff_false, not_and]
  intro hcard _
  exact absurd (hcard ▸ A.card_le_univ) (not_le_of_gt hr)

end StarFamilies

section KatonaArcBound

private lemma eq_or_pair_of_arc_index_eq {n r v₁ v₂ : ℕ} (h2r : 2 * r ≤ n)
    (hv₂ : v₂ < n)
    (hm₁ : 1 ≤ v₁ ∧ (v₁ < r ∨ n - r + 1 ≤ v₁))
    (hm₂ : 1 ≤ v₂ ∧ (v₂ < r ∨ n - r + 1 ≤ v₂))
    (heq : (if v₁ < r then v₁ - 1 else v₁ - (n - r + 1)) =
      (if v₂ < r then v₂ - 1 else v₂ - (n - r + 1))) :
    v₁ = v₂ ∨
      (∃ k, k + 1 < r ∧
        ((v₁ = k + 1 ∧ v₂ = n - r + 1 + k) ∨ (v₂ = k + 1 ∧ v₁ = n - r + 1 + k))) := by
  by_cases h₁ : v₁ < r <;> by_cases h₂ : v₂ < r <;> simp only [h₁, h₂, ↓reduceIte] at heq
  · left; omega
  · right
    have hge₂ := hm₂.2.resolve_left h₂
    exact ⟨v₁ - 1, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · right
    have hge₁ := hm₁.2.resolve_left h₁
    exact ⟨v₂ - 1, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · left
    have hge₁ := hm₁.2.resolve_left h₁
    have hge₂ := hm₂.2.resolve_left h₂
    omega

/-- **Katona's Intersecting Cyclic-Arc Bound**: if `2 * r ≤ n` and `𝒞` is an intersecting family of
subsets of `Fin n`, at most `r` starting positions `a : Fin n` satisfy `finCyclicArc n r a ∈ 𝒞`. -/
theorem card_filter_finCyclicArc_le {n r : ℕ} (h2r : 2 * r ≤ n) {𝒞 : Set (Finset (Fin n))}
    [DecidablePred (· ∈ 𝒞)] (h𝒞 : 𝒞.Intersecting) :
    #(Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n r a ∈ 𝒞)) ≤ r := by
  set S := Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n r a ∈ 𝒞)
  by_cases hS : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hS
    have hn : 0 < n := a₀.pos
    have ha₀𝒞 : finCyclicArc n r a₀ ∈ 𝒞 := (Finset.mem_filter.mp ha₀).2
    have hr : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact False.elim (h𝒞.ne_bot ha₀𝒞 (finCyclicArc_zero_right n a₀))
      · exact hpos
    let τ := finCyclicShift a₀
    let z₀ : Fin n := ⟨0, hn⟩
    let S' : Finset (Fin n) := Finset.univ.filter (fun b : Fin n ↦ finCyclicArc n r (τ b) ∈ 𝒞)
    have hS_eq : S'.map τ.toEmbedding = S := by
      ext x
      simp only [S, S', Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨_b, hb, hbx⟩ ↦ hbx ▸ hb,
        fun hx ↦ ⟨τ.symm x, by simpa using hx, τ.apply_symm_apply x⟩⟩
    have hcard_eq : #S = #S' := by rw [← hS_eq, Finset.card_map]
    have hz₀ : z₀ ∈ S' := by
      simp only [S', z₀, τ, Finset.mem_filter, Finset.mem_univ, true_and,
        finCyclicShift_apply_zero hn a₀]
      exact ha₀𝒞
    have hnot_disj : ∀ {b₁ b₂ : Fin n}, b₁ ∈ S' → b₂ ∈ S' →
        ¬ Disjoint (finCyclicArc n r b₁) (finCyclicArc n r b₂) := by
      intro b₁ b₂ hb₁ hb₂ hdisj
      have hmap : Disjoint ((finCyclicArc n r b₁).map τ.toEmbedding)
          ((finCyclicArc n r b₂).map τ.toEmbedding) := (Finset.disjoint_map τ.toEmbedding).mpr hdisj
      rw [map_finCyclicShift_finCyclicArc, map_finCyclicShift_finCyclicArc] at hmap
      exact h𝒞 (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2 hmap
    have hmem_erase : ∀ {b : Fin n}, b ∈ S'.erase z₀ →
        1 ≤ b.val ∧ (b.val < r ∨ n - r + 1 ≤ b.val) := by
      intro b hb
      have hbne : b ≠ z₀ := Finset.ne_of_mem_erase hb
      have hbS' : b ∈ S' := Finset.mem_of_mem_erase hb
      have hval_ne : b.val ≠ 0 := fun h0 ↦ hbne (Fin.ext h0)
      have hnot_mid : ¬ (r ≤ b.val ∧ b.val + r ≤ n) := fun ⟨hrb, hbn⟩ ↦
        hnot_disj hz₀ hbS' (disjoint_finCyclicArc_zero_of_le hn hrb hbn)
      omega
    let phArc : {b // b ∈ S'.erase z₀} → Fin (r - 1) := fun u ↦
      ⟨if u.1.val < r then u.1.val - 1 else u.1.val - (n - r + 1), by
        have hm := hmem_erase u.2
        have _hlt := u.1.isLt
        split_ifs <;> omega⟩
    have hφ_inj : Function.Injective phArc := by
      rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hφ
      have heq : (if b₁.val < r then b₁.val - 1 else b₁.val - (n - r + 1)) =
          (if b₂.val < r then b₂.val - 1 else b₂.val - (n - r + 1)) := congrArg Fin.val hφ
      have hb₁S' : b₁ ∈ S' := Finset.mem_of_mem_erase hb₁
      have hb₂S' : b₂ ∈ S' := Finset.mem_of_mem_erase hb₂
      rcases eq_or_pair_of_arc_index_eq h2r b₂.isLt (hmem_erase hb₁) (hmem_erase hb₂) heq
        with hv | ⟨k, hk, ⟨hv₁, hv₂⟩ | ⟨hv₂, hv₁⟩⟩
      · exact Subtype.ext (Fin.ext hv)
      · have h₁ : b₁ = ⟨k + 1, by omega⟩ := Fin.ext hv₁
        have h₂ : b₂ = ⟨n - r + 1 + k, by omega⟩ := Fin.ext hv₂
        exact False.elim (hnot_disj (h₁ ▸ hb₁S') (h₂ ▸ hb₂S') (disjoint_finCyclicArc_pair h2r hk))
      · have h₂ : b₂ = ⟨k + 1, by omega⟩ := Fin.ext hv₂
        have h₁ : b₁ = ⟨n - r + 1 + k, by omega⟩ := Fin.ext hv₁
        exact False.elim (hnot_disj (h₂ ▸ hb₂S') (h₁ ▸ hb₁S') (disjoint_finCyclicArc_pair h2r hk))
    have herase_le : #(S'.erase z₀) ≤ r - 1 := by
      have hcard := Fintype.card_le_of_injective phArc hφ_inj
      rwa [Fintype.card_coe, Fintype.card_fin] at hcard
    have hS'_eq : #(S'.erase z₀) + 1 = #S' := Finset.card_erase_add_one hz₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le r

/-- `Finset` specialization of Katona's intersecting cyclic-arc bound: for `2 * r ≤ n` and a finite
intersecting family `𝒞 : Finset (Finset (Fin n))`, at most `r` starting points `a : Fin n` satisfy
`finCyclicArc n r a ∈ 𝒞`. -/
theorem card_filter_mem_finCyclicArc_le {n r : ℕ} (h2r : 2 * r ≤ n)
    {𝒞 : Finset (Finset (Fin n))} (h𝒞 : (𝒞 : Set (Finset (Fin n))).Intersecting) :
    #(Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n r a ∈ 𝒞)) ≤ r :=
  card_filter_finCyclicArc_le h2r h𝒞

end KatonaArcBound

section ErdosKoRado

/-- Coercing a family of finite sets `𝒜 : Set (Finset X)` to `Set (Set X)` preserves and reflects
`Set.Intersecting`, giving a `[DecidableEq X]`-free formulation of intersectingness. -/
theorem intersecting_image_coe {X : Type*} [DecidableEq X] {𝒜 : Set (Finset X)} :
    (((↑) : Finset X → Set X) '' 𝒜).Intersecting ↔ 𝒜.Intersecting := by
  constructor
  · intro h A hA B hB hdisj
    exact h ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ (Finset.disjoint_coe.mpr hdisj)
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hdisj
    exact h hA hB (Finset.disjoint_coe.mp hdisj)

private lemma mem_map_equiv_toEmbedding {α β : Type*} {s : Finset α} (e : α ≃ β) {y : β} :
    y ∈ s.map e.toEmbedding ↔ e.symm y ∈ s := by
  rw [Finset.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma card_filter_map_finCyclicArc_eq {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ Fintype.card X) {A : Finset X} (hA : #A = r)
    (a : Fin (Fintype.card X)) :
    #(Finset.univ.filter (fun σ : Numbering X ↦
        (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding = A)) =
      r ! * (Fintype.card X - r)! := by
  have hn : 0 < Fintype.card X := by omega
  let shiftPerm : Numbering X ≃ Numbering X :=
    { toFun := fun π ↦ π.trans (finCyclicShift a)
      invFun := fun σ ↦ σ.trans (finCyclicShift a).symm
      left_inv := fun π ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp }
  have ha_arc : finCyclicArc (Fintype.card X) r a =
      (finCyclicArc (Fintype.card X) r ⟨0, hn⟩).map (finCyclicShift a).toEmbedding := by
    rw [map_finCyclicShift_finCyclicArc, finCyclicShift_apply_zero hn a]
  have hmem_arc : ∀ (σ : Numbering X) (x : X),
      x ∈ (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding ↔
        ((shiftPerm.symm σ) x).val < r := by
    intro σ x
    rw [ha_arc, mem_map_equiv_toEmbedding, mem_map_equiv_toEmbedding,
      finCyclicArc_zero_left hn hrn, Finset.mem_filter]
    simp [shiftPerm]
  have hmap_eq : (Numbering.prefixed A).map shiftPerm.toEmbedding =
      Finset.univ.filter (fun σ : Numbering X ↦
        (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding = A) := by
    ext σ
    rw [mem_map_equiv_toEmbedding, Numbering.mem_prefixed, Finset.mem_filter]
    simp only [Numbering.IsPrefix, Finset.mem_univ, true_and, Finset.ext_iff, hmem_arc, hA]
    exact forall_congr' fun _ ↦ iff_comm
  rw [← hmap_eq, Finset.card_map, Numbering.card_prefixed, hA]

/-- **Erdős–Ko–Rado Theorem (Universal Multiplicative Form)**: for any `[Fintype X]`, any `r : ℕ`
with `2 * r ≤ Fintype.card X`, and any `r`-uniform intersecting family `𝒜 : Finset (Finset X)`,
`#𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r`. -/
theorem card_mul_le_choose_mul_of_sized_intersecting {X : Type*} [Fintype X] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r) (hint : (𝒜 : Set (Finset X)).Intersecting) :
    #𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h𝒜 : 𝒜 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      exact hint.ne_bot hA (Finset.card_eq_zero.mp (hsz hA))
    simp [h𝒜]
  · set n := Fintype.card X
    have hrn : r ≤ n := by omega
    have hupper : (∑ σ : Numbering X,
        #(Finset.univ.filter (fun a : Fin n ↦
          (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜))) ≤ n ! * r := by
      calc (∑ σ : Numbering X,
            #(Finset.univ.filter (fun a : Fin n ↦
              (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜)))
          ≤ ∑ _σ : Numbering X, r := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            have h𝒞σ : ({C : Finset (Fin n) | C.map σ.symm.toEmbedding ∈ 𝒜}).Intersecting := by
              intro C₁ hC₁ C₂ hC₂ hdisj
              exact hint hC₁ hC₂ ((Finset.disjoint_map σ.symm.toEmbedding).mpr hdisj)
            exact card_filter_finCyclicArc_le h2r h𝒞σ
        _ = n ! * r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_numbering, Nat.nsmul_eq_mul]
    have hexact : (∑ σ : Numbering X,
        #(Finset.univ.filter (fun a : Fin n ↦
          (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜))) =
        #𝒜 * n * (r ! * (n - r)!) := by
      have hrewrite : ∀ σ : Numbering X,
          #(Finset.univ.filter (fun a : Fin n ↦
            (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜)) =
          ∑ a : Fin n, ∑ A ∈ 𝒜,
            if (finCyclicArc n r a).map σ.symm.toEmbedding = A then 1 else 0 := by
        intro σ
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact (Finset.sum_ite_eq 𝒜 ((finCyclicArc n r a).map σ.symm.toEmbedding)
          (fun _ ↦ 1)).symm
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      calc (∑ a : Fin n, ∑ σ : Numbering X, ∑ A ∈ 𝒜,
              if (finCyclicArc n r a).map σ.symm.toEmbedding = A then 1 else 0)
          = ∑ a : Fin n, ∑ A ∈ 𝒜,
              #(Finset.univ.filter (fun σ : Numbering X ↦
                (finCyclicArc n r a).map σ.symm.toEmbedding = A)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.card_filter]
        _ = ∑ _a : Fin n, ∑ _A ∈ 𝒜, (r ! * (n - r)!) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
            exact card_filter_map_finCyclicArc_eq hr hrn (hsz hA) a
        _ = #𝒜 * n * (r ! * (n - r)!) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
            ac_rfl
    rw [hexact, ← Nat.choose_mul_factorial_mul_factorial hrn] at hupper
    have hpos : 0 < r ! * (n - r)! := Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (n - r))
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc #𝒜 * n * (r ! * (n - r)!)
        ≤ n.choose r * r ! * (n - r)! * r := hupper
      _ = n.choose r * r * (r ! * (n - r)!) := by ac_rfl

/-- `[DecidableEq X]`-free universal multiplicative Erdős–Ko–Rado inequality via `Set.Intersecting`
on the `Set X` image `((↑) : Finset X → Set X) '' 𝒜`. -/
theorem card_mul_le_choose_mul_of_sized_of_intersecting_coe {X : Type*} [Fintype X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r)
    (hint : (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting) :
    #𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r := by
  classical
  exact card_mul_le_choose_mul_of_sized_intersecting h2r hsz (intersecting_image_coe.mp hint)

/-- **Erdős–Ko–Rado Theorem**: for any `[Fintype X]`, any `1 ≤ r` with `2 * r ≤ Fintype.card X`,
and any `r`-uniform intersecting family `𝒜 : Finset (Finset X)`,
`#𝒜 ≤ (Fintype.card X - 1).choose (r - 1)`. -/
theorem card_le_choose_pred_of_sized_intersecting {X : Type*} [Fintype X] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r) (hint : (𝒜 : Set (Finset X)).Intersecting) :
    #𝒜 ≤ (Fintype.card X - 1).choose (r - 1) := by
  set n := Fintype.card X
  have hn : 1 ≤ n := by omega
  have hmul := card_mul_le_choose_mul_of_sized_intersecting h2r hsz hint
  have habs := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr] at habs
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < n)
  calc #𝒜 * n ≤ n.choose r * r := hmul
    _ = n * (n - 1).choose (r - 1) := habs.symm
    _ = (n - 1).choose (r - 1) * n := Nat.mul_comm _ _

/-- `[DecidableEq X]`-free Erdős–Ko–Rado binomial bound via `Set.Intersecting` on
`((↑) : Finset X → Set X) '' 𝒜`. -/
theorem card_le_choose_pred_of_sized_of_intersecting_coe {X : Type*} [Fintype X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r)
    (hint : (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting) :
    #𝒜 ≤ (Fintype.card X - 1).choose (r - 1) := by
  classical
  exact card_le_choose_pred_of_sized_intersecting hr h2r hsz (intersecting_image_coe.mp hint)

end ErdosKoRado

end PaperLib.Finset

namespace PaperLib.Nat

/-- For `1 ≤ r` and `r < n`, the Erdős–Ko–Rado star bound `(n - 1).choose (r - 1)` is strictly
smaller than the full slice size `n.choose r`. -/
theorem choose_pred_lt_choose {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    (n - 1).choose (r - 1) < n.choose r := by
  have hn : 1 ≤ n := by omega
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_succ_succ']
  exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

end PaperLib.Nat

namespace PaperLib.Finset

section SharpnessAndWitnesses

/-- Every `r`-uniform star family `starFamily x₀ r` is `r`-sized (`Set.Sized r`). -/
theorem sized_starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    (starFamily x₀ r : Set (Finset X)).Sized r :=
  fun _A hA ↦ (mem_starFamily.mp hA).1

/-- Every star family `starFamily x₀ r` is intersecting (`Set.Intersecting`). -/
theorem intersecting_starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    (starFamily x₀ r : Set (Finset X)).Intersecting :=
  fun _A hA _B hB ↦ Finset.not_disjoint_iff.mpr ⟨x₀, (mem_starFamily.mp hA).2,
    (mem_starFamily.mp hB).2⟩

/-- For `1 ≤ r` and any `x₀ ∈ X`, `#(starFamily x₀ r) = (Fintype.card X - 1).choose (r - 1)`. -/
theorem card_starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {r : ℕ} (hr : 1 ≤ r) :
    #(starFamily x₀ r) = (Fintype.card X - 1).choose (r - 1) := by
  have hbij : #(starFamily x₀ r) = #((Finset.univ.erase x₀).powersetCard (r - 1)) := by
    refine Finset.card_nbij' (fun A ↦ A.erase x₀) (fun B ↦ insert x₀ B) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, mem_starFamily] at hA
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun y hy ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩, ?_⟩
      rw [Finset.card_erase_of_mem hA.2, hA.1]
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
      have hx₀B : x₀ ∉ B := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
      rw [Finset.mem_coe, mem_starFamily, Finset.card_insert_of_notMem hx₀B, hB.2,
        Nat.sub_add_cancel hr]
      exact ⟨rfl, Finset.mem_insert_self x₀ B⟩
    · intro A hA
      rw [Finset.mem_coe, mem_starFamily] at hA
      exact Finset.insert_erase hA.2
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
      have hx₀B : x₀ ∉ B := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
      exact Finset.erase_insert hx₀B
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x₀),
    Finset.card_univ]

/-- **Sharpness of Erdős–Ko–Rado**: whenever `1 ≤ r` and `2 * r ≤ Fintype.card X`, there exists an
`r`-uniform intersecting family on `X` attaining `#𝒜 = (Fintype.card X - 1).choose (r - 1)`. -/
theorem exists_sized_intersecting_card_eq_choose_pred {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (𝒜 : Set (Finset X)).Intersecting ∧
      #𝒜 = (Fintype.card X - 1).choose (r - 1) := by
  have hpos : 0 < Fintype.card X := by omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨starFamily x₀ r, sized_starFamily x₀ r, intersecting_starFamily x₀ r,
    card_starFamily x₀ hr⟩

/-- `[DecidableEq X]`-free Erdős–Ko–Rado sharpness witness via `Set.Intersecting` on
`((↑) : Finset X → Set X) '' 𝒜`. -/
theorem exists_sized_intersecting_coe_card_eq_choose_pred {X : Type*} [Fintype X] {r : ℕ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting ∧
      #𝒜 = (Fintype.card X - 1).choose (r - 1) := by
  classical
  obtain ⟨𝒜, hsz, hint, hcard⟩ := exists_sized_intersecting_card_eq_choose_pred hr h2r
  exact ⟨𝒜, hsz, intersecting_image_coe.mpr hint, hcard⟩

/-- When `Fintype.card X < 2 * r`, the complete `r`-uniform slice `Finset.univ.powersetCard r` on
`X` is intersecting. -/
theorem intersecting_powersetCard_of_lt_two_mul {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (h2r : Fintype.card X < 2 * r) :
    ((Finset.univ.powersetCard r : Finset (Finset X)) : Set (Finset X)).Intersecting := by
  intro A hA B hB hdisj
  have hcardA : #A = r := (Finset.mem_powersetCard.mp hA).2
  have hcardB : #B = r := (Finset.mem_powersetCard.mp hB).2
  have hunion : #(A ∪ B) = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB, Nat.two_mul]
  have hle : #(A ∪ B) ≤ Fintype.card X := (A ∪ B).card_le_univ
  omega

/-- `[DecidableEq X]`-free intersectingness of `Finset.univ.powersetCard r` when
`Fintype.card X < 2 * r`. -/
theorem intersecting_coe_powersetCard_of_lt_two_mul {X : Type*} [Fintype X] {r : ℕ}
    (h2r : Fintype.card X < 2 * r) :
    (((↑) : Finset X → Set X) ''
      ((Finset.univ.powersetCard r : Finset (Finset X)) : Set (Finset X))).Intersecting := by
  classical
  exact intersecting_image_coe.mpr (intersecting_powersetCard_of_lt_two_mul h2r)

/-- **Threshold sharpness of `2 * r ≤ Fintype.card X`**: whenever `r < Fintype.card X` and
`Fintype.card X < 2 * r`, there exists an `r`-uniform intersecting family `𝒜` on `X` of cardinality
`(Fintype.card X).choose r` strictly exceeding `(Fintype.card X - 1).choose (r - 1)`. -/
theorem exists_sized_intersecting_gt_choose_pred {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hrn : r < Fintype.card X) (h2r : Fintype.card X < 2 * r) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (𝒜 : Set (Finset X)).Intersecting ∧
      #𝒜 = (Fintype.card X).choose r ∧
      (Fintype.card X - 1).choose (r - 1) < #𝒜 := by
  have hr : 1 ≤ r := by omega
  refine ⟨Finset.univ.powersetCard r, Set.sized_powersetCard Finset.univ r,
    intersecting_powersetCard_of_lt_two_mul h2r, ?_, ?_⟩
  · rw [Finset.card_powersetCard, Finset.card_univ]
  · rw [Finset.card_powersetCard, Finset.card_univ]
    exact PaperLib.Nat.choose_pred_lt_choose hr hrn

/-- `[DecidableEq X]`-free threshold sharpness of `2 * r ≤ Fintype.card X` when
`r < Fintype.card X < 2 * r`. -/
theorem exists_sized_intersecting_coe_gt_choose_pred {X : Type*} [Fintype X] {r : ℕ}
    (hrn : r < Fintype.card X) (h2r : Fintype.card X < 2 * r) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting ∧
      #𝒜 = (Fintype.card X).choose r ∧
      (Fintype.card X - 1).choose (r - 1) < #𝒜 := by
  classical
  obtain ⟨𝒜, hsz, hint, hcard, hlt⟩ := exists_sized_intersecting_gt_choose_pred hrn h2r
  exact ⟨𝒜, hsz, intersecting_image_coe.mpr hint, hcard, hlt⟩

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 4` at `r = 2`:
`starFamily 0 2` is `2`-uniform, intersecting of maximum size `3` and contains exactly `2` cyclic
arcs of length `2`, whereas the complementary cyclic-arc pair `{finCyclicArc 4 2 0,
finCyclicArc 4 2 2}` is `2`-uniform of size `2` and NOT intersecting. -/
theorem exists_nontrivial_starFamily_and_non_intersecting_fin_four :
    Nontrivial (Fin 4) ∧
      (starFamily (0 : Fin 4) 2 : Set (Finset (Fin 4))).Sized 2 ∧
      (starFamily (0 : Fin 4) 2 : Set (Finset (Fin 4))).Intersecting ∧
      #(starFamily (0 : Fin 4) 2) = 3 ∧
      #(Finset.univ.filter (fun a : Fin 4 ↦ finCyclicArc 4 2 a ∈ starFamily (0 : Fin 4) 2)) = 2 ∧
      (({finCyclicArc 4 2 0, finCyclicArc 4 2 2} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).Sized 2 ∧
      ¬ (({finCyclicArc 4 2 0, finCyclicArc 4 2 2} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).Intersecting := by
  refine ⟨inferInstance, sized_starFamily 0 2, intersecting_starFamily 0 2, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact card_finCyclicArc (by omega) 0
    · rw [Finset.mem_singleton.mp hA']
      exact card_finCyclicArc (by omega) 2
  · intro hint
    exact hint (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (disjoint_finCyclicArc_zero_of_le (by omega) (by decide) (by decide))

/-- **Middle-slice non-star extremal witness (`n = 2 * r = 4`)**: on the nontrivial ground set
`Fin 4` with `r = 2`, the triangle `{{0, 1}, {1, 2}, {0, 2}}` is `2`-uniform and intersecting of
maximum Erdős–Ko–Rado cardinality `3`, yet has empty total intersection and differs from
`starFamily x₀ 2` for every `x₀ : Fin 4`. -/
theorem exists_nontrivial_non_star_sized_intersecting_fin_four :
    let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {0, 2}}
    Nontrivial (Fin 4) ∧
      (𝒜 : Set (Finset (Fin 4))).Sized 2 ∧
      (𝒜 : Set (Finset (Fin 4))).Intersecting ∧
      #𝒜 = (Fintype.card (Fin 4) - 1).choose (2 - 1) ∧
      (∀ x₀ : Fin 4, ∃ A ∈ 𝒜, x₀ ∉ A) ∧
      (∀ x₀ : Fin 4, 𝒜 ≠ starFamily x₀ 2) := by
  dsimp only
  have hsz : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))), #A = 2 := by decide
  have hint : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))),
      ∀ B ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))), ¬ Disjoint A B := by decide
  have hno_center : ∀ x₀ : Fin 4, ∃ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))),
      x₀ ∉ A := by decide
  refine ⟨inferInstance, hsz, hint, by decide, hno_center, ?_⟩
  intro x₀ hEq
  obtain ⟨A, hA, hx₀A⟩ := hno_center x₀
  exact hx₀A (mem_starFamily.mp (hEq ▸ hA)).2

/-- Concrete `[Nontrivial]` threshold-sharpness witness on `Fin 3` at `r = 2` (`3 < 2 * 2`): the
complete `2`-uniform slice `Finset.univ.powersetCard 2` is `2`-sized and intersecting of size
`3 > (3 - 1).choose (2 - 1) = 2`. -/
theorem exists_nontrivial_threshold_sharpness_fin_three :
    Nontrivial (Fin 3) ∧
      ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))).Sized 2 ∧
      ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) :
        Set (Finset (Fin 3))).Intersecting ∧
      (Fintype.card (Fin 3) - 1).choose (2 - 1) <
        #(Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) :=
  ⟨inferInstance, Set.sized_powersetCard Finset.univ 2,
    intersecting_powersetCard_of_lt_two_mul (X := Fin 3) (r := 2) (by decide), by decide⟩

end SharpnessAndWitnesses

end PaperLib.Finset


/- ===== inlined: PaperLib/Combinatorics/SetFamily/ErdosMatching.lean ===== -/



/-!
# Erdős Matching Number, the Erdős Matching Conjecture, and the Bollobás–Daykin–Erdős Theorem

This module develops the matching theory of finite set families, the extremal Erdős matching
function `m(n, k, s)`, the canonical open Erdős Matching Conjecture, exact boundary evaluations,
a proof under standard Lean axioms of the Bollobás–Daykin–Erdős theorem (`n ≥ 2 k^3 s`), and an
explicit
refutation of the Frankl–Kupavskii misprint `n ≥ (5/3)sk - (2/2)s`:

1. **Pairwise-disjoint set matchings and matching number**: `Finset.IsSetMatching M ℱ` and the
   matching number `Finset.setMatchingNum ℱ`, with empty/singleton, monotonicity, maximal-matching
   hitting, equivalence-invariance, and intersecting-family characterizations.
2. **Extremal matching function and canonical families**: `Finset.erdosMatchingExtremal n k s`
   (the maximum cardinality of a `k`-uniform family on `n` vertices with matching number `≤ s`),
   together with the star/hitting family `Finset.finMatchingStar n k s` and clique family
   `Finset.finMatchingClique n k s` yielding the universal lower bound
   `max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) ≤ erdosMatchingExtremal n k s`
   for `1 ≤ k` and `k * (s + 1) ≤ n`.
3. **Erdős Matching Conjecture**: `Finset.ErdosMatchingConjectureAt n k s` and
   `Finset.ErdosMatchingConjecture` formalized as (under standard Lean axioms) `Prop` predicates,
   with `_def` / `_iff`
   APIs and boundary sharpness witnesses.
4. **Unconditional boundary evaluations**: exact evaluations at `n < k * (s + 1)`, `s = 0`, `k = 0`,
   `k = 1`, and `s = 1` (via Erdős–Ko–Rado).
5. **Bollobás–Daykin–Erdős Theorem (1976)**: proved under standard Lean axioms, induction on `s`
   proving
   `#ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k` whenever `1 ≤ k`,
   `2 * k ^ 3 * s ≤ Fintype.card α`, `(ℱ : Set (Finset α)).Sized k`, and `setMatchingNum ℱ ≤ s`
   (including `s = 0`), yielding `Finset.erdosMatchingConjectureAt_of_two_mul_cube_le`.
6. **Refutation of the Frankl–Kupavskii typo**: explicit infinite family refuting
   `n ≥ (5/3) s k - (2/2) s` (`3 * n ≥ 5 * s * k - 3 * s`) at `k = 2`, `s = 6(s₀ + 1)`,
   `n = 14(s₀ + 1)`.

## Main declarations

- `Finset.IsSetMatching`, `Finset.isSetMatching_def`, `Finset.isSetMatching_iff`,
  `Finset.isSetMatching_empty_left`, `Finset.isSetMatching_singleton_iff`,
  `Finset.IsSetMatching.mono_right`, `Finset.IsSetMatching.subset`,
  `Finset.setMatchingNum`, `Finset.setMatchingNum_def`,
  `Finset.le_setMatchingNum_of_isSetMatching`, `Finset.setMatchingNum_le_iff`,
  `Finset.exists_isSetMatching_card_eq_setMatchingNum`, `Finset.setMatchingNum_empty`,
  `Finset.setMatchingNum_eq_zero_iff`, `Finset.setMatchingNum_le_one_iff_intersecting`,
  `Finset.setMatchingNum_le_one_iff_intersecting_of_sized`, `Finset.setMatchingNum_mono`,
  `Finset.exists_maximal_isSetMatching`, `Finset.setMatchingNum_image_equiv`.
- `Finset.erdosMatchingExtremal`, `Finset.erdosMatchingExtremal_def`,
  `Finset.card_le_erdosMatchingExtremal_fin`, `Finset.card_le_erdosMatchingExtremal`,
  `Finset.exists_eq_erdosMatchingExtremal`, `Finset.erdosMatchingExtremal_le_choose`,
  `Finset.erdosMatchingExtremal_mono_right`.
- `Finset.finMatchingStar`, `Finset.finMatchingStar_def`, `Finset.mem_finMatchingStar`,
  `Finset.sized_finMatchingStar`, `Finset.setMatchingNum_finMatchingStar_le`,
  `Finset.card_finMatchingStar`, `Finset.choose_sub_choose_le_erdosMatchingExtremal`.
- `Finset.finMatchingClique`, `Finset.finMatchingClique_def`, `Finset.mem_finMatchingClique`,
  `Finset.sized_finMatchingClique`, `Finset.setMatchingNum_finMatchingClique_le`,
  `Finset.card_finMatchingClique`, `Finset.choose_clique_le_erdosMatchingExtremal`,
  `Finset.max_choose_le_erdosMatchingExtremal`.
- `Finset.ErdosMatchingConjectureAt`, `Finset.erdosMatchingConjectureAt_def`,
  `Finset.erdosMatchingConjectureAt_iff`, `Finset.ErdosMatchingConjecture`,
  `Finset.erdosMatchingConjecture_def`, `Finset.erdosMatchingConjecture_iff`.
- `Finset.erdosMatchingExtremal_eq_choose_of_lt_mul_succ`,
  `Finset.erdosMatchingExtremal_zero_right`, `Finset.erdosMatchingExtremal_zero_left`,
  `Finset.erdosMatchingExtremal_one_left`, `Finset.erdosMatchingExtremal_one_right`,
  `Finset.not_erdosMatchingConjectureAt_two_two_one`,
  `Finset.not_erdosMatchingConjectureAt_zero_zero_zero`.
- `Finset.card_le_choose_sub_choose_of_two_mul_cube_le`,
  `Finset.erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le`,
  `Finset.erdosMatchingConjectureAt_of_two_mul_cube_le`,
  `Finset.exists_counterexample_frankl_kupavskii_typo`,
  `Finset.exists_nontrivial_setMatching_witnesses`.
-/


open scoped Nat

namespace Finset

section SetMatching

/-- A subcollection `M ⊆ ℱ` is a set matching in `ℱ` if its members are pairwise disjoint. -/
def IsSetMatching {α : Type*} (M ℱ : Finset (Finset α)) : Prop :=
  M ⊆ ℱ ∧ (M : Set (Finset α)).PairwiseDisjoint id

/-- Definitional unfolding of `IsSetMatching`. -/
theorem isSetMatching_def {α : Type*} (M ℱ : Finset (Finset α)) :
    IsSetMatching M ℱ ↔ M ⊆ ℱ ∧ (M : Set (Finset α)).PairwiseDisjoint id := Iff.rfl

/-- Characterization of `IsSetMatching M ℱ` in terms of subset inclusion and pairwise disjointness
of distinct elements. -/
theorem isSetMatching_iff {α : Type*} {M ℱ : Finset (Finset α)} :
    IsSetMatching M ℱ ↔ M ⊆ ℱ ∧ ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B := by
  simp only [isSetMatching_def, Set.PairwiseDisjoint, Set.Pairwise, Finset.mem_coe]
  rfl

/-- The empty family is a set matching in every family `ℱ`. -/
@[simp]
theorem isSetMatching_empty_left {α : Type*} (ℱ : Finset (Finset α)) :
    IsSetMatching ∅ ℱ := by
  rw [isSetMatching_def, Finset.coe_empty]
  exact ⟨Finset.empty_subset ℱ, Set.pairwiseDisjoint_empty⟩

/-- A singleton `{A}` is a set matching in `ℱ` if and only if `A ∈ ℱ`. -/
@[simp]
theorem isSetMatching_singleton_iff {α : Type*} {A : Finset α} {ℱ : Finset (Finset α)} :
    IsSetMatching {A} ℱ ↔ A ∈ ℱ := by
  simp [isSetMatching_def, Set.pairwiseDisjoint_singleton]

/-- Monotonicity of `IsSetMatching` in the ambient family `ℱ`. -/
theorem IsSetMatching.mono_right {α : Type*} {M ℱ 𝒢 : Finset (Finset α)}
    (hM : IsSetMatching M ℱ) (hℱ𝒢 : ℱ ⊆ 𝒢) : IsSetMatching M 𝒢 :=
  ⟨hM.1.trans hℱ𝒢, hM.2⟩

/-- Any subcollection of a set matching is a set matching. -/
theorem IsSetMatching.subset {α : Type*} {M' M ℱ : Finset (Finset α)}
    (hM : IsSetMatching M ℱ) (hM' : M' ⊆ M) : IsSetMatching M' ℱ :=
  ⟨hM'.trans hM.1, hM.2.subset hM'⟩

/-- The matching number `ν(ℱ)` of a finite set family `ℱ`: the maximum cardinality of a
pairwise-disjoint subcollection `M ⊆ ℱ`. -/
noncomputable def setMatchingNum {α : Type*} (ℱ : Finset (Finset α)) : ℕ := by
  classical
  exact (ℱ.powerset.filter (fun M : Finset (Finset α) ↦
    (M : Set (Finset α)).PairwiseDisjoint id)).sup Finset.card

/-- Definitional unfolding of `setMatchingNum`. -/
theorem setMatchingNum_def {α : Type*}
    [DecidablePred fun M : Finset (Finset α) ↦ (M : Set (Finset α)).PairwiseDisjoint id]
    (ℱ : Finset (Finset α)) :
    setMatchingNum ℱ =
      (ℱ.powerset.filter (fun M : Finset (Finset α) ↦
        (M : Set (Finset α)).PairwiseDisjoint id)).sup Finset.card := by
  classical
  unfold setMatchingNum
  congr

/-- Every set matching `M` in `ℱ` has cardinality at most `setMatchingNum ℱ`. -/
theorem le_setMatchingNum_of_isSetMatching {α : Type*} {M ℱ : Finset (Finset α)}
    (hM : IsSetMatching M ℱ) : #M ≤ setMatchingNum ℱ := by
  classical
  rw [setMatchingNum_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM.1, hM.2⟩)

/-- Characterization of `setMatchingNum ℱ ≤ s`: every pairwise-disjoint subcollection of `ℱ` has
cardinality at most `s`. -/
theorem setMatchingNum_le_iff {α : Type*} {ℱ : Finset (Finset α)} {s : ℕ} :
    setMatchingNum ℱ ≤ s ↔ ∀ M : Finset (Finset α), IsSetMatching M ℱ → #M ≤ s := by
  classical
  refine ⟨fun h M hM ↦ (le_setMatchingNum_of_isSetMatching hM).trans h, fun h ↦ ?_⟩
  rw [setMatchingNum_def]
  refine Finset.sup_le fun M hM ↦ h M ?_
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact hM

/-- There exists a set matching `M ⊆ ℱ` attaining `#M = setMatchingNum ℱ`. -/
theorem exists_isSetMatching_card_eq_setMatchingNum {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ M, IsSetMatching M ℱ ∧ #M = setMatchingNum ℱ := by
  classical
  have hne : (ℱ.powerset.filter
      (fun M : Finset (Finset α) ↦ (M : Set (Finset α)).PairwiseDisjoint id)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by
      rw [Finset.coe_empty]
      exact Set.pairwiseDisjoint_empty⟩⟩
  obtain ⟨M, hM, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hM
  exact ⟨M, hM, hmax.symm⟩

/-- The matching number of the empty family is `0`. -/
@[simp]
theorem setMatchingNum_empty {α : Type*} : setMatchingNum (∅ : Finset (Finset α)) = 0 := by
  refine le_antisymm ?_ (Nat.zero_le _)
  rw [setMatchingNum_le_iff]
  intro M hM
  rw [Finset.subset_empty.mp hM.1, Finset.card_empty]

/-- The matching number of `ℱ` is `0` if and only if `ℱ = ∅`. -/
@[simp]
theorem setMatchingNum_eq_zero_iff {α : Type*} {ℱ : Finset (Finset α)} :
    setMatchingNum ℱ = 0 ↔ ℱ = ∅ := by
  refine ⟨fun h ↦ Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ ?_, ?_⟩
  · have h1 := le_setMatchingNum_of_isSetMatching (isSetMatching_singleton_iff.mpr hA)
    rw [Finset.card_singleton, h] at h1
    omega
  · rintro rfl
    exact setMatchingNum_empty

/-- Assuming `∅ ∉ ℱ`, `setMatchingNum ℱ ≤ 1` if and only if `(ℱ : Set (Finset α)).Intersecting`. -/
theorem setMatchingNum_le_one_iff_intersecting {α : Type*} [DecidableEq α] {ℱ : Finset (Finset α)}
    (h0 : ∅ ∉ ℱ) :
    setMatchingNum ℱ ≤ 1 ↔ (ℱ : Set (Finset α)).Intersecting := by
  rw [setMatchingNum_le_iff]
  refine ⟨fun h A hA B hB hdisj ↦ ?_, fun hint M hM ↦ ?_⟩
  · by_cases hAB : A = B
    · subst hAB
      rw [disjoint_self, Finset.bot_eq_empty] at hdisj
      exact h0 (hdisj ▸ hA)
    · have hM : IsSetMatching {A, B} ℱ := by
        rw [isSetMatching_iff]
        refine ⟨Finset.insert_subset hA (Finset.singleton_subset_iff.mpr hB), ?_⟩
        intro X hX Y hY hXY
        rcases Finset.mem_insert.mp hX with rfl | hX
        · rcases Finset.mem_insert.mp hY with rfl | hY
          · exact (hXY rfl).elim
          · rw [Finset.mem_singleton.mp hY]
            exact hdisj
        · obtain rfl := Finset.mem_singleton.mp hX
          rcases Finset.mem_insert.mp hY with rfl | hY
          · exact hdisj.symm
          · obtain rfl := Finset.mem_singleton.mp hY
            exact (hXY rfl).elim
      have hle := h {A, B} hM
      rw [Finset.card_pair hAB] at hle
      omega
  · by_contra hgt
    have h1 : 1 < #M := by omega
    obtain ⟨A, hAM, B, hBM, hAB⟩ := Finset.one_lt_card.mp h1
    exact hint (hM.1 hAM) (hM.1 hBM) (hM.2 hAM hBM hAB)

/-- For a `k`-uniform family `ℱ` with `1 ≤ k`, `setMatchingNum ℱ ≤ 1` is equivalent to
`(ℱ : Set (Finset α)).Intersecting`. -/
theorem setMatchingNum_le_one_iff_intersecting_of_sized {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} {k : ℕ} (hk : 1 ≤ k) (hsz : (ℱ : Set (Finset α)).Sized k) :
    setMatchingNum ℱ ≤ 1 ↔ (ℱ : Set (Finset α)).Intersecting := by
  apply setMatchingNum_le_one_iff_intersecting
  intro h0
  have := hsz h0
  rw [Finset.card_empty] at this
  omega

/-- Monotonicity of `setMatchingNum` with respect to subset inclusion. -/
theorem setMatchingNum_mono {α : Type*} {ℱ 𝒢 : Finset (Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    setMatchingNum ℱ ≤ setMatchingNum 𝒢 := by
  rw [setMatchingNum_le_iff]
  intro M hM
  exact le_setMatchingNum_of_isSetMatching (hM.mono_right hℱ𝒢)

/-- Any family `ℱ` contains a set matching `M` of cardinality `setMatchingNum ℱ` that meets every
nonempty member of `ℱ`. -/
theorem exists_maximal_isSetMatching {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ M, IsSetMatching M ℱ ∧ #M = setMatchingNum ℱ ∧
      ∀ A ∈ ℱ, A ≠ ∅ → ∃ B ∈ M, ¬ Disjoint A B := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  refine ⟨M, hM, hcard, fun A hA hAne ↦ ?_⟩
  by_contra hdisj
  push Not at hdisj
  have hAM : A ∉ M := fun hmem ↦ by
    have := disjoint_self.mp (hdisj A hmem)
    exact hAne this
  have hM' : IsSetMatching (insert A M) ℱ := by
    rw [isSetMatching_def]
    refine ⟨Finset.insert_subset hA hM.1, ?_⟩
    rw [Finset.coe_insert]
    exact hM.2.insert fun B hB _ ↦ hdisj B hB
  have hle := le_setMatchingNum_of_isSetMatching hM'
  rw [Finset.card_insert_of_notMem hAM, hcard] at hle
  omega

/-- Equivalence invariance of `setMatchingNum` under mapping each member by an equivalence
`e : α ≃ β`. -/
theorem setMatchingNum_image_equiv {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    setMatchingNum (ℱ.image (Finset.map e.toEmbedding)) = setMatchingNum ℱ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [setMatchingNum_le_iff]
    intro M hM
    let N : Finset (Finset α) := M.image (Finset.map e.symm.toEmbedding)
    have hN : IsSetMatching N ℱ := by
      rw [isSetMatching_iff]
      refine ⟨?_, ?_⟩
      · intro A hA
        rw [Finset.mem_image] at hA
        obtain ⟨B, hBM, rfl⟩ := hA
        obtain ⟨A', hA'ℱ, hmap⟩ := Finset.mem_image.mp (hM.1 hBM)
        have hEq : B.map e.symm.toEmbedding = A' := by
          rw [← hmap, Finset.map_map]
          simp
        exact hEq ▸ hA'ℱ
      · intro A hA B hB hAB
        rw [Finset.mem_image] at hA hB
        obtain ⟨A', hA'M, rfl⟩ := hA
        obtain ⟨B', hB'M, rfl⟩ := hB
        have hne : A' ≠ B' := fun h ↦ hAB (congrArg (Finset.map e.symm.toEmbedding) h)
        exact (Finset.disjoint_map e.symm.toEmbedding).mpr (hM.2 hA'M hB'M hne)
    calc #M = #N := by
          rw [Finset.card_image_of_injective _ (Finset.map_injective e.symm.toEmbedding)]
      _ ≤ setMatchingNum ℱ := le_setMatchingNum_of_isSetMatching hN
  · rw [setMatchingNum_le_iff]
    intro M hM
    let N : Finset (Finset β) := M.image (Finset.map e.toEmbedding)
    have hN : IsSetMatching N (ℱ.image (Finset.map e.toEmbedding)) := by
      rw [isSetMatching_iff]
      refine ⟨Finset.image_subset_image hM.1, ?_⟩
      intro A hA B hB hAB
      rw [Finset.mem_image] at hA hB
      obtain ⟨A', hA'M, rfl⟩ := hA
      obtain ⟨B', hB'M, rfl⟩ := hB
      have hne : A' ≠ B' := fun h ↦ hAB (congrArg (Finset.map e.toEmbedding) h)
      exact (Finset.disjoint_map e.toEmbedding).mpr (hM.2 hA'M hB'M hne)
    calc #M = #N := by
          rw [Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      _ ≤ setMatchingNum (ℱ.image (Finset.map e.toEmbedding)) :=
          le_setMatchingNum_of_isSetMatching hN

end SetMatching

section ExtremalAndCanonicalFamilies

/-- Cardinality of the initial segment `{i : Fin n | i.val < m}` equals `min n m`. -/
private lemma card_filter_val_lt (n m : ℕ) :
    #(Finset.univ.filter (fun i : Fin n ↦ i.val < m)) = min n m := by
  have him : (Finset.univ.filter (fun i : Fin n ↦ i.val < m)).image Fin.val =
      Finset.range (min n m) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range, lt_min_iff]
    exact ⟨fun ⟨i, him, hx⟩ ↦ hx ▸ ⟨i.isLt, him⟩, fun ⟨hxn, hxm⟩ ↦ ⟨⟨x, hxn⟩, hxm, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, him, Finset.card_range]

/-- The Erdős matching extremal function `m(n, k, s)`: the maximum cardinality of a `k`-uniform
family `ℱ ⊆ Finset (Fin n)` with matching number `setMatchingNum ℱ ≤ s`. -/
noncomputable def erdosMatchingExtremal (n k s : ℕ) : ℕ := by
  classical
  exact (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter
    (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ ≤ s)).sup Finset.card

/-- Definitional unfolding of `erdosMatchingExtremal`. -/
theorem erdosMatchingExtremal_def (n k s : ℕ) [DecidablePred fun ℱ : Finset (Finset (Fin n)) ↦
    setMatchingNum ℱ ≤ s] :
    erdosMatchingExtremal n k s =
      (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter
        (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ ≤ s)).sup Finset.card := by
  unfold erdosMatchingExtremal
  congr

/-- Any `k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s` has cardinality at most
`erdosMatchingExtremal n k s`. -/
theorem card_le_erdosMatchingExtremal_fin {n k s : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k) (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ erdosMatchingExtremal n k s := by
  classical
  rw [erdosMatchingExtremal_def]
  refine Finset.le_sup (f := Finset.card) ?_
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun A hA ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hsz hA⟩, hm⟩

/-- Any `k`-uniform family `ℱ` on an arbitrary finite type `α` of cardinality `n` with
`setMatchingNum ℱ ≤ s` has cardinality at most `erdosMatchingExtremal n k s`. -/
theorem card_le_erdosMatchingExtremal {α : Type*} [Fintype α] {n k s : ℕ}
    (hn : Fintype.card α = n) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ erdosMatchingExtremal n k s := by
  classical
  let e : α ≃ Fin n := Fintype.equivFinOfCardEq hn
  let 𝒢 : Finset (Finset (Fin n)) := ℱ.image (Finset.map e.toEmbedding)
  have hsz𝒢 : (𝒢 : Set (Finset (Fin n))).Sized k := by
    intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    rw [Finset.card_map]
    exact hsz hA
  have hm𝒢 : setMatchingNum 𝒢 ≤ s := by
    rwa [setMatchingNum_image_equiv]
  calc #ℱ = #𝒢 := by
        rw [Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
    _ ≤ erdosMatchingExtremal n k s := card_le_erdosMatchingExtremal_fin hsz𝒢 hm𝒢

/-- There exists a `k`-uniform family `ℱ` on `Fin n` with `setMatchingNum ℱ ≤ s` attaining
`#ℱ = erdosMatchingExtremal n k s`. -/
theorem exists_eq_erdosMatchingExtremal (n k s : ℕ) :
    ∃ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k ∧
      setMatchingNum ℱ ≤ s ∧
      #ℱ = erdosMatchingExtremal n k s := by
  classical
  have hne : (((Finset.univ : Finset (Fin n)).powersetCard k).powerset.filter
      (fun ℱ : Finset (Finset (Fin n)) ↦ setMatchingNum ℱ ≤ s)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  obtain ⟨ℱ, hℱ, hmax⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hℱ
  refine ⟨ℱ, fun A hA ↦ (Finset.mem_powersetCard.mp (hℱ.1 hA)).2, hℱ.2, hmax.symm⟩

/-- The extremal matching number `erdosMatchingExtremal n k s` is at most `n.choose k`. -/
theorem erdosMatchingExtremal_le_choose (n k s : ℕ) :
    erdosMatchingExtremal n k s ≤ n.choose k := by
  obtain ⟨ℱ, hsz, _, hcard⟩ := exists_eq_erdosMatchingExtremal n k s
  rw [← hcard]
  have hsub : ℱ ⊆ (Finset.univ : Finset (Fin n)).powersetCard k := fun A hA ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, hsz hA⟩
  calc #ℱ ≤ #((Finset.univ : Finset (Fin n)).powersetCard k) := Finset.card_le_card hsub
    _ = n.choose k := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of `erdosMatchingExtremal n k s` in `s`. -/
theorem erdosMatchingExtremal_mono_right {n k s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    erdosMatchingExtremal n k s₁ ≤ erdosMatchingExtremal n k s₂ := by
  obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k s₁
  rw [← hcard]
  exact card_le_erdosMatchingExtremal_fin hsz (hm.trans hs)

/-- The canonical `k`-uniform star/hitting family on `Fin n` with hitting set `{0, ..., s - 1}`:
all `k`-subsets of `Fin n` intersecting `{i : Fin n | i.val < s}`. -/
def finMatchingStar (n k s : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun F ↦ ∃ i : Fin n, i.val < s ∧ i ∈ F)

/-- Definitional unfolding of `finMatchingStar`. -/
theorem finMatchingStar_def (n k s : ℕ) :
    finMatchingStar n k s =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun F ↦ ∃ i : Fin n, i.val < s ∧ i ∈ F) := rfl

/-- Membership characterization for `finMatchingStar n k s`. -/
@[simp, grind =]
theorem mem_finMatchingStar {n k s : ℕ} {F : Finset (Fin n)} :
    F ∈ finMatchingStar n k s ↔ #F = k ∧ ∃ i : Fin n, i.val < s ∧ i ∈ F := by
  simp [finMatchingStar_def]

/-- Every member of `finMatchingStar n k s` has cardinality `k`. -/
theorem sized_finMatchingStar (n k s : ℕ) :
    (finMatchingStar n k s : Set (Finset (Fin n))).Sized k :=
  fun _F hF ↦ (mem_finMatchingStar.mp hF).1

/-- The matching number of `finMatchingStar n k s` is at most `s`. -/
theorem setMatchingNum_finMatchingStar_le (n k s : ℕ) :
    setMatchingNum (finMatchingStar n k s) ≤ s := by
  rw [setMatchingNum_le_iff]
  intro M hM
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < s)
  have hS_le : #S ≤ s := by
    have hsub : S.image Fin.val ⊆ Finset.range s := by
      intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨i, hiS, rfl⟩ := hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hiS).2
    calc #S = #(S.image Fin.val) := (Finset.card_image_of_injective _ Fin.val_injective).symm
      _ ≤ #(Finset.range s) := Finset.card_le_card hsub
      _ = s := Finset.card_range s
  have hle_sum : #M ≤ ∑ F ∈ M, #(F ∩ S) := by
    calc #M = ∑ _F ∈ M, 1 := by simp
      _ ≤ ∑ F ∈ M, #(F ∩ S) := by
          refine Finset.sum_le_sum fun F hFM ↦ ?_
          obtain ⟨_, i, his, hiF⟩ := mem_finMatchingStar.mp (hM.1 hFM)
          exact Finset.card_pos.mpr ⟨i, Finset.mem_inter.mpr ⟨hiF,
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, his⟩⟩⟩
  have hdisj : (M : Set (Finset (Fin n))).PairwiseDisjoint (fun F ↦ F ∩ S) :=
    fun F hF G hG hFG ↦ (hM.2 hF hG hFG).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_eq : ∑ F ∈ M, #(F ∩ S) = #(M.biUnion (fun F ↦ F ∩ S)) :=
    (Finset.card_biUnion hdisj).symm
  have hsub_S : M.biUnion (fun F ↦ F ∩ S) ⊆ S := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨F, _, hiFS⟩ := hi
    exact (Finset.mem_inter.mp hiFS).2
  calc #M ≤ ∑ F ∈ M, #(F ∩ S) := hle_sum
    _ = #(M.biUnion (fun F ↦ F ∩ S)) := hsum_eq
    _ ≤ #S := Finset.card_le_card hsub_S
    _ ≤ s := hS_le

/-- Exact cardinality of `finMatchingStar n k s`: `n.choose k - (n - s).choose k`. -/
theorem card_finMatchingStar (n k s : ℕ) :
    #(finMatchingStar n k s) = n.choose k - (n - s).choose k := by
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  let comp : Finset (Finset (Fin n)) := U.filter (fun F ↦ ∀ i ∈ F, s ≤ i.val)
  have hdisj : Disjoint (finMatchingStar n k s) comp := by
    rw [Finset.disjoint_left]
    intro F hF1 hF2
    obtain ⟨_, i, his, hiF⟩ := mem_finMatchingStar.mp hF1
    have hle := (Finset.mem_filter.mp hF2).2 i hiF
    omega
  have hunion : finMatchingStar n k s ∪ comp = U := by
    ext F
    simp only [Finset.mem_union, finMatchingStar_def, Finset.mem_filter, comp, U]
    constructor
    · rintro (⟨hFU, _⟩ | ⟨hFU, _⟩) <;> exact hFU
    · intro hFU
      by_cases h : ∃ i : Fin n, i.val < s ∧ i ∈ F
      · exact Or.inl ⟨hFU, h⟩
      · refine Or.inr ⟨hFU, fun i hiF ↦ ?_⟩
        push Not at h
        by_contra hlt
        exact h i (by omega) hiF
  have hU : #U = n.choose k := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hcomp : #comp = (n - s).choose k := by
    let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val)
    have hcomp_eq : comp = T.powersetCard k := by
      ext F
      simp only [comp, U, T, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_iff,
        Finset.mem_univ, true_and]
      tauto
    have hT : #T = n - s := by
      have hcard_lt := card_filter_val_lt n s
      have hdisjT : Disjoint (Finset.univ.filter (fun i : Fin n ↦ i.val < s)) T := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        have h1 := (Finset.mem_filter.mp hi1).2
        have h2 := (Finset.mem_filter.mp hi2).2
        omega
      have hunionT : Finset.univ.filter (fun i : Fin n ↦ i.val < s) ∪ T = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, T, iff_true]
        exact lt_or_ge i.val s
      have hsum := Finset.card_union_of_disjoint hdisjT
      rw [hunionT, Finset.card_univ, Fintype.card_fin, hcard_lt] at hsum
      omega
    rw [hcomp_eq, Finset.card_powersetCard, hT]
  have hle_choose : (n - s).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n s)
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, hU, hcomp] at hsum
  omega

/-- Lower bound from the star/hitting family:
`n.choose k - (n - s).choose k ≤ erdosMatchingExtremal n k s`. -/
theorem choose_sub_choose_le_erdosMatchingExtremal (n k s : ℕ) :
    n.choose k - (n - s).choose k ≤ erdosMatchingExtremal n k s := by
  rw [← card_finMatchingStar n k s]
  exact card_le_erdosMatchingExtremal_fin (sized_finMatchingStar n k s)
    (setMatchingNum_finMatchingStar_le n k s)

/-- The canonical `k`-uniform clique family on `Fin n`: all `k`-subsets contained in the initial
segment `{i : Fin n | i.val < k * (s + 1) - 1}`. -/
def finMatchingClique (n k s : ℕ) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard k).filter
    (fun F ↦ ∀ i ∈ F, i.val < k * (s + 1) - 1)

/-- Definitional unfolding of `finMatchingClique`. -/
theorem finMatchingClique_def (n k s : ℕ) :
    finMatchingClique n k s =
      ((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun F ↦ ∀ i ∈ F, i.val < k * (s + 1) - 1) := rfl

/-- Membership characterization for `finMatchingClique n k s`. -/
@[simp, grind =]
theorem mem_finMatchingClique {n k s : ℕ} {F : Finset (Fin n)} :
    F ∈ finMatchingClique n k s ↔ #F = k ∧ ∀ i ∈ F, i.val < k * (s + 1) - 1 := by
  simp [finMatchingClique_def]

/-- Every member of `finMatchingClique n k s` has cardinality `k`. -/
theorem sized_finMatchingClique (n k s : ℕ) :
    (finMatchingClique n k s : Set (Finset (Fin n))).Sized k :=
  fun _F hF ↦ (mem_finMatchingClique.mp hF).1

/-- For `1 ≤ k`, the matching number of `finMatchingClique n k s` is at most `s`. -/
theorem setMatchingNum_finMatchingClique_le (n k s : ℕ) (hk : 1 ≤ k) :
    setMatchingNum (finMatchingClique n k s) ≤ s := by
  rw [setMatchingNum_le_iff]
  intro M hM
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1)
  have hsub : M.biUnion id ⊆ T := by
    intro i hi
    rw [Finset.mem_biUnion] at hi
    obtain ⟨F, hFM, hiF⟩ := hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      (mem_finMatchingClique.mp (hM.1 hFM)).2 i hiF⟩
  have hcard_union : #(M.biUnion id) = #M * k := by
    rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
    calc ∑ A ∈ M, #A = ∑ _A ∈ M, k :=
          Finset.sum_congr rfl fun A hA ↦ (mem_finMatchingClique.mp (hM.1 hA)).1
      _ = #M * k := by simp
  have hT : #T ≤ k * (s + 1) - 1 := by
    rw [show T = Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1) from rfl,
      card_filter_val_lt]
    exact min_le_right _ _
  have hle : #M * k ≤ k * (s + 1) - 1 := by
    calc #M * k = #(M.biUnion id) := hcard_union.symm
      _ ≤ #T := Finset.card_le_card hsub
      _ ≤ k * (s + 1) - 1 := hT
  have hpos : 1 ≤ k * (s + 1) := Nat.mul_pos hk (Nat.succ_pos s)
  by_contra hgt
  have hs1 : s + 1 ≤ #M := by omega
  have hmul : k * (s + 1) ≤ #M * k := by
    calc k * (s + 1) = (s + 1) * k := Nat.mul_comm _ _
      _ ≤ #M * k := Nat.mul_le_mul_right k hs1
  omega

/-- Whenever `k * (s + 1) - 1 ≤ n`, the clique family `finMatchingClique n k s` has cardinality
`(k * (s + 1) - 1).choose k`. -/
theorem card_finMatchingClique (n k s : ℕ) (h : k * (s + 1) - 1 ≤ n) :
    #(finMatchingClique n k s) = (k * (s + 1) - 1).choose k := by
  let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1)
  have hcl : finMatchingClique n k s = T.powersetCard k := by
    ext F
    simp only [finMatchingClique_def, T, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_iff, Finset.mem_univ, true_and]
    tauto
  have hT : #T = k * (s + 1) - 1 := by
    rw [show T = Finset.univ.filter (fun i : Fin n ↦ i.val < k * (s + 1) - 1) from rfl,
      card_filter_val_lt, min_eq_right h]
  rw [hcl, Finset.card_powersetCard, hT]

/-- Lower bound from the clique family: whenever `1 ≤ k` and `k * (s + 1) - 1 ≤ n`,
`(k * (s + 1) - 1).choose k ≤ erdosMatchingExtremal n k s`. -/
theorem choose_clique_le_erdosMatchingExtremal {n k s : ℕ} (hk : 1 ≤ k)
    (h : k * (s + 1) - 1 ≤ n) :
    (k * (s + 1) - 1).choose k ≤ erdosMatchingExtremal n k s := by
  rw [← card_finMatchingClique n k s h]
  exact card_le_erdosMatchingExtremal_fin (sized_finMatchingClique n k s)
    (setMatchingNum_finMatchingClique_le n k s hk)

/-- Combined lower bound for the Erdős matching extremal function: whenever `1 ≤ k` and
`k * (s + 1) ≤ n`, `max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) ≤
erdosMatchingExtremal n k s`. -/
theorem max_choose_le_erdosMatchingExtremal {n k s : ℕ} (hk : 1 ≤ k)
    (hn : k * (s + 1) ≤ n) :
    max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) ≤
      erdosMatchingExtremal n k s :=
  max_le (choose_sub_choose_le_erdosMatchingExtremal n k s)
    (choose_clique_le_erdosMatchingExtremal hk (Nat.sub_le _ 1 |>.trans hn))

end ExtremalAndCanonicalFamilies

section Conjecture

/-- The pointwise Erdős Matching Conjecture at `(n, k, s)`:
`erdosMatchingExtremal n k s = max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)`. -/
def ErdosMatchingConjectureAt (n k s : ℕ) : Prop :=
  erdosMatchingExtremal n k s =
    max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)

/-- Definitional unfolding of `ErdosMatchingConjectureAt`. -/
theorem erdosMatchingConjectureAt_def (n k s : ℕ) :
    ErdosMatchingConjectureAt n k s ↔
      erdosMatchingExtremal n k s =
        max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) := Iff.rfl

/-- Characterization of `ErdosMatchingConjectureAt n k s` when `1 ≤ k` and `k * (s + 1) ≤ n` as
the upper bound matching the canonical lower bound. -/
theorem erdosMatchingConjectureAt_iff {n k s : ℕ} (hk : 1 ≤ k) (hn : k * (s + 1) ≤ n) :
    ErdosMatchingConjectureAt n k s ↔
      erdosMatchingExtremal n k s ≤
        max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) :=
  ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (max_choose_le_erdosMatchingExtremal hk hn)⟩

/-- The **Erdős Matching Conjecture** (1965): for all `1 ≤ k`, `1 ≤ s`, and `k * (s + 1) ≤ n`,
the maximum cardinality of a `k`-uniform family on `n` elements with no `s + 1` pairwise disjoint
sets equals `max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k)`. -/
def ErdosMatchingConjecture : Prop :=
  ∀ ⦃n k s : ℕ⦄, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → ErdosMatchingConjectureAt n k s

/-- Definitional unfolding of `ErdosMatchingConjecture`. -/
theorem erdosMatchingConjecture_def :
    ErdosMatchingConjecture ↔
      ∀ ⦃n k s : ℕ⦄, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n → ErdosMatchingConjectureAt n k s :=
  Iff.rfl

/-- Characterization of `ErdosMatchingConjecture` as the universal upper bound across all
`1 ≤ k`, `1 ≤ s`, and `k * (s + 1) ≤ n`. -/
theorem erdosMatchingConjecture_iff :
    ErdosMatchingConjecture ↔
      ∀ ⦃n k s : ℕ⦄, 1 ≤ k → 1 ≤ s → k * (s + 1) ≤ n →
        erdosMatchingExtremal n k s ≤
          max (n.choose k - (n - s).choose k) ((k * (s + 1) - 1).choose k) := by
  refine ⟨fun h n k s hk hs hn ↦ (erdosMatchingConjectureAt_iff hk hn).mp (h hk hs hn), ?_⟩
  intro h n k s hk hs hn
  exact (erdosMatchingConjectureAt_iff hk hn).mpr (h hk hs hn)

end Conjecture

section BoundaryEvaluations

/-- When `n < k * (s + 1)`, every `k`-uniform family on `Fin n` automatically has matching number
at most `s`, so `erdosMatchingExtremal n k s = n.choose k`. -/
theorem erdosMatchingExtremal_eq_choose_of_lt_mul_succ {n k s : ℕ} (hn : n < k * (s + 1)) :
    erdosMatchingExtremal n k s = n.choose k := by
  refine le_antisymm (erdosMatchingExtremal_le_choose n k s) ?_
  let U : Finset (Finset (Fin n)) := Finset.univ.powersetCard k
  have hm : setMatchingNum U ≤ s := by
    rw [setMatchingNum_le_iff]
    intro M hM
    have hcard_union : #(M.biUnion id) = #M * k := by
      rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
      calc ∑ A ∈ M, #A = ∑ _A ∈ M, k :=
            Finset.sum_congr rfl fun A hA ↦ (Finset.mem_powersetCard.mp (hM.1 hA)).2
        _ = #M * k := by simp
    have hle : #M * k ≤ n := by
      calc #M * k = #(M.biUnion id) := hcard_union.symm
        _ ≤ #(Finset.univ : Finset (Fin n)) := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    by_contra hgt
    have hs1 : s + 1 ≤ #M := by omega
    have hmul : k * (s + 1) ≤ #M * k := by
      calc k * (s + 1) = (s + 1) * k := Nat.mul_comm _ _
        _ ≤ #M * k := Nat.mul_le_mul_right k hs1
    omega
  have hU := card_le_erdosMatchingExtremal_fin (Set.sized_powersetCard Finset.univ k) hm
  simpa [U] using hU

/-- At `s = 0`, no nonempty family has matching number `0`, so `erdosMatchingExtremal n k 0 = 0`. -/
@[simp]
theorem erdosMatchingExtremal_zero_right (n k : ℕ) :
    erdosMatchingExtremal n k 0 = 0 := by
  obtain ⟨ℱ, _, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k 0
  rw [← hcard]
  have h0 : setMatchingNum ℱ = 0 := Nat.le_zero.mp hm
  rw [setMatchingNum_eq_zero_iff] at h0
  rw [h0, Finset.card_empty]

/-- At `k = 0` and `1 ≤ s`, `{∅}` is the unique nonempty `0`-uniform family, giving
`erdosMatchingExtremal n 0 s = 1`. -/
theorem erdosMatchingExtremal_zero_left (n : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    erdosMatchingExtremal n 0 s = 1 := by
  refine le_antisymm ?_ ?_
  · calc erdosMatchingExtremal n 0 s ≤ n.choose 0 := erdosMatchingExtremal_le_choose n 0 s
      _ = 1 := Nat.choose_zero_right n
  · let ℱ : Finset (Finset (Fin n)) := {∅}
    have hsz : (ℱ : Set (Finset (Fin n))).Sized 0 := by
      intro A hA
      rw [Finset.mem_coe, Finset.mem_singleton] at hA
      rw [hA, Finset.card_empty]
    have hm : setMatchingNum ℱ ≤ s := by
      rw [setMatchingNum_le_iff]
      intro M hM
      calc #M ≤ #ℱ := Finset.card_le_card hM.1
        _ = 1 := Finset.card_singleton _
        _ ≤ s := hs
    simpa [ℱ] using card_le_erdosMatchingExtremal_fin hsz hm

/-- At `k = 1`, singletons are pairwise disjoint whenever distinct, so
`erdosMatchingExtremal n 1 s = min n s`. -/
theorem erdosMatchingExtremal_one_left (n s : ℕ) :
    erdosMatchingExtremal n 1 s = min n s := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n 1 s
    rw [← hcard]
    refine le_min ?_ ?_
    · calc #ℱ = erdosMatchingExtremal n 1 s := hcard
        _ ≤ n.choose 1 := erdosMatchingExtremal_le_choose n 1 s
        _ = n := Nat.choose_one_right n
    · have hM : IsSetMatching ℱ ℱ := by
        rw [isSetMatching_iff]
        refine ⟨Subset.rfl, fun A hA B hB hne ↦ ?_⟩
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hsz hA)
        obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hsz hB)
        rw [Finset.disjoint_singleton]
        intro hab
        exact hne (by rw [hab])
      exact (le_setMatchingNum_of_isSetMatching hM).trans hm
  · let T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < min n s)
    let ℱ : Finset (Finset (Fin n)) := T.image singleton
    have hsz : (ℱ : Set (Finset (Fin n))).Sized 1 := by
      intro A hA
      rw [Finset.mem_coe, Finset.mem_image] at hA
      obtain ⟨i, _, rfl⟩ := hA
      exact Finset.card_singleton i
    have hT : #T = min n s := by
      rw [show T = Finset.univ.filter (fun i : Fin n ↦ i.val < min n s) from rfl,
        card_filter_val_lt, min_eq_right (min_le_left n s)]
    have hℱ : #ℱ = min n s := by
      rw [Finset.card_image_of_injective _ Finset.singleton_injective, hT]
    have hm : setMatchingNum ℱ ≤ s := by
      rw [setMatchingNum_le_iff]
      intro M hM
      calc #M ≤ #ℱ := Finset.card_le_card hM.1
        _ = min n s := hℱ
        _ ≤ s := min_le_right n s
    rw [← hℱ]
    exact card_le_erdosMatchingExtremal_fin hsz hm

/-- At `s = 1` with `1 ≤ k` and `2 * k ≤ n`, Erdős–Ko–Rado evaluates the extremal matching number:
`erdosMatchingExtremal n k 1 = (n - 1).choose (k - 1)` (equivalently
`n.choose k - (n - 1).choose k`). -/
theorem erdosMatchingExtremal_one_right {n k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    erdosMatchingExtremal n k 1 = (n - 1).choose (k - 1) := by
  have hpascal : n.choose k - (n - 1).choose k = (n - 1).choose (k - 1) := by
    have hn : 1 ≤ n := by omega
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_succ_succ', Nat.add_sub_cancel_right]
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k 1
    rw [← hcard]
    have hint : (ℱ : Set (Finset (Fin n))).Intersecting :=
      (setMatchingNum_le_one_iff_intersecting_of_sized hk hsz).mp hm
    have hekr := PaperLib.Finset.card_le_choose_pred_of_sized_intersecting hk
      (by simpa [Fintype.card_fin] using h2k) hsz hint
    simpa [Fintype.card_fin] using hekr
  · rw [← hpascal]
    exact choose_sub_choose_le_erdosMatchingExtremal n k 1

/-- Boundary sharpness for `k * (s + 1) ≤ n`: at `(n, k, s) = (2, 2, 1)`,
`erdosMatchingExtremal 2 2 1 = 1 ≠ 3`. -/
theorem not_erdosMatchingConjectureAt_two_two_one :
    ¬ ErdosMatchingConjectureAt 2 2 1 := by
  rw [erdosMatchingConjectureAt_def, erdosMatchingExtremal_eq_choose_of_lt_mul_succ (by decide)]
  decide

/-- Boundary sharpness for `1 ≤ k` and `1 ≤ s`: at `(n, k, s) = (0, 0, 0)`,
`erdosMatchingExtremal 0 0 0 = 0 ≠ 1`. -/
theorem not_erdosMatchingConjectureAt_zero_zero_zero :
    ¬ ErdosMatchingConjectureAt 0 0 0 := by
  rw [erdosMatchingConjectureAt_def, erdosMatchingExtremal_zero_right]
  decide

end BoundaryEvaluations

section BollobasDaykinErdos

/-- Binomial difference telescoping: for `m ≤ n` and `1 ≤ k`,
`n.choose k - (n - m).choose k = ∑ i ∈ Finset.range m, (n - 1 - i).choose (k - 1)`. -/
private lemma choose_sub_choose_eq_sum_range (n k m : ℕ) (hk : 1 ≤ k) (hm : m ≤ n) :
    n.choose k - (n - m).choose k = ∑ i ∈ Finset.range m, (n - 1 - i).choose (k - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hmn : m ≤ n := Nat.le_of_succ_le hm
    rw [Finset.sum_range_succ, ← ih hmn]
    have hstep : (n - m).choose k = (n - (m + 1)).choose k + (n - 1 - m).choose (k - 1) := by
      have hpos : 1 ≤ n - m := by omega
      obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le' hpos
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hu1 : n - (m + 1) = u := by omega
      have hu2 : n - 1 - m = u := by omega
      rw [hu, hu1, hu2, Nat.add_sub_cancel, Nat.choose_succ_succ', Nat.add_comm]
    have hle : (n - m).choose k ≤ n.choose k := Nat.choose_le_choose k (Nat.sub_le n m)
    omega

/-- Binomial upper ratio: for `b ≤ a`, `(b + 1 - r) ^ r * a.choose r ≤ a ^ r * b.choose r`. -/
private lemma pow_mul_choose_le_pow_mul_choose :
    ∀ (r b a : ℕ), b ≤ a → (b + 1 - r) ^ r * a.choose r ≤ a ^ r * b.choose r
  | 0, _, _, _ => by simp
  | r + 1, 0, _, _ => by simp
  | r + 1, b' + 1, 0, hba => by omega
  | r + 1, b' + 1, a' + 1, hba => by
    rcases lt_or_ge b' r with hbr | hrb
    · have h0 : b' + 1 + 1 - (r + 1) = 0 := by omega
      simp [h0]
    · have hb'a' : b' ≤ a' := by omega
      have ih := pow_mul_choose_le_pow_mul_choose r b' a' hb'a'
      have hbase : b' + 1 + 1 - (r + 1) = b' - r + 1 := by omega
      have hbase' : b' + 1 - r = b' - r + 1 := by omega
      rw [hbase]
      rw [hbase'] at ih
      have habs_a := Nat.add_one_mul_choose_eq a' r
      have habs_b := Nat.add_one_mul_choose_eq b' r
      have hstep1 : (b' - r + 1) ^ (r + 1) * ((a' + 1).choose (r + 1) * (r + 1)) =
          (b' - r + 1) * (a' + 1) * ((b' - r + 1) ^ r * a'.choose r) := by
        rw [pow_succ, ← habs_a]
        ring
      have hmul1 : (b' - r + 1) * (a' + 1) * ((b' - r + 1) ^ r * a'.choose r) ≤
          (b' - r + 1) * (a' + 1) * (a' ^ r * b'.choose r) :=
        Nat.mul_le_mul_left _ ih
      have hcoef : (b' - r + 1) * a' ^ r ≤ (a' + 1) ^ r * (b' + 1) := by
        calc (b' - r + 1) * a' ^ r ≤ (b' + 1) * a' ^ r :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ (b' + 1) * (a' + 1) ^ r :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ a') r)
          _ = (a' + 1) ^ r * (b' + 1) := Nat.mul_comm _ _
      have hmul2 : (b' - r + 1) * (a' + 1) * (a' ^ r * b'.choose r) ≤
          (a' + 1) ^ (r + 1) * ((b' + 1) * b'.choose r) := by
        calc (b' - r + 1) * (a' + 1) * (a' ^ r * b'.choose r)
            = (a' + 1) * ((b' - r + 1) * a' ^ r) * b'.choose r := by ring
          _ ≤ (a' + 1) * ((a' + 1) ^ r * (b' + 1)) * b'.choose r :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcoef)
          _ = (a' + 1) ^ (r + 1) * ((b' + 1) * b'.choose r) := by
              rw [pow_succ']
              ring
      have hall : ((b' - r + 1) ^ (r + 1) * (a' + 1).choose (r + 1)) * (r + 1) ≤
          ((a' + 1) ^ (r + 1) * (b' + 1).choose (r + 1)) * (r + 1) := by
        calc ((b' - r + 1) ^ (r + 1) * (a' + 1).choose (r + 1)) * (r + 1)
            = (b' - r + 1) ^ (r + 1) * ((a' + 1).choose (r + 1) * (r + 1)) :=
              Nat.mul_assoc _ _ _
          _ = (b' - r + 1) * (a' + 1) * ((b' - r + 1) ^ r * a'.choose r) := hstep1
          _ ≤ (a' + 1) ^ (r + 1) * ((b' + 1) * b'.choose r) := hmul1.trans hmul2
          _ = (a' + 1) ^ (r + 1) * ((b' + 1).choose (r + 1) * (r + 1)) := by rw [habs_b]
          _ = ((a' + 1) ^ (r + 1) * (b' + 1).choose (r + 1)) * (r + 1) :=
              (Nat.mul_assoc _ _ _).symm
      exact Nat.le_of_mul_le_mul_right hall (Nat.succ_pos r)

/-- Key binomial threshold comparison for Bollobás–Daykin–Erdős: whenever `2 ≤ k`, `2 ≤ s`, and
`2 * k ^ 3 * s ≤ n`, `k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤ n.choose k - (n - s).choose k`. -/
private lemma sq_mul_sq_mul_choose_sub_two_le {n k s : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s)
    (hn : 2 * k ^ 3 * s ≤ n) :
    k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤ n.choose k - (n - s).choose k := by
  have hk3 : 8 ≤ k ^ 3 := Nat.pow_le_pow_left hk 3
  have hn16 : 16 * s ≤ n := by
    calc 16 * s ≤ (2 * k ^ 3) * s := Nat.mul_le_mul_right s (by omega)
      _ = 2 * k ^ 3 * s := rfl
      _ ≤ n := hn
  have hsn : s ≤ n := by omega
  have hsum_ge : s * (n - s).choose (k - 1) ≤ n.choose k - (n - s).choose k := by
    rw [choose_sub_choose_eq_sum_range n k s (by omega) hsn]
    calc s * (n - s).choose (k - 1)
        = ∑ _i ∈ Finset.range s, (n - s).choose (k - 1) := by simp
      _ ≤ ∑ i ∈ Finset.range s, (n - 1 - i).choose (k - 1) := by
          refine Finset.sum_le_sum fun i hi ↦ Nat.choose_le_choose (k - 1) ?_
          have his : i < s := Finset.mem_range.mp hi
          omega
  suffices hmain : k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) ≤
      s * (n - s).choose (k - 1) from hmain.trans hsum_ge
  have hk_le : k * s ≤ k ^ 3 * s :=
    Nat.mul_le_mul_right s (Nat.le_self_pow (by decide) k)
  have hs_le : s ≤ k ^ 3 * s := by
    calc s = 1 * s := (Nat.one_mul s).symm
      _ ≤ k ^ 3 * s := Nat.mul_le_mul_right s (by omega)
  have hk_le1 : k ≤ k * s := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * s := Nat.mul_le_mul_left k (by omega)
  have hks_le_n : k + s ≤ n := by
    calc k + s ≤ k * s + s := Nat.add_le_add_right hk_le1 s
      _ ≤ k ^ 3 * s + k ^ 3 * s := Nat.add_le_add hk_le hs_le
      _ = 2 * k ^ 3 * s := by ring
      _ ≤ n := hn
  have habs_ns : (n - s - (k - 2)) * (n - s).choose (k - 2) =
      (k - 1) * (n - s).choose (k - 1) := by
    obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 2 := ⟨k - 2, by omega⟩
    have h1 : k'' + 2 - 2 = k'' := by omega
    have h2 : k'' + 2 - 1 = k'' + 1 := by omega
    rw [h1, h2]
    have hp := Nat.choose_succ_right_eq (n - s) k''
    calc (n - s - k'') * (n - s).choose k''
        = (n - s).choose k'' * (n - s - k'') := Nat.mul_comm _ _
      _ = (n - s).choose (k'' + 1) * (k'' + 1) := hp.symm
      _ = (k'' + 1) * (n - s).choose (k'' + 1) := Nat.mul_comm _ _
  have hba : n - s ≤ n - 2 := by omega
  have hpow_cmp := pow_mul_choose_le_pow_mul_choose (k - 2) (n - s) (n - 2) hba
  have hbernoulli : ∀ (r m u : ℕ), u ≤ m →
      m ^ r ≤ u ^ r + r * (m - u) * m ^ (r - 1) := by
    intro r m u hum
    induction r with
    | zero => simp
    | succ r ih =>
      rcases r with _ | r
      · simp [Nat.add_sub_of_le hum]
      · have h2 : u ^ (r + 2) = u * u ^ (r + 1) := pow_succ' u (r + 1)
        calc m ^ (r + 2)
            = u * m ^ (r + 1) + (m - u) * m ^ (r + 1) := by
              rw [← Nat.add_mul, Nat.add_sub_of_le hum, pow_succ']
          _ ≤ u * (u ^ (r + 1) + (r + 1) * (m - u) * m ^ r) + (m - u) * m ^ (r + 1) := by
              gcongr
              simpa using ih
          _ = u ^ (r + 2) + (r + 1) * (m - u) * (u * m ^ r) + (m - u) * m ^ (r + 1) := by
              rw [h2]
              ring
          _ ≤ u ^ (r + 2) + (r + 1) * (m - u) * (m * m ^ r) + (m - u) * m ^ (r + 1) := by
              gcongr
          _ = u ^ (r + 2) + (r + 2) * (m - u) * m ^ (r + 1) := by
              rw [← pow_succ']
              ring
  have hchoose2 : (n - 2).choose (k - 2) ≤ 2 * (n - s).choose (k - 2) := by
    rcases eq_or_lt_of_le hk with rfl | hk3'
    · simp
    · set u := n - s + 1 - (k - 2)
      have hu_def : u = n - s + 1 - (k - 2) := rfl
      have hum : u ≤ n - 2 := by rw [hu_def]; omega
      have hdiff : n - 2 - u = s + k - 5 := by rw [hu_def]; omega
      have hsmall : 2 * ((k - 2) * (n - 2 - u)) ≤ n - 2 := by
        rw [hdiff]
        obtain ⟨k'', rfl⟩ : ∃ k'', k = k'' + 3 := ⟨k - 3, by omega⟩
        obtain ⟨s'', rfl⟩ : ∃ s'', s = s'' + 2 := ⟨s - 2, by omega⟩
        have h1 : k'' + 3 - 2 = k'' + 1 := by omega
        have h2 : s'' + 2 + (k'' + 3) - 5 = s'' + k'' := by omega
        rw [h1, h2]
        have hid : 2 * (k'' + 3) ^ 3 * (s'' + 2) =
            2 * ((k'' + 1) * (s'' + k'')) + 2 +
              (2 * k'' ^ 3 * s'' + 4 * k'' ^ 3 + 18 * k'' ^ 2 * s'' + 34 * k'' ^ 2 +
                52 * k'' * s'' + 106 * k'' + 52 * s'' + 106) := by ring
        omega
      have hr1 : 1 ≤ k - 2 := by omega
      have hb := hbernoulli (k - 2) (n - 2) u hum
      have hterm : 2 * ((k - 2) * (n - 2 - u) * (n - 2) ^ (k - 2 - 1)) ≤ (n - 2) ^ (k - 2) := by
        calc 2 * ((k - 2) * (n - 2 - u) * (n - 2) ^ (k - 2 - 1))
            = (2 * ((k - 2) * (n - 2 - u))) * (n - 2) ^ (k - 2 - 1) := by ring
          _ ≤ (n - 2) * (n - 2) ^ (k - 2 - 1) := Nat.mul_le_mul_right _ hsmall
          _ = (n - 2) ^ (k - 2) := by conv_rhs => rw [← Nat.sub_add_cancel hr1, pow_succ']
      have hpow2 : (n - 2) ^ (k - 2) ≤ 2 * u ^ (k - 2) := by omega
      have hu_pos : 0 < u ^ (k - 2) := Nat.pow_pos (by rw [hu_def]; omega)
      refine Nat.le_of_mul_le_mul_left ?_ hu_pos
      calc u ^ (k - 2) * (n - 2).choose (k - 2)
          ≤ (n - 2) ^ (k - 2) * (n - s).choose (k - 2) := hpow_cmp
        _ ≤ (2 * u ^ (k - 2)) * (n - s).choose (k - 2) := Nat.mul_le_mul_right _ hpow2
        _ = u ^ (k - 2) * (2 * (n - s).choose (k - 2)) := by ring
  have hcoef : 2 * k ^ 2 * s ^ 2 * (k - 1) ≤ s * (n - s - (k - 2)) := by
    have hstep : 2 * k ^ 2 * s * (k - 1) + s + (k - 2) ≤ 2 * k ^ 3 * s := by
      obtain ⟨k2, rfl⟩ : ∃ k2, k = k2 + 2 := ⟨k - 2, by omega⟩
      obtain ⟨s2, rfl⟩ : ∃ s2, s = s2 + 2 := ⟨s - 2, by omega⟩
      have h1 : k2 + 2 - 1 = k2 + 1 := by omega
      have h2 : k2 + 2 - 2 = k2 := by omega
      rw [h1, h2]
      have hid : 2 * (k2 + 2) ^ 3 * (s2 + 2) =
          (2 * (k2 + 2) ^ 2 * (s2 + 2) * (k2 + 1) + (s2 + 2) + k2) +
            (2 * k2 ^ 2 * s2 + 4 * k2 ^ 2 + 8 * k2 * s2 + 15 * k2 + 7 * s2 + 14) := by ring
      omega
    have hle1 : 2 * k ^ 2 * s * (k - 1) ≤ n - s - (k - 2) := by omega
    calc 2 * k ^ 2 * s ^ 2 * (k - 1)
        = s * (2 * k ^ 2 * s * (k - 1)) := by ring
      _ ≤ s * (n - s - (k - 2)) := Nat.mul_le_mul_left s hle1
  have hmul_all : (k - 1) * (k ^ 2 * s ^ 2 * (n - 2).choose (k - 2)) ≤
      (k - 1) * (s * (n - s).choose (k - 1)) := by
    calc (k - 1) * (k ^ 2 * s ^ 2 * (n - 2).choose (k - 2))
        ≤ (k - 1) * (k ^ 2 * s ^ 2 * (2 * (n - s).choose (k - 2))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hchoose2)
      _ = (2 * k ^ 2 * s ^ 2 * (k - 1)) * (n - s).choose (k - 2) := by ring
      _ ≤ (s * (n - s - (k - 2))) * (n - s).choose (k - 2) :=
          Nat.mul_le_mul_right _ hcoef
      _ = s * ((n - s - (k - 2)) * (n - s).choose (k - 2)) := by ring
      _ = s * ((k - 1) * (n - s).choose (k - 1)) := by rw [habs_ns]
      _ = (k - 1) * (s * (n - s).choose (k - 1)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul_all (by omega)

/-- Counting `k`-subsets of `Fin n` containing a vertex `x` and meeting a set `U` disjoint from
`{x}`: at most `#U * (n - 2).choose (k - 2)`. -/
private lemma card_filter_mem_and_not_disjoint_le {n k : ℕ} (x : Fin n)
    (U : Finset (Fin n)) (hxU : x ∉ U) {𝒢 : Finset (Finset (Fin n))}
    (hsz : (𝒢 : Set (Finset (Fin n))).Sized k)
    (hx : ∀ F ∈ 𝒢, x ∈ F) (hU : ∀ F ∈ 𝒢, ¬ Disjoint F U) :
    #𝒢 ≤ #U * (n - 2).choose (k - 2) := by
  have hsub : 𝒢 ⊆ U.biUnion (fun y ↦
      ((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
        (fun Q ↦ insert x (insert y Q))) := by
    intro F hF
    obtain ⟨y, hyF, hyU⟩ := Finset.not_disjoint_iff.mp (hU F hF)
    have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
    have hpair : ({x, y} : Finset (Fin n)) ⊆ F :=
      Finset.insert_subset (hx F hF) (Finset.singleton_subset_iff.mpr hyF)
    rw [Finset.mem_biUnion]
    refine ⟨y, hyU, ?_⟩
    rw [Finset.mem_image]
    refine ⟨F \ {x, y}, ?_, ?_⟩
    · rw [Finset.mem_powersetCard]
      refine ⟨fun z hz ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hz).2⟩, ?_⟩
      rw [Finset.card_sdiff_of_subset hpair, hsz hF, Finset.card_pair hxy]
    · ext z
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | ⟨hz, _⟩) <;> [exact hx F hF; exact hyF; exact hz],
        fun hz ↦ by
          by_cases hzx : z = x
          · exact Or.inl hzx
          · by_cases hzy : z = y
            · exact Or.inr (Or.inl hzy)
            · exact Or.inr (Or.inr ⟨hz, by simp [hzx, hzy]⟩)⟩
  calc #𝒢 ≤ #(U.biUnion (fun y ↦
        ((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
          (fun Q ↦ insert x (insert y Q)))) := Finset.card_le_card hsub
    _ ≤ ∑ y ∈ U, #(((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
          (fun Q ↦ insert x (insert y Q))) := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ U, (n - 2).choose (k - 2) := by
        refine Finset.sum_le_sum fun y hyU ↦ ?_
        have hxy : x ≠ y := fun h ↦ hxU (h ▸ hyU)
        calc #(((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)).image
              (fun Q ↦ insert x (insert y Q)))
            ≤ #((Finset.univ \ ({x, y} : Finset (Fin n))).powersetCard (k - 2)) :=
              Finset.card_image_le
          _ = (#(Finset.univ \ ({x, y} : Finset (Fin n)))).choose (k - 2) :=
              Finset.card_powersetCard _ _
          _ = (n - 2).choose (k - 2) := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin, Finset.card_pair hxy]
    _ = #U * (n - 2).choose (k - 2) := by simp

/-- Auxiliary `Fin n` formulation of the Bollobás–Daykin–Erdős upper bound, proved by induction
on `s` across all ambient sizes `n`. -/
private theorem card_le_choose_sub_choose_fin {k : ℕ} (hk : 1 ≤ k) :
    ∀ {s n : ℕ}, 2 * k ^ 3 * s ≤ n → ∀ {ℱ : Finset (Finset (Fin n))},
      (ℱ : Set (Finset (Fin n))).Sized k → setMatchingNum ℱ ≤ s →
      #ℱ ≤ n.choose k - (n - s).choose k
  | 0, n, _, ℱ, _, hm => by
    have h0 : ℱ = ∅ := setMatchingNum_eq_zero_iff.mp (Nat.le_zero.mp hm)
    simp [h0]
  | s' + 1, n, hn, ℱ, hsz, hm => by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hle := card_le_erdosMatchingExtremal_fin hsz hm
      have hsn : s' + 1 ≤ n := by omega
      rw [erdosMatchingExtremal_one_left, min_eq_right hsn] at hle
      rw [Nat.choose_one_right, Nat.choose_one_right]
      omega
    · rcases Nat.eq_zero_or_pos s' with rfl | hs'
      · have h2k : 2 * k ≤ n := by
          have : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
          omega
        have hle := card_le_erdosMatchingExtremal_fin hsz hm
        rw [erdosMatchingExtremal_one_right (by omega) h2k] at hle
        have hpascal : n.choose k - (n - 1).choose k = (n - 1).choose (k - 1) := by
          obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ']
          omega
        rwa [hpascal]
      · set s := s' + 1
        have hs_def : s = s' + 1 := rfl
        have hs2 : 2 ≤ s := by omega
        have hk3 : 8 ≤ k ^ 3 := Nat.pow_le_pow_left hk2 3
        have hn16 : 16 * s ≤ n := by
          calc 16 * s ≤ (2 * k ^ 3) * s := Nat.mul_le_mul_right s (by omega)
            _ = 2 * k ^ 3 * s := rfl
            _ ≤ n := hn
        have hn_pos : 1 ≤ n := by omega
        by_cases hm' : setMatchingNum ℱ ≤ s'
        · have hn' : 2 * k ^ 3 * s' ≤ n := by
            calc 2 * k ^ 3 * s' ≤ 2 * k ^ 3 * (s' + 1) :=
                  Nat.mul_le_mul_left _ (Nat.le_succ s')
              _ ≤ n := hn
          have hle' := card_le_choose_sub_choose_fin hk hn' hsz hm'
          have hmono_sub : (n - s).choose k ≤ (n - s').choose k :=
            Nat.choose_le_choose k (by omega)
          have hchoose_le : (n - s').choose k ≤ n.choose k :=
            Nat.choose_le_choose k (Nat.sub_le n s')
          omega
        · -- `setMatchingNum ℱ = s`: split on whether a vertex of degree exceeding `D` exists.
          set D := k * s * (n - 2).choose (k - 2)
          have hD_def : D = k * s * (n - 2).choose (k - 2) := rfl
          by_cases hhigh : ∃ x : Fin n, D < #(ℱ.filter (fun F ↦ x ∈ F))
          · -- High-degree vertex reduction: remove `x` and apply induction at `(s', n - 1)`.
            obtain ⟨x, hxD⟩ := hhigh
            let ℱ_in := ℱ.filter (fun F ↦ x ∈ F)
            let ℱ_out := ℱ.filter (fun F ↦ x ∉ F)
            have hℱ_in_def : ℱ_in = ℱ.filter (fun F ↦ x ∈ F) := rfl
            have hpart : #ℱ = #ℱ_in + #ℱ_out := by
              have hdisj_io : Disjoint ℱ_in ℱ_out := by
                rw [Finset.disjoint_left]
                intro F h1 h2
                exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
              have hunion_io : ℱ_in ∪ ℱ_out = ℱ := by
                ext F
                simp only [Finset.mem_union, ℱ_in, ℱ_out, Finset.mem_filter]
                tauto
              rw [← hunion_io, Finset.card_union_of_disjoint hdisj_io]
            have hin_le : #ℱ_in ≤ (n - 1).choose (k - 1) := by
              have hsub_in : ℱ_in ⊆ ((Finset.univ.erase x).powersetCard (k - 1)).image
                  (insert x) := by
                intro F hF
                have hxF : x ∈ F := (Finset.mem_filter.mp hF).2
                have hFℱ : F ∈ ℱ := (Finset.mem_filter.mp hF).1
                rw [Finset.mem_image]
                refine ⟨F.erase x, ?_, Finset.insert_erase hxF⟩
                rw [Finset.mem_powersetCard]
                refine ⟨fun y hy ↦ Finset.mem_erase.mpr
                  ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩, ?_⟩
                rw [Finset.card_erase_of_mem hxF, hsz hFℱ]
              calc #ℱ_in ≤ #(((Finset.univ.erase x).powersetCard (k - 1)).image (insert x)) :=
                    Finset.card_le_card hsub_in
                _ ≤ #((Finset.univ.erase x).powersetCard (k - 1)) := Finset.card_image_le
                _ = (n - 1).choose (k - 1) := by
                    rw [Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x),
                      Finset.card_univ, Fintype.card_fin]
            have hm_out : setMatchingNum ℱ_out ≤ s' := by
              by_contra hgt
              have hs_le : s ≤ setMatchingNum ℱ_out := by omega
              obtain ⟨M_full, hM_full, hcard_full⟩ :=
                exists_isSetMatching_card_eq_setMatchingNum ℱ_out
              obtain ⟨M', hM'sub, hM'card⟩ := Finset.exists_subset_card_eq (hcard_full ▸ hs_le)
              have hM' : IsSetMatching M' ℱ_out := hM_full.subset hM'sub
              let U := M'.biUnion id
              have hxU : x ∉ U := by
                intro hxU
                rw [Finset.mem_biUnion] at hxU
                obtain ⟨F, hFM', hxF⟩ := hxU
                exact (Finset.mem_filter.mp (hM'.1 hFM')).2 hxF
              have hU_card : #U = k * s := by
                rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM'.2 hA hB hne)]
                calc ∑ A ∈ M', #A = ∑ _A ∈ M', k :=
                      Finset.sum_congr rfl fun A hA ↦ hsz (Finset.mem_filter.mp (hM'.1 hA)).1
                  _ = #M' * k := by simp
                  _ = k * s := by rw [hM'card, Nat.mul_comm]
              have hinter : ∀ F ∈ ℱ_in, ¬ Disjoint F U := by
                intro F hFin hdisj
                have hFℱ : F ∈ ℱ := (Finset.mem_filter.mp hFin).1
                have hxF : x ∈ F := (Finset.mem_filter.mp hFin).2
                have hFM' : F ∉ M' := fun hmem ↦ hxU (Finset.mem_biUnion.mpr ⟨F, hmem, hxF⟩)
                have hins : IsSetMatching (insert F M') ℱ := by
                  rw [isSetMatching_def]
                  refine ⟨Finset.insert_subset hFℱ (hM'.1.trans (Finset.filter_subset _ _)), ?_⟩
                  rw [Finset.coe_insert]
                  refine hM'.2.insert fun B hB _ ↦ hdisj.mono_right ?_
                  intro z hz
                  exact Finset.mem_biUnion.mpr ⟨B, hB, hz⟩
                have hle_num := (le_setMatchingNum_of_isSetMatching hins).trans hm
                rw [Finset.card_insert_of_notMem hFM', hM'card] at hle_num
                omega
              have hsz_in : (ℱ_in : Set (Finset (Fin n))).Sized k :=
                fun F hF ↦ hsz (Finset.mem_filter.mp hF).1
              have hle_D := card_filter_mem_and_not_disjoint_le x U hxU hsz_in
                (fun F hF ↦ (Finset.mem_filter.mp hF).2) hinter
              rw [hU_card, ← hD_def, hℱ_in_def] at hle_D
              exact not_lt_of_ge hle_D hxD
            -- Transport `ℱ_out` to `{y : Fin n // y ≠ x} ≃ Fin (n - 1)` and apply induction:
            let α' := {y : Fin n // y ≠ x}
            have hcard_α' : Fintype.card α' = n - 1 := by
              rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
            let e : α' ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard_α'
            let 𝒢' : Finset (Finset α') :=
              ℱ_out.image (fun F ↦ F.subtype (fun y : Fin n ↦ y ≠ x))
            have hmap_𝒢' :
                𝒢'.image (fun A : Finset α' ↦ A.map ⟨Subtype.val, Subtype.val_injective⟩) =
                  ℱ_out := by
              ext F
              simp only [Finset.mem_image, 𝒢']
              constructor
              · rintro ⟨A, ⟨G, hG, rfl⟩, rfl⟩
                have hGx : x ∉ G := (Finset.mem_filter.mp hG).2
                have hEq : (G.subtype fun y : Fin n ↦ y ≠ x).map
                    ⟨Subtype.val, Subtype.val_injective⟩ = G := by
                  ext y
                  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
                    Subtype.exists, exists_and_right, exists_eq_right]
                  exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun hyx ↦ hGx (hyx ▸ hy), hy⟩⟩
                rwa [hEq]
              · intro hF
                have hFx : x ∉ F := (Finset.mem_filter.mp hF).2
                refine ⟨F.subtype (fun y : Fin n ↦ y ≠ x), ⟨F, hF, rfl⟩, ?_⟩
                ext y
                simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coeFn_mk,
                  Subtype.exists, exists_and_right, exists_eq_right]
                exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨fun hyx ↦ hFx (hyx ▸ hy), hy⟩⟩
            have hcard_𝒢' : #𝒢' = #ℱ_out := by
              have hinj := Finset.map_injective (⟨Subtype.val, Subtype.val_injective⟩ : α' ↪ Fin n)
              rw [← hmap_𝒢', Finset.card_image_of_injective _ hinj]
            have hsz_𝒢' : (𝒢' : Set (Finset α')).Sized k := by
              intro A hA
              rw [Finset.mem_coe, Finset.mem_image] at hA
              obtain ⟨F, hF, rfl⟩ := hA
              have hFx : x ∉ F := (Finset.mem_filter.mp hF).2
              have hsub_eq : F.filter (fun y : Fin n ↦ y ≠ x) = F :=
                Finset.filter_true_of_mem fun y hy hyx ↦ hFx (hyx ▸ hy)
              rw [Finset.card_subtype, hsub_eq]
              exact hsz (Finset.mem_filter.mp hF).1
            have hm_𝒢' : setMatchingNum 𝒢' ≤ s' := by
              rw [setMatchingNum_le_iff]
              intro M hM
              let N := M.image (fun A : Finset α' ↦ A.map ⟨Subtype.val, Subtype.val_injective⟩)
              have hN : IsSetMatching N ℱ_out := by
                rw [isSetMatching_iff]
                refine ⟨?_, ?_⟩
                · intro B hB
                  rw [← hmap_𝒢']
                  exact Finset.image_subset_image hM.1 hB
                · intro A hA B hB hAB
                  rw [Finset.mem_image] at hA hB
                  obtain ⟨A', hA'M, rfl⟩ := hA
                  obtain ⟨B', hB'M, rfl⟩ := hB
                  have hne : A' ≠ B' := fun h ↦ hAB (by rw [h])
                  exact (Finset.disjoint_map _).mpr (hM.2 hA'M hB'M hne)
              have hinj := Finset.map_injective (⟨Subtype.val, Subtype.val_injective⟩ : α' ↪ Fin n)
              calc #M = #N := (Finset.card_image_of_injective _ hinj).symm
                _ ≤ setMatchingNum ℱ_out := le_setMatchingNum_of_isSetMatching hN
                _ ≤ s' := hm_out
            let ℋ : Finset (Finset (Fin (n - 1))) := 𝒢'.image (Finset.map e.toEmbedding)
            have hsz_ℋ : (ℋ : Set (Finset (Fin (n - 1)))).Sized k := by
              intro B hB
              rw [Finset.mem_coe, Finset.mem_image] at hB
              obtain ⟨A, hA, rfl⟩ := hB
              rw [Finset.card_map]
              exact hsz_𝒢' hA
            have hm_ℋ : setMatchingNum ℋ ≤ s' := by
              rwa [setMatchingNum_image_equiv]
            have hn' : 2 * k ^ 3 * s' ≤ n - 1 := by
              have hstep : 2 * k ^ 3 * s' + 1 ≤ n := by
                calc 2 * k ^ 3 * s' + 1 ≤ 2 * k ^ 3 * s' + 2 * k ^ 3 :=
                      Nat.add_le_add_left (by omega) _
                  _ = 2 * k ^ 3 * (s' + 1) := by ring
                  _ ≤ n := hn
              omega
            have hout_le : #ℱ_out ≤ (n - 1).choose k - (n - 1 - s').choose k := by
              have he_inj := Finset.map_injective e.toEmbedding
              calc #ℱ_out = #𝒢' := hcard_𝒢'.symm
                _ = #ℋ := (Finset.card_image_of_injective _ he_inj).symm
                _ ≤ (n - 1).choose k - (n - 1 - s').choose k :=
                    card_le_choose_sub_choose_fin hk hn' hsz_ℋ hm_ℋ
            have hpascal_n : (n - 1).choose (k - 1) + (n - 1).choose k = n.choose k := by
              obtain ⟨n', hn'eq⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
              obtain ⟨k', hk'eq⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              rw [hn'eq, hk'eq, Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.choose_succ_succ',
                Nat.add_comm]
            have hsub_eq : n - 1 - s' = n - s := by omega
            have hle_sub : (n - s).choose k ≤ (n - 1).choose k :=
              Nat.choose_le_choose k (by omega)
            rw [hsub_eq] at hout_le
            omega
          · -- Low-degree case: every vertex has degree `≤ D = k * s * (n - 2).choose (k - 2)`.
            push Not at hhigh
            have hm_eq : setMatchingNum ℱ = s := by omega
            obtain ⟨M, hM, hMcard, hhit⟩ := exists_maximal_isSetMatching ℱ
            rw [hm_eq] at hMcard
            let U := M.biUnion id
            have hU_card : #U = k * s := by
              rw [Finset.card_biUnion (fun A hA B hB hne ↦ hM.2 hA hB hne)]
              calc ∑ A ∈ M, #A = ∑ _A ∈ M, k :=
                    Finset.sum_congr rfl fun A hA ↦ hsz (hM.1 hA)
                _ = #M * k := by simp
                _ = k * s := by rw [hMcard, Nat.mul_comm]
            have hsub_U : ℱ ⊆ U.biUnion (fun x ↦ ℱ.filter (fun F ↦ x ∈ F)) := by
              intro F hF
              have hFne : F ≠ ∅ := by
                intro h0
                have := hsz hF
                rw [h0, Finset.card_empty] at this
                omega
              obtain ⟨B, hBM, hndisj⟩ := hhit F hF hFne
              obtain ⟨x, hxF, hxB⟩ := Finset.not_disjoint_iff.mp hndisj
              exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_biUnion.mpr ⟨B, hBM, hxB⟩,
                Finset.mem_filter.mpr ⟨hF, hxF⟩⟩
            have hcard_le : #ℱ ≤ k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) := by
              calc #ℱ ≤ #(U.biUnion (fun x ↦ ℱ.filter (fun F ↦ x ∈ F))) :=
                    Finset.card_le_card hsub_U
                _ ≤ ∑ x ∈ U, #(ℱ.filter (fun F ↦ x ∈ F)) := Finset.card_biUnion_le
                _ ≤ ∑ _x ∈ U, D := Finset.sum_le_sum fun x _ ↦ hhigh x
                _ = #U * D := by simp
                _ = k ^ 2 * s ^ 2 * (n - 2).choose (k - 2) := by
                    rw [hU_card, hD_def]
                    ring
            exact hcard_le.trans (sq_mul_sq_mul_choose_sub_two_le hk2 hs2 hn)

/-- **Bollobás–Daykin–Erdős Theorem** (1976): for any finite type `α`, any `1 ≤ k` and `s : ℕ`
satisfying `2 * k ^ 3 * s ≤ Fintype.card α`, and any `k`-uniform family `ℱ : Finset (Finset α)`
with `setMatchingNum ℱ ≤ s`, `#ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k`. -/
theorem card_le_choose_sub_choose_of_two_mul_cube_le {α : Type*} [Fintype α]
    {k s : ℕ} (hk : 1 ≤ k) (hn : 2 * k ^ 3 * s ≤ Fintype.card α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k)
    (hm : setMatchingNum ℱ ≤ s) :
    #ℱ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k := by
  classical
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let 𝒢 : Finset (Finset (Fin (Fintype.card α))) := ℱ.image (Finset.map e.toEmbedding)
  have hsz𝒢 : (𝒢 : Set (Finset (Fin (Fintype.card α)))).Sized k := by
    intro B hB
    rw [Finset.mem_coe, Finset.mem_image] at hB
    obtain ⟨A, hA, rfl⟩ := hB
    rw [Finset.card_map]
    exact hsz hA
  have hm𝒢 : setMatchingNum 𝒢 ≤ s := by
    rwa [setMatchingNum_image_equiv]
  calc #ℱ = #𝒢 := (Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)).symm
    _ ≤ (Fintype.card α).choose k - (Fintype.card α - s).choose k :=
        card_le_choose_sub_choose_fin hk hn hsz𝒢 hm𝒢

/-- Exact evaluation of `erdosMatchingExtremal n k s` in the Bollobás–Daykin–Erdős regime
`1 ≤ k` and `2 * k ^ 3 * s ≤ n`: `erdosMatchingExtremal n k s = n.choose k - (n - s).choose k`. -/
theorem erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le
    {n k s : ℕ} (hk : 1 ≤ k) (hn : 2 * k ^ 3 * s ≤ n) :
    erdosMatchingExtremal n k s = n.choose k - (n - s).choose k := by
  refine le_antisymm ?_ (choose_sub_choose_le_erdosMatchingExtremal n k s)
  obtain ⟨ℱ, hsz, hm, hcard⟩ := exists_eq_erdosMatchingExtremal n k s
  rw [← hcard]
  simpa [Fintype.card_fin] using card_le_choose_sub_choose_of_two_mul_cube_le hk
    (by simpa [Fintype.card_fin] using hn) hsz hm

/-- The Erdős Matching Conjecture holds unconditionally in the Bollobás–Daykin–Erdős regime
`1 ≤ k`, `1 ≤ s`, and `2 * k ^ 3 * s ≤ n`. -/
theorem erdosMatchingConjectureAt_of_two_mul_cube_le
    {n k s : ℕ} (hk : 1 ≤ k) (hs : 1 ≤ s) (hn : 2 * k ^ 3 * s ≤ n) :
    ErdosMatchingConjectureAt n k s := by
  have hk_s1 : k * (s + 1) ≤ n := by
    have hk3 : k ≤ k ^ 3 := Nat.le_self_pow (by decide) k
    have h1 : k * (s + 1) ≤ k * (2 * s) := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (2 * s) ≤ 2 * k ^ 3 * s := by
      calc k * (2 * s) = 2 * k * s := by ring
        _ ≤ 2 * k ^ 3 * s := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 hk3)
    exact (h1.trans h2).trans hn
  have hcl_le : (k * (s + 1) - 1).choose k ≤ n.choose k - (n - s).choose k := by
    calc (k * (s + 1) - 1).choose k
        ≤ erdosMatchingExtremal n k s :=
          choose_clique_le_erdosMatchingExtremal hk ((Nat.sub_le _ 1).trans hk_s1)
      _ = n.choose k - (n - s).choose k :=
          erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le hk hn
  rw [erdosMatchingConjectureAt_def,
    erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le hk hn,
    max_eq_left hcl_le]

end BollobasDaykinErdos

section SharpnessAndWitnesses

/-- **Refutation of the Frankl–Kupavskii misprint** `n ≥ (5/3) s k - (2/2) s`:
for EVERY candidate threshold `s₀ : ℕ`, there exist `n`, `k ≥ 1`, and `s ≥ s₀` (specifically
`k = 2`, `s = 6 * (s₀ + 1)`, `n = 14 * (s₀ + 1)`) satisfying `(5/3 : ℚ) * s * k - (2/2 : ℚ) * s ≤ n`
(equivalently `5 * s * k ≤ 3 * n + 3 * s`) and `k * (s + 1) ≤ n` for which the clique family
`finMatchingClique n k s` strictly beats the star bound:
`n.choose k - (n - s).choose k < erdosMatchingExtremal n k s`
(hence `erdosMatchingExtremal n k s ≠ n.choose k - (n - s).choose k`). -/
theorem exists_counterexample_frankl_kupavskii_typo (s₀ : ℕ) :
    ∃ n k s : ℕ,
      1 ≤ k ∧ s₀ ≤ s ∧ k * (s + 1) ≤ n ∧
      (5 / 3 : ℚ) * (s : ℚ) * (k : ℚ) - (2 / 2 : ℚ) * (s : ℚ) ≤ (n : ℚ) ∧
      n.choose k - (n - s).choose k < erdosMatchingExtremal n k s := by
  let m := s₀ + 1
  refine ⟨14 * m, 2, 6 * m, by decide, by omega, by omega, ?_, ?_⟩
  · have hEq : (5 / 3 : ℚ) * ((6 * m : ℕ) : ℚ) * ((2 : ℕ) : ℚ) -
        (2 / 2 : ℚ) * ((6 * m : ℕ) : ℚ) = ((14 * m : ℕ) : ℚ) := by
      push_cast
      ring
    exact hEq.le
  · have hcl_le : (2 * (6 * m + 1) - 1).choose 2 ≤ erdosMatchingExtremal (14 * m) 2 (6 * m) :=
      choose_clique_le_erdosMatchingExtremal (by decide) (by omega)
    suffices hlt : (14 * m).choose 2 - (14 * m - 6 * m).choose 2 <
        (2 * (6 * m + 1) - 1).choose 2 from hlt.trans_le hcl_le
    have hsub1 : 14 * m - 6 * m = 8 * m := by omega
    have hsub2 : 2 * (6 * m + 1) - 1 = 12 * m + 1 := by omega
    rw [hsub1, hsub2, Nat.choose_two_right, Nat.choose_two_right, Nat.choose_two_right]
    have h14 : 14 * m * (14 * m - 1) / 2 = 7 * m * (14 * m - 1) := by
      have : 14 * m * (14 * m - 1) = (7 * m * (14 * m - 1)) * 2 := by ring
      rw [this, Nat.mul_div_cancel _ (by decide)]
    have h8 : 8 * m * (8 * m - 1) / 2 = 4 * m * (8 * m - 1) := by
      have : 8 * m * (8 * m - 1) = (4 * m * (8 * m - 1)) * 2 := by ring
      rw [this, Nat.mul_div_cancel _ (by decide)]
    have h12 : (12 * m + 1) * (12 * m + 1 - 1) / 2 = 6 * m * (12 * m + 1) := by
      have h12' : 12 * m + 1 - 1 = 12 * m := by omega
      rw [h12']
      have : (12 * m + 1) * (12 * m) = (6 * m * (12 * m + 1)) * 2 := by ring
      rw [this, Nat.mul_div_cancel _ (by decide)]
    rw [h14, h8, h12]
    obtain ⟨t, hm_eq⟩ : ∃ t, m = t + 1 := ⟨s₀, rfl⟩
    rw [hm_eq]
    have ha : 14 * (t + 1) - 1 = 14 * t + 13 := by omega
    have hb : 8 * (t + 1) - 1 = 8 * t + 7 := by omega
    rw [ha, hb]
    have hle_sub : 4 * (t + 1) * (8 * t + 7) ≤ 7 * (t + 1) * (14 * t + 13) := by
      have hid1 : 7 * (t + 1) * (14 * t + 13) =
          4 * (t + 1) * (8 * t + 7) + (66 * t ^ 2 + 129 * t + 63) := by ring
      omega
    rw [Nat.sub_lt_iff_lt_add hle_sub]
    have hid2 : 6 * (t + 1) * (12 * (t + 1) + 1) + 4 * (t + 1) * (8 * t + 7) =
        7 * (t + 1) * (14 * t + 13) + (6 * t ^ 2 + 21 * t + 15) := by ring
    omega

/-- Non-vacuity witness simultaneously instantiating non-empty `2`-uniform families in both the
clique-extremal regime `(n, k, s) = (5, 2, 2)` and the Bollobás–Daykin–Erdős star-extremal regime
`(n, k, s) = (16, 2, 1)`. -/
theorem exists_nontrivial_setMatching_witnesses :
    (∃ ℱ : Finset (Finset (Fin 5)),
      ℱ.Nonempty ∧ (ℱ : Set (Finset (Fin 5))).Sized 2 ∧
      setMatchingNum ℱ ≤ 2 ∧ #ℱ = 10 ∧
      Nat.choose 5 2 - Nat.choose (5 - 2) 2 < #ℱ) ∧
    (erdosMatchingExtremal 16 2 1 = 15 ∧ ErdosMatchingConjectureAt 16 2 1) := by
  refine ⟨⟨finMatchingClique 5 2 2, ?_, sized_finMatchingClique 5 2 2,
    setMatchingNum_finMatchingClique_le 5 2 2 (by decide), ?_, ?_⟩, ?_, ?_⟩
  · rw [← Finset.card_pos, card_finMatchingClique 5 2 2 (by decide)]
    decide
  · rw [card_finMatchingClique 5 2 2 (by decide)]
    decide
  · rw [card_finMatchingClique 5 2 2 (by decide)]
    decide
  · rw [erdosMatchingExtremal_eq_choose_sub_choose_of_two_mul_cube_le (by decide) (by decide)]
    decide
  · exact erdosMatchingConjectureAt_of_two_mul_cube_le (by decide) (by decide) (by decide)

end SharpnessAndWitnesses

end Finset

/- ===== inlined: PaperLib/Combinatorics/SetFamily/Sunflower.lean ===== -/



/-!
# Sunflowers, Erdős–Rado Lemma, Proper Sunflowers, and Shadow Bounds

This module develops ordinary and proper sunflowers (`Δ`-systems), the Erdős–Rado sunflower lemma,
the complete `k`-partite transversal lower bound, `PaperLib.Finset.sunflowerNum`,
and the shadow–sunflower inequality under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Sunflowers in meet-semilattices and generalized Boolean algebras**:
   `PaperLib.Sunflower.IsSunflowerWithCore` and `PaperLib.Sunflower.IsSunflower`, degenerate cases,
   monotonicity, core uniqueness on nontrivial families, bottom-core disjointness, petal
   disjointness in generalized Boolean algebras, distributive-lattice join lifting, and `Finset`
   point-insertion lifting.
2. **Erdős–Rado sunflower lemma and partite transversal lower bound**:
   for any type `α` with decidable equality and finite family `ℱ : Finset (Finset α)` with
   `∀ A ∈ ℱ, #A ≤ k` and `(p - 1) ^ k * k.factorial < #ℱ`, `ℱ` contains a `p`-sunflower
   (`PaperLib.Finset.exists_sunflower_of_card_lt` and `exists_sunflower_of_sized_of_card_lt`).
   Conversely, `PaperLib.Finset.partiteTransversalFamily k (p - 1)` is `k`-uniform of size
   `(p - 1) ^ k` and contains no `p`-sunflower for `1 ≤ k`.
3. **Proper sunflowers in generalized Boolean algebras and finite sets**:
   `PaperLib.Sunflower.IsProperSunflowerWithCore` and `PaperLib.Sunflower.IsProperSunflower` rule
   out degenerate empty-petal configurations (`{∅}` or `{{0}, {0, 1}}`), coincide with ordinary
   sunflowers on `k`-uniform families for `1 ≤ k`, include pairwise disjoint families avoiding `∅`,
   and lift under point insertion and injective embeddings.
4. **Sunflower number and shadow–sunflower inequality**:
   `PaperLib.Finset.sunflowerNum` with attainment, monotonicity, empty/singleton values, embedding
   and equivalence invariance, matching lower bound (`setMatchingNum ℱ ≤ sunflowerNum ℱ` when
   `∅ ∉ ℱ` or `k`-uniform with `1 ≤ k`), and the bipartite double-counting shadow inequality
   `k * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ)`.
5. **Concrete `[Nontrivial]` witnesses on `Finset ℤ`**:
   positive and negative sunflower witnesses (`PaperLib.Sunflower.isSunflowerWithCore_int_petals`,
   `not_isSunflowerWithCore_empty_int_petals`, `exists_nontrivial_finset_int_isSunflower`,
   `not_isSunflower_int_triangle`, `exists_nontrivial_finset_int_not_isSunflower`).

## Main declarations

- `PaperLib.Sunflower.IsSunflowerWithCore`, `PaperLib.Sunflower.isSunflowerWithCore_def`,
  `PaperLib.Sunflower.isSunflowerWithCore_iff`, `PaperLib.Sunflower.IsSunflower`,
  `PaperLib.Sunflower.isSunflower_def`,
  `PaperLib.Sunflower.isSunflower_iff`, `PaperLib.Sunflower.IsSunflowerWithCore.mono`,
  `PaperLib.Sunflower.IsSunflowerWithCore.core_unique`,
  `PaperLib.Sunflower.isSunflowerWithCore_bot_iff`,
  `PaperLib.Sunflower.isSunflowerWithCore_iff_pairwise_disjoint_sdiff`,
  `PaperLib.Sunflower.IsSunflowerWithCore.image_insert`,
  `PaperLib.Sunflower.IsSunflower.image_insert`:
  ordinary meet-semilattice sunflowers and lifting API.
- `PaperLib.Finset.card_image_insert_of_notMem`, `PaperLib.Finset.exists_sunflower_of_card_lt`,
  `PaperLib.Finset.exists_sunflower_of_sized_of_card_lt`: Erdős–Rado sunflower lemma.
- `PaperLib.Finset.partiteTransversalGraph`, `PaperLib.Finset.partiteTransversalFamily`,
  `PaperLib.Finset.not_exists_sunflower_partiteTransversalFamily`,
  `PaperLib.Finset.exists_sized_card_eq_pow_not_exists_sunflower`: complete `k`-partite transversal
  family and `(p - 1) ^ k` sunflower lower bound.
- `PaperLib.Sunflower.IsProperSunflowerWithCore`, `PaperLib.Sunflower.IsProperSunflower`,
  `PaperLib.Finset.isProperSunflowerWithCore_of_sized_two_le`,
  `PaperLib.Finset.isProperSunflower_iff_isSunflower_of_sized`,
  `PaperLib.Finset.pairwiseDisjoint_isProperSunflower`,
  `PaperLib.Sunflower.IsProperSunflowerWithCore.image_insert`,
  `PaperLib.Sunflower.IsProperSunflowerWithCore.image_map_embedding`,
  `PaperLib.Sunflower.isProperSunflower_image_map_embedding_iff`: proper sunflowers and invariances.
- `PaperLib.Finset.sunflowerNum`, `PaperLib.Finset.le_sunflowerNum_of_isProperSunflower`,
  `PaperLib.Finset.sunflowerNum_le_iff`,
  `PaperLib.Finset.exists_isProperSunflower_card_eq_sunflowerNum`,
  `PaperLib.Finset.sunflowerNum_image_embedding`, `PaperLib.Finset.sunflowerNum_image_equiv`,
  `PaperLib.Finset.setMatchingNum_le_sunflowerNum`,
  `PaperLib.Finset.setMatchingNum_le_sunflowerNum_of_sized`,
  `PaperLib.Finset.mul_card_le_sunflowerNum_mul_card_shadow`,
  `PaperLib.Finset.card_le_sunflowerNum_div_mul_card_shadow`: sunflower number and shadow bounds.
- `PaperLib.Sunflower.isSunflowerWithCore_int_petals`,
  `PaperLib.Sunflower.not_isSunflowerWithCore_empty_int_petals`,
  `PaperLib.Sunflower.exists_nontrivial_finset_int_isSunflower`,
  `PaperLib.Sunflower.not_isSunflower_int_triangle`,
  `PaperLib.Sunflower.exists_nontrivial_finset_int_not_isSunflower`: `[Nontrivial]` witnesses on
  `Finset ℤ`.

## References

- P. Erdős and R. Rado, *Intersection theorems for systems of sets*, J. London Math. Soc. **35**
  (1960), 85–90, doi:10.1112/jlms/s1-35.1.85.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011, doi:10.1007/978-3-642-17364-6.
- P. Frankl and N. Tokushige, *Extremal Problems for Finite Sets*, American Mathematical Society,
  2018, doi:10.1090/stml/086.
- R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*, Annals of
  Mathematics **194** (2021), no. 3, 795–815, doi:10.4007/annals.2021.194.3.5.
- N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley, 2008, doi:10.1002/9780470277331.
- C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland, 1989,
  doi:10.1016/s0924-6509(08)x7007-2.

## Tags

combinatorics, set families, sunflower, delta-system, Erdős-Rado, shadow bound
-/


open scoped FinsetFamily

namespace PaperLib

namespace Sunflower

section SemilatticeInf

variable {L : Type*} [SemilatticeInf L]

/-- A subset `s` of a meet-semilattice `L` is a *sunflower with core `c`* (or `Δ`-system with
kernel `c`) if every pair of distinct elements `x, y ∈ s` satisfies `x ⊓ y = c`. -/
def IsSunflowerWithCore (c : L) (s : Set L) : Prop :=
  s.Pairwise fun x y ↦ x ⊓ y = c

/-- Definitional equality unfolding `Sunflower.IsSunflowerWithCore` in terms of
`_root_.Set.Pairwise`. -/
theorem isSunflowerWithCore_def (c : L) (s : Set L) :
    IsSunflowerWithCore c s = s.Pairwise fun x y ↦ x ⊓ y = c := by
  rfl

/-- Elementwise characterization of `Sunflower.IsSunflowerWithCore`. -/
@[grind =]
theorem isSunflowerWithCore_iff {c : L} {s : Set L} :
    IsSunflowerWithCore c s ↔ ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c := by
  rfl

/-- A subset `s` of a meet-semilattice `L` is a *sunflower* (or `Δ`-system) if there exists an
element `c : L` such that `s` is a sunflower with core `c`. -/
def IsSunflower (s : Set L) : Prop :=
  ∃ c : L, IsSunflowerWithCore c s

/-- Definitional equality unfolding `Sunflower.IsSunflower`. -/
theorem isSunflower_def (s : Set L) :
    IsSunflower s = ∃ c : L, IsSunflowerWithCore c s := by
  rfl

/-- Elementwise characterization of `Sunflower.IsSunflower`. -/
@[grind =]
theorem isSunflower_iff {s : Set L} :
    IsSunflower s ↔ ∃ c : L, ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c := by
  rfl

/-- The empty subset of a meet-semilattice is vacuously a sunflower with any core `c`. -/
@[simp, grind ←]
theorem isSunflowerWithCore_empty (c : L) : IsSunflowerWithCore c (∅ : Set L) :=
  _root_.Set.pairwise_empty _

/-- In a nonempty meet-semilattice, the empty set is a sunflower. -/
@[simp]
theorem isSunflower_empty [Nonempty L] : IsSunflower (∅ : Set L) :=
  let ⟨c⟩ := ‹Nonempty L›
  ⟨c, isSunflowerWithCore_empty c⟩

/-- Every singleton `{x}` in a meet-semilattice is vacuously a sunflower with any core `c`. -/
@[simp, grind ←]
theorem isSunflowerWithCore_singleton (c x : L) : IsSunflowerWithCore c ({x} : Set L) :=
  _root_.Set.pairwise_singleton x _

/-- Every singleton `{x}` in a meet-semilattice is a sunflower, canonically witnessed by core `x`
without requiring a separate global `[Nonempty L]` assumption. -/
@[simp]
theorem isSunflower_singleton (x : L) : IsSunflower ({x} : Set L) :=
  ⟨x, isSunflowerWithCore_singleton x x⟩

/-- Every subsingleton subset of a meet-semilattice is vacuously a sunflower with any core `c`. -/
theorem Subsingleton.isSunflowerWithCore {s : Set L} (hs : s.Subsingleton) (c : L) :
    IsSunflowerWithCore c s :=
  hs.pairwise _

/-- Any pair `{x, y}` in a meet-semilattice is a sunflower with core `x ⊓ y`. -/
theorem isSunflowerWithCore_pair (x y : L) : IsSunflowerWithCore (x ⊓ y) ({x, y} : Set L) := by
  rintro u (rfl | rfl) v (rfl | rfl) huv
  · exact absurd rfl huv
  · rfl
  · exact inf_comm u v
  · exact absurd rfl huv

/-- Any pair `{x, y}` in a meet-semilattice is a sunflower. -/
theorem isSunflower_pair (x y : L) : IsSunflower ({x, y} : Set L) :=
  ⟨x ⊓ y, isSunflowerWithCore_pair x y⟩

/-- Being a sunflower with core `c` is downward closed under set inclusion. -/
@[gcongr]
theorem IsSunflowerWithCore.mono {s t : Set L} {c : L} (hst : t ⊆ s)
    (hs : IsSunflowerWithCore c s) : IsSunflowerWithCore c t :=
  by rw [isSunflowerWithCore_def] at hs ⊢; exact _root_.Set.Pairwise.mono hst hs

/-- Being a sunflower is downward closed under set inclusion. -/
@[gcongr]
theorem IsSunflower.mono {s t : Set L} (hst : t ⊆ s) (hs : IsSunflower s) : IsSunflower t :=
  let ⟨c, hc⟩ := hs
  ⟨c, hc.mono hst⟩

/-- If `s` contains at least two distinct elements and is a sunflower with core `c`, then `c ≤ x`
for every `x ∈ s`. -/
theorem IsSunflowerWithCore.core_le_of_nontrivial {s : Set L} {c : L}
    (hs : IsSunflowerWithCore c s) (hnt : s.Nontrivial) {x : L} (hx : x ∈ s) : c ≤ x := by
  obtain ⟨y, hy, hyx⟩ := hnt.exists_ne x
  exact hs hx hy hyx.symm ▸ inf_le_left

/-- On a nontrivial subset `s` (containing at least two distinct elements), the core of a sunflower
is uniquely determined. -/
theorem IsSunflowerWithCore.core_unique {s : Set L} {c c' : L} (hs : IsSunflowerWithCore c s)
    (hs' : IsSunflowerWithCore c' s) (hnt : s.Nontrivial) : c = c' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact (hs hx hy hxy).symm.trans (hs' hx hy hxy)

end SemilatticeInf

section OrderBot

variable {L : Type*} [SemilatticeInf L] [OrderBot L]

/-- In a meet-semilattice with bottom `⊥`, a subset `s` is a sunflower with core `⊥` if and only if
`s` is pairwise disjoint. -/
@[simp, grind =]
theorem isSunflowerWithCore_bot_iff {s : Set L} :
    IsSunflowerWithCore ⊥ s ↔ s.Pairwise Disjoint :=
  forall₄_congr fun _ _ _ _ ↦ forall_congr' fun _ ↦ disjoint_iff.symm

/-- Every pairwise disjoint subset of a meet-semilattice with bottom `⊥` is a sunflower (with core
`⊥`). -/
theorem Pairwise.isSunflower {s : Set L} (hs : s.Pairwise Disjoint) : IsSunflower s :=
  ⟨⊥, isSunflowerWithCore_bot_iff.mpr hs⟩

end OrderBot

section DistribLattice

variable {L : Type*} [DistribLattice L]

/-- In a distributive lattice, joining a fixed element `a` on the left maps a sunflower with core
`c` to a sunflower with core `a ⊔ c`. -/
theorem IsSunflowerWithCore.image_sup_left {s : Set L} {c : L} (hs : IsSunflowerWithCore c s)
    (a : L) : IsSunflowerWithCore (a ⊔ c) ((a ⊔ ·) '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  have hxy : x ≠ y := fun h ↦ hne (congrArg (a ⊔ ·) h)
  rw [← sup_inf_left, hs hx hy hxy]

/-- In a distributive lattice, joining a fixed element `a` on the left preserves sunflowers. -/
theorem IsSunflower.image_sup_left {s : Set L} (hs : IsSunflower s) (a : L) :
    IsSunflower ((a ⊔ ·) '' s) :=
  let ⟨c, hc⟩ := hs
  ⟨a ⊔ c, hc.image_sup_left a⟩

end DistribLattice

section GeneralizedBooleanAlgebra

variable {L : Type*} [GeneralizedBooleanAlgebra L]

/-- In a generalized Boolean algebra, if `c ≤ x` for every `x ∈ s`, then `s` is a sunflower with
core `c` if and only if the petals `x \ c` for `x ∈ s` are pairwise disjoint. -/
theorem isSunflowerWithCore_iff_pairwise_disjoint_sdiff {s : Set L} {c : L}
    (hc : ∀ x ∈ s, c ≤ x) :
    IsSunflowerWithCore c s ↔ s.Pairwise fun x y ↦ Disjoint (x \ c) (y \ c) := by
  refine ⟨fun hs x hx y hy hxy ↦ ?_, fun hd x hx y hy hxy ↦ ?_⟩
  · change Disjoint (x \ c) (y \ c)
    rw [disjoint_iff, ← inf_sdiff, hs hx hy hxy]
    exact _root_.sdiff_self
  · have hle : x ⊓ y ≤ c := sdiff_eq_bot_iff.mp (inf_sdiff.trans (disjoint_iff.mp (hd hx hy hxy)))
    exact le_antisymm hle (le_inf (hc x hx) (hc y hy))

end GeneralizedBooleanAlgebra

section PointInsertion

variable {α : Type*} [DecidableEq α]

/-- Inserting an element `a` into every member of a `Finset` sunflower with core `C` produces a
sunflower with core `insert a C` (holding unconditionally even without requiring `a ∉ B`). -/
theorem IsSunflowerWithCore.image_insert {a : α} {𝒮' : Finset (Finset α)} {C : Finset α}
    (hC : IsSunflowerWithCore C (𝒮' : Set (Finset α))) :
    IsSunflowerWithCore (insert a C) ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α))
      := by
  rw [_root_.Finset.coe_image]
  rintro _ ⟨B₁, hB₁, rfl⟩ _ ⟨B₂, hB₂, rfl⟩ hne
  have hB₁₂ : B₁ ≠ B₂ := fun h ↦ hne (congrArg (insert a) h)
  change insert a B₁ ∩ insert a B₂ = insert a C
  have hcap : B₁ ∩ B₂ = C := hC hB₁ hB₂ hB₁₂
  rw [← _root_.Finset.insert_inter_distrib, hcap]

/-- Inserting an element `a` into every member of a `Finset` sunflower preserves the sunflower
property. -/
theorem IsSunflower.image_insert {a : α} {𝒮' : Finset (Finset α)}
    (h𝒮' : IsSunflower (𝒮' : Set (Finset α))) :
    IsSunflower ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α)) :=
  let ⟨C, hC⟩ := h𝒮'
  ⟨insert a C, hC.image_insert⟩

end PointInsertion

section GeneralizedBooleanAlgebra

variable {L : Type*} [GeneralizedBooleanAlgebra L]

/-- A subset `s` of a generalized Boolean algebra `L` is a *proper sunflower with core `c`* if it
is a sunflower with core `c` (`x ⊓ y = c` for all distinct `x, y ∈ s`) and every petal `x \ c` is
non-bottom (`x \ c ≠ ⊥`). -/
@[expose]
def IsProperSunflowerWithCore (c : L) (s : Set L) : Prop :=
  IsSunflowerWithCore c s ∧ ∀ x ∈ s, x \ c ≠ ⊥

/-- Definitional equality unfolding `Sunflower.IsProperSunflowerWithCore`. -/
theorem isProperSunflowerWithCore_def (c : L) (s : Set L) :
    IsProperSunflowerWithCore c s = (IsSunflowerWithCore c s ∧ ∀ x ∈ s, x \ c ≠ ⊥) := by
  rfl

/-- Elementwise characterization of `Sunflower.IsProperSunflowerWithCore`. -/
@[grind =]
theorem isProperSunflowerWithCore_iff {c : L} {s : Set L} :
    IsProperSunflowerWithCore c s ↔
      (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c) ∧ ∀ x ∈ s, x \ c ≠ ⊥ := by
  rw [isProperSunflowerWithCore_def, isSunflowerWithCore_iff]

/-- A subset `s` of a generalized Boolean algebra `L` is a *proper sunflower* if there exists a
core `c : L` such that `s` is a proper sunflower with core `c`. -/
def IsProperSunflower (s : Set L) : Prop :=
  ∃ c : L, IsProperSunflowerWithCore c s

/-- Definitional equality unfolding `Sunflower.IsProperSunflower`. -/
theorem isProperSunflower_def (s : Set L) :
    IsProperSunflower s = ∃ c : L, IsProperSunflowerWithCore c s := by
  rfl

/-- Elementwise characterization of `Sunflower.IsProperSunflower`. -/
@[grind =]
theorem isProperSunflower_iff {s : Set L} :
    IsProperSunflower s ↔
      ∃ c : L, (∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ s → x ≠ y → x ⊓ y = c) ∧ ∀ x ∈ s, x \ c ≠ ⊥ := by
  rw [isProperSunflower_def]
  exact exists_congr fun _ ↦ isProperSunflowerWithCore_iff

/-- A proper sunflower with core `c` is in particular a sunflower with core `c`. -/
theorem IsProperSunflowerWithCore.isSunflowerWithCore {c : L} {s : Set L}
    (hs : IsProperSunflowerWithCore c s) : IsSunflowerWithCore c s :=
  hs.1

/-- Every proper sunflower is a sunflower. -/
theorem IsProperSunflower.isSunflower {s : Set L} (hs : IsProperSunflower s) : IsSunflower s := by
  obtain ⟨c, hc⟩ := hs
  exact isSunflower_iff.mpr ⟨c, isSunflowerWithCore_iff.mp hc.1⟩

/-- Every element of a proper sunflower with core `c` is non-bottom. -/
theorem IsProperSunflowerWithCore.ne_bot_of_mem {c : L} {s : Set L}
    (hs : IsProperSunflowerWithCore c s) {x : L} (hx : x ∈ s) : x ≠ ⊥ := by
  intro hbot
  apply hs.2 x hx
  simp [hbot]

/-- Every element of a proper sunflower is non-bottom. -/
theorem IsProperSunflower.ne_bot_of_mem {s : Set L} (hs : IsProperSunflower s) {x : L}
    (hx : x ∈ s) : x ≠ ⊥ :=
  let ⟨_, hc⟩ := hs
  hc.ne_bot_of_mem hx

/-- The empty set is a proper sunflower with any core `c`. -/
@[simp, grind ←]
theorem isProperSunflowerWithCore_empty (c : L) : IsProperSunflowerWithCore c (∅ : Set L) :=
  ⟨isSunflowerWithCore_empty c, fun _ hx ↦ hx.elim⟩

/-- The empty set in any generalized Boolean algebra is a proper sunflower. -/
@[simp]
theorem isProperSunflower_empty : IsProperSunflower (∅ : Set L) :=
  ⟨⊥, isProperSunflowerWithCore_empty ⊥⟩

/-- A singleton `{x}` is a proper sunflower with core `c` if and only if `x \ c ≠ ⊥`. -/
@[simp, grind =]
theorem isProperSunflowerWithCore_singleton (c x : L) :
    IsProperSunflowerWithCore c ({x} : Set L) ↔ x \ c ≠ ⊥ := by
  simp [isProperSunflowerWithCore_def]

/-- A singleton `{x}` in a generalized Boolean algebra is a proper sunflower if and only if
`x ≠ ⊥`. -/
@[simp]
theorem isProperSunflower_singleton (x : L) : IsProperSunflower ({x} : Set L) ↔ x ≠ ⊥ := by
  refine ⟨fun h ↦ h.ne_bot_of_mem rfl, fun hx ↦ ⟨⊥, ?_⟩⟩
  simp [hx]

/-- Being a proper sunflower with core `c` is downward closed under set inclusion. -/
@[gcongr]
theorem IsProperSunflowerWithCore.mono {s t : Set L} {c : L} (hst : t ⊆ s)
    (hs : IsProperSunflowerWithCore c s) : IsProperSunflowerWithCore c t :=
  ⟨hs.1.mono hst, fun x hx ↦ hs.2 x (hst hx)⟩

/-- Being a proper sunflower is downward closed under set inclusion. -/
@[gcongr]
theorem IsProperSunflower.mono {s t : Set L} (hst : t ⊆ s) (hs : IsProperSunflower s) :
    IsProperSunflower t :=
  let ⟨c, hc⟩ := hs
  ⟨c, hc.mono hst⟩

/-- In a generalized Boolean algebra, `s` is a proper sunflower with core `⊥` if and only if `s`
is pairwise disjoint and contains no `⊥`. -/
@[grind =]
theorem isProperSunflowerWithCore_bot_iff {s : Set L} :
    IsProperSunflowerWithCore ⊥ s ↔ s.Pairwise Disjoint ∧ ∀ x ∈ s, x ≠ ⊥ := by
  simp [isProperSunflowerWithCore_def]

/-- In a generalized Boolean algebra, if `c ≤ x` for all `x ∈ s`, then `s` is a proper sunflower
with core `c` if and only if the petals `x \ c` are pairwise disjoint and non-bottom. -/
theorem isProperSunflowerWithCore_iff_pairwise_disjoint_sdiff {s : Set L} {c : L}
    (hc : ∀ x ∈ s, c ≤ x) :
    IsProperSunflowerWithCore c s ↔
      (s.Pairwise fun x y ↦ Disjoint (x \ c) (y \ c)) ∧ ∀ x ∈ s, x \ c ≠ ⊥ := by
  rw [isProperSunflowerWithCore_def, isSunflowerWithCore_iff_pairwise_disjoint_sdiff hc]

end GeneralizedBooleanAlgebra

end Sunflower

namespace Finset

open _root_.Finset

section MaxDisjoint

variable {α : Type*}

/-- Every finite set family `𝒢` admits a maximum-cardinality pairwise disjoint subfamily `𝒟 ⊆ 𝒢`. -/
private lemma exists_max_pairwiseDisjoint_subset (𝒢 : Finset (Finset α)) :
    ∃ 𝒟 ⊆ 𝒢, (𝒟 : Set (Finset α)).Pairwise Disjoint ∧
      ∀ 𝒟' ⊆ 𝒢, (𝒟' : Set (Finset α)).Pairwise Disjoint → #𝒟' ≤ #𝒟 := by
  classical
  let candidates : Finset (Finset (Finset α)) :=
    {𝒟 ∈ 𝒢.powerset | (𝒟 : Set (Finset α)).Pairwise Disjoint}
  have hne : candidates.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨empty_mem_powerset 𝒢, by simp⟩⟩
  obtain ⟨𝒟, h𝒟, hmax⟩ := exists_max_image candidates card hne
  obtain ⟨h𝒟_sub, h𝒟_disj⟩ := mem_filter.mp h𝒟
  exact ⟨𝒟, mem_powerset.mp h𝒟_sub, h𝒟_disj,
    fun 𝒟' h𝒟'_sub h𝒟'_disj ↦ hmax 𝒟' (mem_filter.mpr ⟨mem_powerset.mpr h𝒟'_sub, h𝒟'_disj⟩)⟩

end MaxDisjoint

section ErdosRado

variable {α : Type*} [DecidableEq α]

/-- Inserting a fresh element `a` not belonging to any member `B ∈ 𝒮'` is injective on `𝒮'` and
therefore preserves the cardinality of the family. -/
theorem card_image_insert_of_notMem {a : α} {𝒮' : Finset (Finset α)}
    (ha : ∀ B ∈ 𝒮', a ∉ B) : #(𝒮'.image (insert a)) = #𝒮' := by
  refine card_image_of_injOn fun B₁ hB₁ B₂ hB₂ hins ↦ ?_
  have h₁ : (insert a B₁).erase a = B₁ := erase_insert (ha B₁ hB₁)
  have h₂ : (insert a B₂).erase a = B₂ := erase_insert (ha B₂ hB₂)
  exact h₁.symm.trans ((congrArg (·.erase a) hins).trans h₂)

/-- If `ℱ` contains no `p`-sunflower, then every pairwise disjoint subfamily `ℰ ⊆ ℱ` has
cardinality strictly less than `p`. -/
private lemma card_lt_of_pairwiseDisjoint_of_not_exists_sunflower {ℱ ℰ : Finset (Finset α)} {p : ℕ}
    (hno : ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)))
    (hℰℱ : ℰ ⊆ ℱ) (hℰ : (ℰ : Set (Finset α)).Pairwise Disjoint) : #ℰ < p := by
  by_contra! hpℰ
  obtain ⟨𝒮, h𝒮ℰ, h𝒮_card⟩ := exists_subset_card_eq hpℰ
  exact hno ⟨𝒮, h𝒮ℰ.trans hℰℱ, h𝒮_card,
    Sunflower.Pairwise.isSunflower (hℰ.mono (coe_subset.mpr h𝒮ℰ))⟩

/-- In the inductive step of Erdős–Rado (`3 ≤ p`), whether `∅ ∈ ℱ` or `∅ ∉ ℱ`, any pairwise
disjoint subfamily `𝒟 ⊆ ℱ.erase ∅` satisfies
`#𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) < #(ℱ.erase ∅)`. -/
private lemma mul_card_lt_card_erase_empty {ℱ 𝒟 : Finset (Finset α)} {k p : ℕ}
    (hp : 3 ≤ p) (hcard : (p - 1) ^ (k + 1) * (k + 1).factorial < #ℱ)
    (hno : ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)))
    (h𝒟 : 𝒟 ⊆ ℱ.erase ∅) (h𝒟_disj : (𝒟 : Set (Finset α)).Pairwise Disjoint) :
    #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) < #(ℱ.erase ∅) := by
  have hident : (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) =
      (p - 1) ^ (k + 1) * (k + 1).factorial := by
    rw [Nat.pow_succ, Nat.factorial_succ]
    ac_rfl
  by_cases hempty : ∅ ∈ ℱ
  · have hnotMem : ∅ ∉ 𝒟 := fun h ↦ (mem_erase.mp (h𝒟 h)).1 rfl
    have hins_sub : insert ∅ 𝒟 ⊆ ℱ :=
      insert_subset_iff.mpr ⟨hempty, h𝒟.trans (erase_subset ∅ ℱ)⟩
    have hins_disj : ((insert ∅ 𝒟 : Finset (Finset α)) : Set (Finset α)).Pairwise Disjoint := by
      rw [coe_insert]
      exact _root_.Set.pairwise_insert_of_symm.mpr
        ⟨h𝒟_disj, fun _ _ _ ↦ disjoint_bot_left⟩
    have hlt_ins : #(insert ∅ 𝒟) < p :=
      card_lt_of_pairwiseDisjoint_of_not_exists_sunflower hno hins_sub hins_disj
    rw [card_insert_of_notMem hnotMem] at hlt_ins
    have h𝒟_lt : #𝒟 < p - 1 := by omega
    have hpos : 0 < (k + 1) * ((p - 1) ^ k * k.factorial) :=
      Nat.mul_pos (Nat.succ_pos k)
        (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos k))
    have hstrict : #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) <
        (p - 1) ^ (k + 1) * (k + 1).factorial := by
      calc #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial)
        _ = #𝒟 * ((k + 1) * ((p - 1) ^ k * k.factorial)) := Nat.mul_assoc _ _ _
        _ < (p - 1) * ((k + 1) * ((p - 1) ^ k * k.factorial)) :=
          Nat.mul_lt_mul_of_pos_right h𝒟_lt hpos
        _ = (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) := (Nat.mul_assoc _ _ _).symm
        _ = (p - 1) ^ (k + 1) * (k + 1).factorial := hident
    have hcard_erase : (p - 1) ^ (k + 1) * (k + 1).factorial ≤ #(ℱ.erase ∅) := by
      have her := card_erase_add_one hempty
      omega
    exact hstrict.trans_le hcard_erase
  · rw [erase_eq_of_notMem hempty]
    have h𝒟_lt : #𝒟 < p :=
      card_lt_of_pairwiseDisjoint_of_not_exists_sunflower hno (h𝒟.trans (erase_subset ∅ ℱ)) h𝒟_disj
    have h𝒟_le : #𝒟 ≤ p - 1 := by omega
    calc #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial)
      _ ≤ (p - 1) * (k + 1) * ((p - 1) ^ k * k.factorial) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h𝒟_le)
      _ = (p - 1) ^ (k + 1) * (k + 1).factorial := hident
      _ < #ℱ := hcard

/-- Every nonempty set `A ∈ ℱ₁` intersects the union `𝒟.biUnion id` of a maximum-cardinality
pairwise disjoint subfamily `𝒟 ⊆ ℱ₁`. -/
private lemma exists_mem_biUnion_of_max_pairwiseDisjoint {ℱ₁ 𝒟 : Finset (Finset α)}
    (hne : ∀ A ∈ ℱ₁, A ≠ ∅) (h𝒟 : 𝒟 ⊆ ℱ₁)
    (h𝒟_disj : (𝒟 : Set (Finset α)).Pairwise Disjoint)
    (h𝒟_max : ∀ 𝒟' ⊆ ℱ₁, (𝒟' : Set (Finset α)).Pairwise Disjoint → #𝒟' ≤ #𝒟)
    {A : Finset α} (hA : A ∈ ℱ₁) : ∃ x ∈ 𝒟.biUnion id, x ∈ A := by
  by_cases hA𝒟 : A ∈ 𝒟
  · obtain ⟨x, hxA⟩ := nonempty_iff_ne_empty.mpr (hne A hA)
    exact ⟨x, mem_biUnion.mpr ⟨A, hA𝒟, hxA⟩, hxA⟩
  · have hnot_all : ¬ ∀ B ∈ 𝒟, Disjoint A B := by
      intro hall
      have hins_sub : insert A 𝒟 ⊆ ℱ₁ := insert_subset_iff.mpr ⟨hA, h𝒟⟩
      have hins_disj : ((insert A 𝒟 : Finset (Finset α)) : Set (Finset α)).Pairwise Disjoint := by
        rw [coe_insert]
        exact _root_.Set.pairwise_insert_of_symm.mpr
          ⟨h𝒟_disj, fun B hB _ ↦ hall B hB⟩
      have hle := h𝒟_max (insert A 𝒟) hins_sub hins_disj
      rw [card_insert_of_notMem hA𝒟] at hle
      omega
    push Not at hnot_all
    obtain ⟨B, hB, hAB⟩ := hnot_all
    obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp hAB
    exact ⟨x, mem_biUnion.mpr ⟨B, hB, hxB⟩, hxA⟩

/-- Pigeonhole covering step: if every `A ∈ ℱ₁` meets `𝒟.biUnion id`, each `B ∈ 𝒟` has size at most
`k + 1`, and `#𝒟 * (k + 1) * M < #ℱ₁`, then some element `x₀ ∈ 𝒟.biUnion id` lies in strictly more
than `M` members of `ℱ₁`. -/
private lemma exists_mem_lt_card_filter_mem {ℱ₁ 𝒟 : Finset (Finset α)} {k M : ℕ}
    (hk : ∀ B ∈ 𝒟, #B ≤ k + 1)
    (hhit : ∀ A ∈ ℱ₁, ∃ x ∈ 𝒟.biUnion id, x ∈ A)
    (hbound : #𝒟 * (k + 1) * M < #ℱ₁) :
    ∃ x₀ ∈ 𝒟.biUnion id, M < #{A ∈ ℱ₁ | x₀ ∈ A} := by
  let U : Finset α := 𝒟.biUnion id
  have hU_card : #U ≤ #𝒟 * (k + 1) := by
    calc #(𝒟.biUnion id)
      _ ≤ ∑ B ∈ 𝒟, #B := card_biUnion_le
      _ ≤ ∑ _B ∈ 𝒟, (k + 1) := sum_le_sum fun B hB ↦ hk B hB
      _ = #𝒟 * (k + 1) := by simp
  have hcov : ℱ₁ ⊆ U.biUnion fun x ↦ {A ∈ ℱ₁ | x ∈ A} := by
    intro A hA
    obtain ⟨x, hxU, hxA⟩ := hhit A hA
    exact mem_biUnion.mpr ⟨x, hxU, mem_filter.mpr ⟨hA, hxA⟩⟩
  have hsum : #U * M < ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A} := by
    calc #U * M
      _ ≤ #𝒟 * (k + 1) * M := Nat.mul_le_mul_right M hU_card
      _ < #ℱ₁ := hbound
      _ ≤ #(U.biUnion fun x ↦ {A ∈ ℱ₁ | x ∈ A}) := card_le_card hcov
      _ ≤ ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A} := card_biUnion_le
  by_contra! hall
  have hle : ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A} ≤ #U * M := by
    calc ∑ x ∈ U, #{A ∈ ℱ₁ | x ∈ A}
      _ ≤ ∑ _x ∈ U, M := sum_le_sum hall
      _ = #U * M := by simp
  omega

/-- Inductive core of the Erdős–Rado sunflower lemma in the non-degenerate regime `3 ≤ p`. -/
private lemma exists_sunflower_of_three_le {k p : ℕ} (hp : 3 ≤ p) :
    ∀ {ℱ : Finset (Finset α)}, (∀ A ∈ ℱ, #A ≤ k) →
      (p - 1) ^ k * k.factorial < #ℱ →
      ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  induction k with
  | zero =>
    intro ℱ hk hcard
    have hsub : ℱ ⊆ {∅} := fun A hA ↦
      mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hk A hA)))
    have hle : #ℱ ≤ 1 := (card_le_card hsub).trans (by simp)
    simp only [pow_zero, Nat.factorial_zero, mul_one] at hcard
    omega
  | succ k ih =>
    intro ℱ hk hcard
    by_contra hno
    let ℱ₁ : Finset (Finset α) := ℱ.erase ∅
    obtain ⟨𝒟, h𝒟, h𝒟_disj, h𝒟_max⟩ := exists_max_pairwiseDisjoint_subset ℱ₁
    have hbound : #𝒟 * (k + 1) * ((p - 1) ^ k * k.factorial) < #ℱ₁ :=
      mul_card_lt_card_erase_empty hp hcard hno h𝒟 h𝒟_disj
    have hhit : ∀ A ∈ ℱ₁, ∃ x ∈ 𝒟.biUnion id, x ∈ A :=
      fun _ hA ↦ exists_mem_biUnion_of_max_pairwiseDisjoint
        (fun _ hB ↦ ne_of_mem_erase hB) h𝒟 h𝒟_disj h𝒟_max hA
    obtain ⟨x₀, -, hx₀_lt⟩ := exists_mem_lt_card_filter_mem
      (fun B hB ↦ hk B (mem_of_mem_erase (h𝒟 hB))) hhit hbound
    let 𝒢 : Finset (Finset α) := {A ∈ ℱ₁ | x₀ ∈ A}
    let ℱ' : Finset (Finset α) := 𝒢.image (·.erase x₀)
    have h𝒢_inj : _root_.Set.InjOn (fun A : Finset α ↦ A.erase x₀) 𝒢 := by
      intro A₁ hA₁ A₂ hA₂ (her : A₁.erase x₀ = A₂.erase x₀)
      have hx₁ : x₀ ∈ A₁ := (mem_filter.mp hA₁).2
      have hx₂ : x₀ ∈ A₂ := (mem_filter.mp hA₂).2
      rw [← insert_erase hx₁, her, insert_erase hx₂]
    have hℱ'_card : (p - 1) ^ k * k.factorial < #ℱ' := by
      rwa [card_image_of_injOn h𝒢_inj]
    have hℱ'_le : ∀ B ∈ ℱ', #B ≤ k := by
      intro B hB
      obtain ⟨A, hA𝒢, rfl⟩ := mem_image.mp hB
      obtain ⟨hAℱ₁, hx₀A⟩ := mem_filter.mp hA𝒢
      have hAle : #A ≤ k + 1 := hk A (mem_of_mem_erase hAℱ₁)
      rw [card_erase_of_mem hx₀A]
      omega
    obtain ⟨𝒮', h𝒮'ℱ', h𝒮'_card, h𝒮'_sun⟩ := ih hℱ'_le hℱ'_card
    have hx₀_notMem : ∀ B ∈ 𝒮', x₀ ∉ B := by
      intro B hB
      obtain ⟨A, -, rfl⟩ := mem_image.mp (h𝒮'ℱ' hB)
      exact notMem_erase x₀ A
    have h𝒮_sub : 𝒮'.image (insert x₀) ⊆ ℱ := by
      intro C hC
      obtain ⟨B, hB𝒮', rfl⟩ := mem_image.mp hC
      obtain ⟨A, hA𝒢, rfl⟩ := mem_image.mp (h𝒮'ℱ' hB𝒮')
      obtain ⟨hAℱ₁, hx₀A⟩ := mem_filter.mp hA𝒢
      rw [insert_erase hx₀A]
      exact mem_of_mem_erase hAℱ₁
    exact hno ⟨𝒮'.image (insert x₀), h𝒮_sub,
      (card_image_insert_of_notMem hx₀_notMem).trans h𝒮'_card,
      Sunflower.IsSunflower.image_insert h𝒮'_sun⟩

/-- **Erdős–Rado Sunflower Lemma**: for any ground type `α` with decidable equality and any finite
family `ℱ : Finset (Finset α)` whose members have cardinality at most `k`, if
`(p - 1) ^ k * k.factorial < #ℱ` (with saturating subtraction on `ℕ`), then `ℱ` contains a
sunflower `𝒮 ⊆ ℱ` of cardinality `#𝒮 = p`. -/
theorem exists_sunflower_of_card_lt {ℱ : Finset (Finset α)} {k p : ℕ}
    (hk : ∀ A ∈ ℱ, #A ≤ k) (hcard : (p - 1) ^ k * k.factorial < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  rcases p with _ | _ | _ | p'
  · exact ⟨∅, empty_subset ℱ, card_empty, by simp⟩
  · obtain ⟨A, hA⟩ := card_pos.mp (Nat.zero_lt_of_lt hcard)
    exact ⟨{A}, singleton_subset_iff.mpr hA, card_singleton A, by simp⟩
  · have h1 : 1 < #ℱ := by
      calc 1 ≤ k.factorial := Nat.factorial_pos k
        _ = (2 - 1) ^ k * k.factorial := by simp
        _ < #ℱ := hcard
    obtain ⟨A₁, A₂, hA₁, hA₂, hA₁₂⟩ := one_lt_card_iff.mp h1
    refine ⟨{A₁, A₂}, insert_subset_iff.mpr ⟨hA₁, singleton_subset_iff.mpr hA₂⟩,
      card_pair hA₁₂, ?_⟩
    rw [coe_insert, coe_singleton]
    exact Sunflower.isSunflower_pair A₁ A₂
  · exact exists_sunflower_of_three_le (by omega) hk hcard

/-- **Uniform Erdős–Rado Sunflower Lemma**: every `k`-uniform finite family `ℱ : Finset (Finset α)`
satisfying `(p - 1) ^ k * k.factorial < #ℱ` contains a sunflower `𝒮 ⊆ ℱ` of cardinality `p`. -/
theorem exists_sunflower_of_sized_of_card_lt {ℱ : Finset (Finset α)} {k p : ℕ}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hcard : (p - 1) ^ k * k.factorial < #ℱ) :
    ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset α)) :=
  exists_sunflower_of_card_lt (fun _ hA ↦ (hℱ hA).le) hcard

end ErdosRado

section PartiteTransversal

/-- The graph `{(i, f i) | i : Fin k}` of a function `f : Fin k → Fin m`, viewed as a `k`-element
transversal in `Fin k × Fin m`. -/
def partiteTransversalGraph {k m : ℕ} (f : Fin k → Fin m) : Finset (Fin k × Fin m) :=
  univ.image fun i : Fin k ↦ (i, f i)

/-- Definitional equality unfolding `Finset.partiteTransversalGraph`. -/
theorem partiteTransversalGraph_def {k m : ℕ} (f : Fin k → Fin m) :
    partiteTransversalGraph f = univ.image fun i : Fin k ↦ (i, f i) := by
  rfl

/-- Membership in `Finset.partiteTransversalGraph f` holds if and only if the second coordinate
equals `f` evaluated at the first coordinate. -/
@[simp, grind =]
theorem mem_partiteTransversalGraph {k m : ℕ} {f : Fin k → Fin m} {x : Fin k × Fin m} :
    x ∈ partiteTransversalGraph f ↔ x.2 = f x.1 := by
  rw [partiteTransversalGraph_def, mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    rfl
  · intro hx
    exact ⟨x.1, mem_univ x.1, Prod.ext rfl hx.symm⟩

/-- Every transversal graph `Finset.partiteTransversalGraph f` has cardinality `k`. -/
@[simp]
theorem card_partiteTransversalGraph {k m : ℕ} (f : Fin k → Fin m) :
    #(partiteTransversalGraph f) = k := by
  rw [partiteTransversalGraph_def, card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h,
    card_univ, Fintype.card_fin]

/-- A function `f : Fin k → Fin m` is uniquely determined by its transversal graph. -/
theorem partiteTransversalGraph_injective {k m : ℕ} :
    Function.Injective (partiteTransversalGraph (k := k) (m := m)) := by
  intro f g hfg
  funext i
  have hi : (i, f i) ∈ partiteTransversalGraph g := hfg ▸ mem_partiteTransversalGraph.mpr rfl
  exact mem_partiteTransversalGraph.mp hi

/-- The complete `k`-partite transversal family `{partiteTransversalGraph f | f : Fin k → Fin m}`
on `Fin k × Fin m`. -/
def partiteTransversalFamily (k m : ℕ) : Finset (Finset (Fin k × Fin m)) :=
  univ.image partiteTransversalGraph

/-- Definitional equality unfolding `Finset.partiteTransversalFamily`. -/
theorem partiteTransversalFamily_def (k m : ℕ) :
    partiteTransversalFamily k m = univ.image partiteTransversalGraph := by
  rfl

/-- Membership characterization for `Finset.partiteTransversalFamily k m`. -/
@[simp, grind =]
theorem mem_partiteTransversalFamily {k m : ℕ} {A : Finset (Fin k × Fin m)} :
    A ∈ partiteTransversalFamily k m ↔ ∃ f : Fin k → Fin m, partiteTransversalGraph f = A := by
  simp [partiteTransversalFamily_def]

/-- Every member of `Finset.partiteTransversalFamily k m` has cardinality `k`. -/
theorem sized_partiteTransversalFamily (k m : ℕ) :
    (partiteTransversalFamily k m : Set (Finset (Fin k × Fin m))).Sized k := by
  rintro A hA
  obtain ⟨f, rfl⟩ := mem_partiteTransversalFamily.mp hA
  exact card_partiteTransversalGraph f

/-- The complete `k`-partite transversal family on `Fin k × Fin m` has cardinality `m ^ k`. -/
@[simp]
theorem card_partiteTransversalFamily (k m : ℕ) : #(partiteTransversalFamily k m) = m ^ k := by
  rw [partiteTransversalFamily_def, card_image_of_injective _ partiteTransversalGraph_injective,
    card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- **Partite Transversal Lower Bound**: for `1 ≤ k`, the complete `k`-partite transversal family
`Finset.partiteTransversalFamily k m` of cardinality `m ^ k` contains no sunflower of cardinality
`m + 1`. -/
theorem not_exists_sunflower_partiteTransversalFamily {k m : ℕ} (hk : 1 ≤ k) :
    ¬ ∃ 𝒮 ⊆ partiteTransversalFamily k m,
      #𝒮 = m + 1 ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin k × Fin m))) := by
  rintro ⟨𝒮, h𝒮_sub, h𝒮_card, C, hC⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hle : #𝒮 ≤ 0 := by
      calc #𝒮 ≤ #(partiteTransversalFamily k 0) := card_le_card h𝒮_sub
        _ = 0 ^ k := card_partiteTransversalFamily k 0
        _ = 0 := Nat.zero_pow (by omega)
    omega
  · have h1 : 1 < #𝒮 := by omega
    obtain ⟨A₁, A₂, hA₁, hA₂, hA₁₂⟩ := one_lt_card_iff.mp h1
    have hCA₁ : C ⊆ A₁ := by
      have hcap : A₁ ∩ A₂ = C := hC hA₁ hA₂ hA₁₂
      exact hcap ▸ inter_subset_left
    have hnot_sub : ¬ A₁ ⊆ C := by
      intro hA₁C
      have hCA₂ : C ⊆ A₂ := by
        have hcap : A₁ ∩ A₂ = C := hC hA₁ hA₂ hA₁₂
        exact hcap ▸ inter_subset_right
      have hcard₁ : #A₁ = k := sized_partiteTransversalFamily k m (h𝒮_sub hA₁)
      have hcard₂ : #A₂ = k := sized_partiteTransversalFamily k m (h𝒮_sub hA₂)
      exact hA₁₂ (eq_of_subset_of_card_le (hA₁C.trans hCA₂) (by omega))
    obtain ⟨x₀, hx₀A₁, hx₀C⟩ := not_subset.mp hnot_sub
    obtain ⟨f₁, rfl⟩ := mem_partiteTransversalFamily.mp (h𝒮_sub hA₁)
    let i₀ : Fin k := x₀.1
    have hno_coord : ∀ y : Fin m, (i₀, y) ∉ C := by
      intro y hyC
      have hyf₁ : y = f₁ i₀ := mem_partiteTransversalGraph.mp (hCA₁ hyC)
      have hx₀_eq : (i₀, y) = x₀ :=
        Prod.ext rfl (hyf₁.trans (mem_partiteTransversalGraph.mp hx₀A₁).symm)
      exact hx₀C (hx₀_eq ▸ hyC)
    let ℐ : Finset (Fin k → Fin m) := {f ∈ univ | partiteTransversalGraph f ∈ 𝒮}
    have hℐ_img : ℐ.image partiteTransversalGraph = 𝒮 := by
      ext A
      simp only [mem_image, mem_filter, mem_univ, true_and, ℐ]
      refine ⟨?_, fun hA ↦ ?_⟩
      · rintro ⟨f, hf𝒮, rfl⟩
        exact hf𝒮
      · obtain ⟨f, rfl⟩ := mem_partiteTransversalFamily.mp (h𝒮_sub hA)
        exact ⟨f, hA, rfl⟩
    have hlt_ℐ : #(univ : Finset (Fin m)) < #ℐ := by
      calc #(univ : Finset (Fin m))
        _ = m := by simp
        _ < m + 1 := Nat.lt_succ_self m
        _ = #(ℐ.image partiteTransversalGraph) := by rw [hℐ_img, h𝒮_card]
        _ ≤ #ℐ := card_image_le
    obtain ⟨g, hgℐ, h, hhℐ, hgh, hgh_eval⟩ :=
      exists_ne_map_eq_of_card_lt_of_maps_to hlt_ℐ
        (f := fun f : Fin k → Fin m ↦ f i₀) (fun _ _ ↦ mem_univ _)
    have hg𝒮 : partiteTransversalGraph g ∈ 𝒮 := (mem_filter.mp hgℐ).2
    have hh𝒮 : partiteTransversalGraph h ∈ 𝒮 := (mem_filter.mp hhℐ).2
    have hgh_graph : partiteTransversalGraph g ≠ partiteTransversalGraph h :=
      partiteTransversalGraph_injective.ne hgh
    have hcap_gh : partiteTransversalGraph g ∩ partiteTransversalGraph h = C :=
      hC hg𝒮 hh𝒮 hgh_graph
    have hmem_C : (i₀, g i₀) ∈ C := by
      rw [← hcap_gh, mem_inter]
      exact ⟨mem_partiteTransversalGraph.mpr rfl, mem_partiteTransversalGraph.mpr hgh_eval⟩
    exact hno_coord (g i₀) hmem_C

/-- For every `1 ≤ k` and `1 ≤ p`, there exists a `k`-uniform family on `Fin k × Fin (p - 1)` of
cardinality `(p - 1) ^ k` containing no sunflower of cardinality `p`. -/
theorem exists_sized_card_eq_pow_not_exists_sunflower {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    ∃ ℱ : Finset (Finset (Fin k × Fin (p - 1))),
      (ℱ : Set (Finset (Fin k × Fin (p - 1)))).Sized k ∧
        #ℱ = (p - 1) ^ k ∧
        ¬ ∃ 𝒮 ⊆ ℱ, #𝒮 = p ∧ Sunflower.IsSunflower (𝒮 : Set (Finset (Fin k × Fin (p - 1)))) :=
  ⟨partiteTransversalFamily k (p - 1),
    sized_partiteTransversalFamily k (p - 1),
    card_partiteTransversalFamily k (p - 1),
    Nat.sub_add_cancel hp ▸ not_exists_sunflower_partiteTransversalFamily hk⟩

end PartiteTransversal

section ProperSunflowerFinset

variable {α : Type*} [DecidableEq α]

/-- On `Finset α`, `𝒮` is a proper sunflower with core `C` if and only if it is a sunflower with
core `C` and every petal `A \ C` is nonempty. -/
theorem isProperSunflowerWithCore_iff_sdiff_nonempty {C : Finset α} {𝒮 : Finset (Finset α)} :
    Sunflower.IsProperSunflowerWithCore C (𝒮 : Set (Finset α)) ↔
      Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α)) ∧ ∀ A ∈ 𝒮, (A \ C).Nonempty := by
  rw [Sunflower.isProperSunflowerWithCore_def]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [bot_eq_empty, nonempty_iff_ne_empty]

/-- For a `k`-uniform family `𝒮` with `2 ≤ #𝒮`, any core `C` witnessing `IsSunflowerWithCore`
automatically leaves nonempty petals `A \ C` and therefore witnesses `IsProperSunflowerWithCore`. -/
theorem isProperSunflowerWithCore_of_sized_two_le {k : ℕ} {C : Finset α} {𝒮 : Finset (Finset α)}
    (hsz : (𝒮 : Set (Finset α)).Sized k) (h2 : 2 ≤ #𝒮)
    (hC : Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α))) :
    Sunflower.IsProperSunflowerWithCore C (𝒮 : Set (Finset α)) := by
  rw [isProperSunflowerWithCore_iff_sdiff_nonempty]
  refine ⟨hC, fun A hA ↦ ?_⟩
  obtain ⟨A₁, hA₁, A₂, hA₂, h12⟩ := one_lt_card.mp (by omega : 1 < #𝒮)
  obtain ⟨B, hB, hAB⟩ : ∃ B ∈ 𝒮, B ≠ A := by
    by_cases hAA₁ : A = A₁
    · exact ⟨A₂, hA₂, hAA₁ ▸ h12.symm⟩
    · exact ⟨A₁, hA₁, Ne.symm hAA₁⟩
  have hcap : A ∩ B = C := Sunflower.isSunflowerWithCore_iff.mp hC hA hB hAB.symm
  rw [nonempty_iff_ne_empty]
  intro hemp
  have hAC : A ⊆ C := sdiff_eq_empty_iff_subset.mp hemp
  have hAB_sub : A ⊆ B := hAC.trans (hcap ▸ inter_subset_right)
  have hcard : #B ≤ #A := by rw [hsz hA, hsz hB]
  exact hAB (eq_of_subset_of_card_le hAB_sub hcard).symm

/-- For a `k`-uniform family `𝒮` with `1 ≤ k`, being a proper sunflower is equivalent to being a
sunflower. -/
theorem isProperSunflower_iff_isSunflower_of_sized {k : ℕ} (hk : 1 ≤ k) {𝒮 : Finset (Finset α)}
    (hsz : (𝒮 : Set (Finset α)).Sized k) :
    Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ↔
      Sunflower.IsSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨fun h ↦ Sunflower.IsProperSunflower.isSunflower h, fun hsun ↦ ?_⟩
  obtain ⟨C, hC⟩ := Sunflower.isSunflower_iff.mp hsun
  have hC' : Sunflower.IsSunflowerWithCore C (𝒮 : Set (Finset α)) :=
    Sunflower.isSunflowerWithCore_iff.mpr hC
  rcases Nat.lt_trichotomy #𝒮 1 with h0 | h1 | h2
  · have hemp : 𝒮 = ∅ := card_eq_zero.mp (by omega)
    subst hemp
    simp
  · obtain ⟨A, rfl⟩ := card_eq_one.mp h1
    have hAne : A ≠ ∅ := by
      rw [← nonempty_iff_ne_empty, ← card_pos, hsz (mem_singleton_self A)]
      omega
    rw [coe_singleton, Sunflower.isProperSunflower_singleton]
    exact hAne
  · exact ⟨C, isProperSunflowerWithCore_of_sized_two_le hsz (by omega) hC'⟩

/-- Any pairwise disjoint family `𝒮 : Finset (Finset α)` with `∅ ∉ 𝒮` is a proper sunflower. -/
theorem pairwiseDisjoint_isProperSunflower {𝒮 : Finset (Finset α)}
    (h𝒮 : (𝒮 : Set (Finset α)).PairwiseDisjoint id) (h0 : ∅ ∉ 𝒮) :
    Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨∅, Sunflower.isProperSunflowerWithCore_bot_iff.mpr ⟨h𝒮, fun A hA hbot ↦ ?_⟩⟩
  rw [bot_eq_empty] at hbot
  exact h0 (hbot ▸ hA)

end ProperSunflowerFinset


end Finset

namespace Sunflower

section PointInsertionAndEmbedding

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Inserting an element `a` avoiding every member of `𝒮'` lifts a proper sunflower with core `C`
to a proper sunflower with core `insert a C`. -/
theorem IsProperSunflowerWithCore.image_insert {a : α} {𝒮' : Finset (Finset α)} {C : Finset α}
    (hC : IsProperSunflowerWithCore C (𝒮' : Set (Finset α))) (ha : ∀ B ∈ 𝒮', a ∉ B) :
    IsProperSunflowerWithCore (insert a C)
      ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α)) := by
  rw [Finset.isProperSunflowerWithCore_iff_sdiff_nonempty]
  refine ⟨hC.1.image_insert, fun A hA ↦ ?_⟩
  obtain ⟨B, hB𝒮', rfl⟩ := _root_.Finset.mem_image.mp hA
  obtain ⟨x, hx⟩ := (Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC).2 B hB𝒮'
  rw [_root_.Finset.mem_sdiff] at hx
  have hxa : x ≠ a := fun h ↦ ha B hB𝒮' (h ▸ hx.1)
  exact ⟨x, _root_.Finset.mem_sdiff.mpr ⟨_root_.Finset.mem_insert_of_mem hx.1,
    fun hmem ↦ (_root_.Finset.mem_insert.mp hmem).elim hxa hx.2⟩⟩

/-- Inserting an element `a` avoiding every member of `𝒮'` preserves the proper sunflower
property. -/
theorem IsProperSunflower.image_insert {a : α} {𝒮' : Finset (Finset α)}
    (h𝒮' : IsProperSunflower (𝒮' : Set (Finset α))) (ha : ∀ B ∈ 𝒮', a ∉ B) :
    IsProperSunflower ((𝒮'.image (insert a) : Finset (Finset α)) : Set (Finset α)) :=
  let ⟨C, hC⟩ := h𝒮'
  ⟨insert a C, hC.image_insert ha⟩

/-- Mapping a proper sunflower with core `C` along an injective embedding `f : α ↪ β` yields a
proper sunflower with core `C.map f`. -/
theorem IsProperSunflowerWithCore.image_map_embedding {𝒮 : Finset (Finset α)} {C : Finset α}
    (hC : IsProperSunflowerWithCore C (𝒮 : Set (Finset α))) (f : α ↪ β) :
    IsProperSunflowerWithCore (C.map f)
      ((𝒮.image (_root_.Finset.map f) : Finset (Finset β)) : Set (Finset β)) := by
  rw [Finset.isProperSunflowerWithCore_iff_sdiff_nonempty]
  refine ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, fun A' hA' ↦ ?_⟩
  · rw [_root_.Finset.coe_image]
    rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hne
    have hAB : A ≠ B := fun h ↦ hne (congrArg (_root_.Finset.map f) h)
    change A.map f ∩ B.map f = C.map f
    have hcap : A ∩ B = C := Sunflower.isSunflowerWithCore_iff.mp hC.1 hA hB hAB
    rw [← _root_.Finset.map_inter, hcap]
  · obtain ⟨A, hA, rfl⟩ := _root_.Finset.mem_image.mp hA'
    obtain ⟨x, hx⟩ := (Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC).2 A hA
    rw [← _root_.Finset.map_sdiff]
    exact ⟨f x, _root_.Finset.mem_map_of_mem f hx⟩

/-- Mapping a finite set family along an injective embedding `f : α ↪ β` preserves the proper
sunflower property. -/
theorem IsProperSunflower.image_map_embedding {𝒮 : Finset (Finset α)}
    (h𝒮 : IsProperSunflower (𝒮 : Set (Finset α))) (f : α ↪ β) :
    IsProperSunflower ((𝒮.image (_root_.Finset.map f) : Finset (Finset β)) : Set (Finset β)) :=
  let ⟨C, hC⟩ := h𝒮
  ⟨C.map f, hC.image_map_embedding f⟩

/-- Mapping a finite set family along an injective embedding `f : α ↪ β` preserves and reflects the
proper sunflower property. -/
theorem isProperSunflower_image_map_embedding_iff {𝒮 : Finset (Finset α)} (f : α ↪ β) :
    IsProperSunflower ((𝒮.image (_root_.Finset.map f) : Finset (Finset β)) : Set (Finset β)) ↔
      IsProperSunflower (𝒮 : Set (Finset α)) := by
  refine ⟨?_, fun h𝒮 ↦ Sunflower.IsProperSunflower.image_map_embedding h𝒮 f⟩
  rintro ⟨C', hC'⟩
  let C : Finset α := C'.preimage f f.injective.injOn
  refine ⟨C, Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mpr
    ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, fun A hA ↦ ?_⟩⟩
  · intro A hA B hB hAB
    have hcap : A.map f ∩ B.map f = C' := Sunflower.isSunflowerWithCore_iff.mp hC'.1
      (_root_.Finset.mem_coe.mpr (_root_.Finset.mem_image_of_mem _ hA))
      (_root_.Finset.mem_coe.mpr (_root_.Finset.mem_image_of_mem _ hB))
      (fun h ↦ hAB (_root_.Finset.map_injective f h))
    ext x
    simp only [C, Finset.mem_inter, _root_.Finset.mem_preimage]
    rw [← hcap, Finset.mem_inter, _root_.Finset.mem_map' f, _root_.Finset.mem_map' f]
    exact Finset.mem_inter
  · obtain ⟨y, hy⟩ := (Finset.isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC').2 (A.map f)
      (_root_.Finset.mem_image_of_mem _ hA)
    rw [_root_.Finset.mem_sdiff, _root_.Finset.mem_map] at hy
    obtain ⟨⟨x, hxA, rfl⟩, hyC'⟩ := hy
    exact ⟨x, _root_.Finset.mem_sdiff.mpr ⟨hxA, fun hxC ↦ hyC' (_root_.Finset.mem_preimage.mp hxC)⟩⟩

end PointInsertionAndEmbedding

section Witnesses

/-- Concrete positive sunflower witness over `Finset ℤ`: the `3`-petal family
`{{0, 1}, {0, 2}, {0, 3}}` is a sunflower with core `{0}`. -/
theorem isSunflowerWithCore_int_petals :
    IsSunflowerWithCore {0} (({({0, 1} : Finset ℤ), {0, 2}, {0,
      3}} : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
  rintro A hA B hB hAB
  simp only [_root_.Finset.coe_insert, _root_.Finset.coe_singleton, _root_.Set.mem_insert_iff,
    _root_.Set.mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
  · exact absurd rfl hAB
  · decide
  · decide
  · decide
  · exact absurd rfl hAB
  · decide
  · decide
  · decide
  · exact absurd rfl hAB

/-- Concrete negative `IsSunflowerWithCore` witness over `Finset ℤ`: the `3`-petal family
`{{0, 1}, {0, 2}, {0, 3}}` (whose true core is `{0}`) is *not* a sunflower with core `∅`. -/
theorem not_isSunflowerWithCore_empty_int_petals :
    ¬ IsSunflowerWithCore ∅ (({({0, 1} : Finset ℤ), {0, 2}, {0,
      3}} : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
  intro h
  have hcap : ({0, 1} : Finset ℤ) ∩ {0, 2} = ∅ := h (by simp) (by simp) (by decide)
  exact absurd hcap (by decide)

/-- Non-vacuity witness on the `[Nontrivial]` carrier `Finset ℤ`: there exists a nontrivial family
of finite subsets of `ℤ` that is a sunflower with core `{0}`. -/
theorem exists_nontrivial_finset_int_isSunflower :
    ∃ (𝒮 : Set (Finset ℤ)) (c : Finset ℤ),
      Nontrivial (Finset ℤ) ∧ 𝒮.Nontrivial ∧ IsSunflowerWithCore c 𝒮 ∧ IsSunflower 𝒮 := by
  refine ⟨(({({0, 1} : Finset ℤ), {0, 2}, {0, 3}} : Finset (Finset ℤ)) : Set (Finset ℤ)), {0},
    ⟨∅, {0}, by decide⟩, ⟨{0, 1}, by simp, {0, 2}, by simp, by decide⟩,
    Sunflower.isSunflowerWithCore_int_petals, ⟨{0}, Sunflower.isSunflowerWithCore_int_petals⟩⟩

/-- Concrete negative sunflower witness over `Finset ℤ`: the `2`-uniform triangle family
`{{0, 1}, {1, 2}, {0, 3}}` is *not* a sunflower because `{0, 1} ∩ {1, 2} = {1}` whereas
`{0, 1} ∩ {0, 3} = {0}`. -/
theorem not_isSunflower_int_triangle :
    ¬ IsSunflower (({({0, 1} : Finset ℤ), {1, 2}, {0,
      3}} : Finset (Finset ℤ)) : Set (Finset ℤ)) := by
  rintro ⟨c, hc⟩
  have h₁ : ({0, 1} : Finset ℤ) ∩ {1, 2} = c :=
    hc (by simp) (by simp) (by decide)
  have h₂ : ({0, 1} : Finset ℤ) ∩ {0, 3} = c :=
    hc (by simp) (by simp) (by decide)
  have hneq : (({0, 1} : Finset ℤ) ∩ {1, 2}) ≠ ({0, 1} : Finset ℤ) ∩ {0, 3} := by decide
  exact hneq (h₁.trans h₂.symm)

/-- Non-tautology witness on the `[Nontrivial]` carrier `Finset ℤ`: there exists a nontrivial
family of finite subsets of `ℤ` that is not a sunflower. -/
theorem exists_nontrivial_finset_int_not_isSunflower :
    ∃ 𝒮 : Set (Finset ℤ), Nontrivial (Finset ℤ) ∧ 𝒮.Nontrivial ∧ ¬ IsSunflower 𝒮 :=
  ⟨(({({0, 1} : Finset ℤ), {1, 2}, {0, 3}} : Finset (Finset ℤ)) : Set (Finset ℤ)),
    ⟨∅, {0}, by decide⟩, ⟨{0, 1}, by simp, {1, 2}, by simp, by decide⟩,
    Sunflower.not_isSunflower_int_triangle⟩

end Witnesses

end Sunflower

namespace Finset

open _root_.Finset

section SunflowerNum

variable {α : Type*} [DecidableEq α]

/-- The sunflower number `s(ℱ)` of a finite set family `ℱ`: the maximum cardinality of a proper
sunflower subfamily `𝒮 ⊆ ℱ`. -/
noncomputable def sunflowerNum (ℱ : Finset (Finset α)) : ℕ :=
  sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m}

/-- Definitional equality unfolding `Finset.sunflowerNum`. -/
theorem sunflowerNum_def (ℱ : Finset (Finset α)) :
    sunflowerNum ℱ =
      sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m} := by
  rfl

private lemma sunflowerNum_set_bddAbove (ℱ : Finset (Finset α)) :
    BddAbove {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m} :=
  ⟨#ℱ, by rintro _ ⟨_, h𝒮ℱ, _, rfl⟩; exact card_le_card h𝒮ℱ⟩

private lemma sunflowerNum_set_nonempty (ℱ : Finset (Finset α)) :
    {m : ℕ | ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = m}.Nonempty :=
  ⟨0, ∅, empty_subset ℱ, by simp, card_empty⟩

/-- Every proper sunflower `𝒮 ⊆ ℱ` has cardinality at most `sunflowerNum ℱ`. -/
theorem le_sunflowerNum_of_isProperSunflower {𝒮 ℱ : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ)
    (h𝒮 : Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) : #𝒮 ≤ sunflowerNum ℱ :=
  le_csSup (sunflowerNum_set_bddAbove ℱ) ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩

/-- Characterization of `sunflowerNum ℱ ≤ s`: every proper sunflower `𝒮 ⊆ ℱ` has cardinality at
most `s`. -/
theorem sunflowerNum_le_iff {ℱ : Finset (Finset α)} {s : ℕ} :
    sunflowerNum ℱ ≤ s ↔
      ∀ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) → #𝒮 ≤ s := by
  refine ⟨fun h 𝒮 h𝒮ℱ h𝒮 ↦ (le_sunflowerNum_of_isProperSunflower h𝒮ℱ h𝒮).trans h, fun h ↦ ?_⟩
  refine csSup_le (sunflowerNum_set_nonempty ℱ) ?_
  rintro m ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩
  exact h 𝒮 h𝒮ℱ h𝒮

/-- There exists a proper sunflower `𝒮 ⊆ ℱ` attaining `#𝒮 = sunflowerNum ℱ`. -/
theorem exists_isProperSunflower_card_eq_sunflowerNum (ℱ : Finset (Finset α)) :
    ∃ 𝒮 ⊆ ℱ, Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) ∧ #𝒮 = sunflowerNum ℱ :=
  Nat.sSup_mem (sunflowerNum_set_nonempty ℱ) (sunflowerNum_set_bddAbove ℱ)

/-- The sunflower number of `ℱ` is at most `#ℱ`. -/
theorem sunflowerNum_le_card (ℱ : Finset (Finset α)) : sunflowerNum ℱ ≤ #ℱ :=
  sunflowerNum_le_iff.mpr fun _ h𝒮ℱ _ ↦ card_le_card h𝒮ℱ

/-- The sunflower number of the empty family is `0`. -/
@[simp]
theorem sunflowerNum_empty : sunflowerNum (∅ : Finset (Finset α)) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using sunflowerNum_le_card (∅ : Finset (Finset α)))

/-- The sunflower number of `{∅}` is `0` because `∅` cannot belong to any proper sunflower. -/
@[simp]
theorem sunflowerNum_singleton_empty : sunflowerNum ({∅} : Finset (Finset α)) = 0 := by
  refine Nat.eq_zero_of_le_zero (sunflowerNum_le_iff.mpr fun 𝒮 h𝒮sub h𝒮 ↦ ?_)
  have hemp : 𝒮 = ∅ := eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
    have hA0 : A = ∅ := mem_singleton.mp (h𝒮sub hA)
    exact h𝒮.ne_bot_of_mem hA hA0
  simp [hemp]

/-- The sunflower number of a singleton family `{A}` with `A.Nonempty` is `1`. -/
theorem sunflowerNum_singleton_of_nonempty {A : Finset α} (hA : A.Nonempty) :
    sunflowerNum ({A} : Finset (Finset α)) = 1 := by
  refine le_antisymm ?_ ?_
  · exact (sunflowerNum_le_card {A}).trans_eq (card_singleton A)
  · have hprop : Sunflower.IsProperSunflower (({A} : Finset (Finset α)) : Set (Finset α)) := by
      rw [coe_singleton, Sunflower.isProperSunflower_singleton]
      exact nonempty_iff_ne_empty.mp hA
    simpa using le_sunflowerNum_of_isProperSunflower Subset.rfl hprop

/-- Monotonicity of `Finset.sunflowerNum` under family inclusion. -/
theorem sunflowerNum_mono {ℱ 𝒢 : Finset (Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    sunflowerNum ℱ ≤ sunflowerNum 𝒢 :=
  sunflowerNum_le_iff.mpr fun _ h𝒮ℱ h𝒮 ↦ le_sunflowerNum_of_isProperSunflower (h𝒮ℱ.trans hℱ𝒢) h𝒮

/-- Mapping a family along an injective embedding `f : α ↪ β` preserves `Finset.sunflowerNum`. -/
theorem sunflowerNum_image_embedding {β : Type*} [DecidableEq β] (f : α ↪ β)
    (ℱ : Finset (Finset α)) :
    sunflowerNum (ℱ.image (_root_.Finset.map f)) = sunflowerNum ℱ := by
  refine le_antisymm ?_ ?_
  · rw [sunflowerNum_le_iff]
    intro 𝒮' h𝒮'sub h𝒮'
    let 𝒮 : Finset (Finset α) := ℱ.filter fun A ↦ A.map f ∈ 𝒮'
    have h𝒮_img : 𝒮.image (_root_.Finset.map f) = 𝒮' := by
      ext B
      simp only [𝒮, mem_image, mem_filter]
      refine ⟨fun ⟨_, ⟨_, hB⟩, hEq⟩ ↦ hEq ▸ hB, fun hB ↦ ?_⟩
      obtain ⟨A, hA, rfl⟩ := mem_image.mp (h𝒮'sub hB)
      exact ⟨A, ⟨hA, hB⟩, rfl⟩
    have h𝒮_prop : Sunflower.IsProperSunflower (𝒮 : Set (Finset α)) :=
      (Sunflower.isProperSunflower_image_map_embedding_iff f).mp (h𝒮_img.symm ▸ h𝒮')
    calc #𝒮' = #(𝒮.image (_root_.Finset.map f)) := by rw [h𝒮_img]
      _ = #𝒮 := card_image_of_injective 𝒮 (map_injective f)
      _ ≤ sunflowerNum ℱ := le_sunflowerNum_of_isProperSunflower (filter_subset _ ℱ) h𝒮_prop
  · rw [sunflowerNum_le_iff]
    intro 𝒮 h𝒮ℱ h𝒮
    calc #𝒮 = #(𝒮.image (_root_.Finset.map f)) := (card_image_of_injective 𝒮 (map_injective f)).symm
      _ ≤ sunflowerNum (ℱ.image (_root_.Finset.map f)) :=
        le_sunflowerNum_of_isProperSunflower (image_subset_image h𝒮ℱ)
          (Sunflower.IsProperSunflower.image_map_embedding h𝒮 f)

/-- Equivalence invariance of `Finset.sunflowerNum`. -/
theorem sunflowerNum_image_equiv {β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    sunflowerNum (ℱ.image (_root_.Finset.map e.toEmbedding)) = sunflowerNum ℱ :=
  sunflowerNum_image_embedding e.toEmbedding ℱ


/-- When `∅ ∉ ℱ`, the matching number `setMatchingNum ℱ` is at most `sunflowerNum ℱ`. -/
theorem setMatchingNum_le_sunflowerNum {ℱ : Finset (Finset α)} (h0 : ∅ ∉ ℱ) :
    setMatchingNum ℱ ≤ sunflowerNum ℱ := by
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  have hM0 : ∅ ∉ M := fun h ↦ h0 (hM.1 h)
  have hMprop : Sunflower.IsProperSunflower (M : Set (Finset α)) :=
    pairwiseDisjoint_isProperSunflower hM.2 hM0
  exact hcard ▸ le_sunflowerNum_of_isProperSunflower hM.1 hMprop

/-- For any `k`-uniform family `ℱ` with `1 ≤ k`, `setMatchingNum ℱ ≤ sunflowerNum ℱ`. -/
theorem setMatchingNum_le_sunflowerNum_of_sized {k : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) : setMatchingNum ℱ ≤ sunflowerNum ℱ := by
  refine setMatchingNum_le_sunflowerNum fun h0 ↦ ?_
  have hc := hsz h0
  rw [card_empty] at hc
  omega


end SunflowerNum

/-! ### 3. The Shadow–Sunflower Inequality -/

section ShadowSunflower

variable {α : Type*} [DecidableEq α]

/-- **Shadow–Sunflower Inequality**: for any `k`-uniform finite set family `ℱ`,
`k * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ)`. -/
theorem mul_card_le_sunflowerNum_mul_card_shadow {k : ℕ} {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    k * #ℱ ≤ sunflowerNum ℱ * #(∂ ℱ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hdeg_A : ∀ A ∈ ℱ, #{B ∈ ∂ ℱ | B ⊆ A} = k := fun A hA ↦ by
      have heq : {B ∈ ∂ ℱ | B ⊆ A} = A.image (A.erase ·) := by
        ext B
        simp only [mem_filter, mem_image]
        refine ⟨fun ⟨hBshad, hBA⟩ ↦ ?_, ?_⟩
        · have hBcard : #B = k - 1 := hsz.shadow hBshad
          have hsdiff : #(A \ B) = 1 := by
            rw [card_sdiff_of_subset hBA, hsz hA, hBcard]
            omega
          obtain ⟨x, hx⟩ := card_eq_one.mp hsdiff
          have hxA : x ∈ A := (mem_sdiff.mp (hx ▸ mem_singleton_self x)).1
          refine ⟨x, hxA, ?_⟩
          ext y
          simp only [mem_erase]
          refine ⟨fun ⟨hyx, hyA⟩ ↦ ?_, fun hyB ↦ ⟨fun h ↦ ?_, hBA hyB⟩⟩
          · by_contra hyB
            have hy_mem : y ∈ A \ B := mem_sdiff.mpr ⟨hyA, hyB⟩
            rw [hx, mem_singleton] at hy_mem
            exact hyx hy_mem
          · have hmem : x ∈ A \ B := hx ▸ mem_singleton_self x
            exact (mem_sdiff.mp hmem).2 (h ▸ hyB)
        · rintro ⟨x, hxA, rfl⟩
          exact ⟨erase_mem_shadow hA hxA, erase_subset x A⟩
      rw [heq, card_image_of_injOn A.erase_injOn, hsz hA]
    have hdeg_B : ∀ B ∈ ∂ ℱ, #{A ∈ ℱ | B ⊆ A} ≤ sunflowerNum ℱ := fun B hB ↦ by
      let 𝒮 : Finset (Finset α) := {A ∈ ℱ | B ⊆ A}
      have hBcard : #B = k - 1 := hsz.shadow hB
      have h𝒮_prop : Sunflower.IsProperSunflowerWithCore B (𝒮 : Set (Finset α)) := by
        rw [isProperSunflowerWithCore_iff_sdiff_nonempty]
        refine ⟨Sunflower.isSunflowerWithCore_iff.mpr fun A₁ hA₁ A₂ hA₂ h12 ↦ ?_, fun A hA ↦ ?_⟩
        · obtain ⟨hA₁ℱ, hBA₁⟩ := mem_filter.mp (mem_coe.mp hA₁)
          obtain ⟨hA₂ℱ, hBA₂⟩ := mem_filter.mp (mem_coe.mp hA₂)
          change A₁ ∩ A₂ = B
          refine Subset.antisymm (fun x hx ↦ ?_) (subset_inter hBA₁ hBA₂)
          by_contra hxB
          obtain ⟨hx₁, hx₂⟩ := mem_inter.mp hx
          have h1_sub : insert x B ⊆ A₁ := insert_subset hx₁ hBA₁
          have h2_sub : insert x B ⊆ A₂ := insert_subset hx₂ hBA₂
          have hins_card : #(insert x B) = k := by
            rw [card_insert_of_notMem hxB, hBcard]
            omega
          have h1_eq : insert x B = A₁ :=
            eq_of_subset_of_card_le h1_sub (by rw [hins_card, hsz hA₁ℱ])
          have h2_eq : insert x B = A₂ :=
            eq_of_subset_of_card_le h2_sub (by rw [hins_card, hsz hA₂ℱ])
          exact h12 (h1_eq.symm.trans h2_eq)
        · obtain ⟨hAℱ, hBA⟩ := mem_filter.mp hA
          rw [← card_pos, card_sdiff_of_subset hBA, hsz hAℱ, hBcard]
          omega
      exact le_sunflowerNum_of_isProperSunflower (filter_subset _ ℱ) ⟨B, h𝒮_prop⟩
    have hdbl : ∑ A ∈ ℱ, #{B ∈ ∂ ℱ | B ⊆ A} = ∑ B ∈ ∂ ℱ, #{A ∈ ℱ | B ⊆ A} := by
      simp only [card_filter]
      exact sum_comm
    calc k * #ℱ
        = ∑ _A ∈ ℱ, k := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
      _ = ∑ A ∈ ℱ, #{B ∈ ∂ ℱ | B ⊆ A} := sum_congr rfl fun A hA ↦ (hdeg_A A hA).symm
      _ = ∑ B ∈ ∂ ℱ, #{A ∈ ℱ | B ⊆ A} := hdbl
      _ ≤ ∑ _B ∈ ∂ ℱ, sunflowerNum ℱ := sum_le_sum hdeg_B
      _ = sunflowerNum ℱ * #(∂ ℱ) := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- Real-valued **Shadow–Sunflower Inequality**: for `1 ≤ k` and a `k`-uniform finite set family
`ℱ`, `(#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) / k * #(∂ ℱ)`. -/
theorem card_le_sunflowerNum_div_mul_card_shadow {k : ℕ} (hk : 1 ≤ k) {ℱ : Finset (Finset α)}
    (hsz : (ℱ : Set (Finset α)).Sized k) :
    (#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) / (k : ℝ) * (#(∂ ℱ) : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmul : (k : ℝ) * (#ℱ : ℝ) ≤ (sunflowerNum ℱ : ℝ) * (#(∂ ℱ) : ℝ) := by
    exact_mod_cast mul_card_le_sunflowerNum_mul_card_shadow hsz
  rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos, mul_comm _ (k : ℝ)]
  exact hmul

end ShadowSunflower

end Finset

end PaperLib


/- ===== inlined: PaperLib/Combinatorics/SetFamily/Moonflower.lean ===== -/


/-!
# Moonflowers, Moonflower Families, and the Moonflower Number

This module develops the theory of *moonflowers* (families of finite sets in which every member
contains a private element absent from all other members), the *moonflower number*
`Finset.moonflowerNum`, and the structural bridge from proper sunflowers
(`Sunflower.IsProperSunflower`) and sunflower numbers (`Finset.sunflowerNum`):

1. **Unique elements and indexed moonflowers**: for an indexed family `A : ι → Finset α`,
   `Finset.IsUniqueElement A h x` asserts that `x ∈ A h` and `x ∉ A t` for every `t ≠ h`, and
   `Finset.IsMoonflower A` asserts that every index `h : ι` admits such a unique element. We prove
   nonemptiness of every member, injectivity of `A`, closure under injective reindexing,
   vacuity on empty index types, realization from pairwise disjoint nonempty families, and
   embedding invariance.
2. **Moonflower families**: for a finite family `ℱ : Finset (Finset α)`,
   `Finset.IsMoonflowerFamily ℱ` asserts that every `A ∈ ℱ` contains an element `x ∈ A` belonging
   to no other `B ∈ ℱ`. We establish empty and singleton characterizations, exclusion of `∅`,
   downward monotonicity, equivalence with `IsMoonflower` on the subtype `↥ℱ`, finite-ordinal
   indexing `Fin #ℱ → Finset α`, incremental extension by a nonempty set disjoint from
   `ℱ.biUnion id`, and injective embedding invariance.
3. **Bridge to proper sunflowers and `Finset.moonflowerNum`**: every proper sunflower
   (`PaperLib.Sunflower.IsProperSunflower`) is a moonflower family
   (`Finset.isMoonflowerFamily_of_isProperSunflower`,
   `PaperLib.Sunflower.IsProperSunflower.isMoonflowerFamily`, and
   `Set.IsProperSunflower.isMoonflowerFamily`).
   Consequently, the moonflower number `Finset.moonflowerNum ℱ`—the maximum cardinality of a
   moonflower subfamily `𝒮 ⊆ ℱ`—satisfies `Finset.sunflowerNum ℱ ≤ Finset.moonflowerNum ℱ` as
   well as `Finset.setMatchingNum ℱ ≤ Finset.moonflowerNum ℱ` whenever `∅ ∉ ℱ` (or for
   `k`-uniform families with `1 ≤ k`).
4. **Separation and negative witnesses on `ℕ`**: concrete finite families on `ℕ` show that
   `{{0, 1, 3}, {0, 2, 4}, {1, 2, 5}}` is a moonflower family (`moonflowerNum = 3`) that is not a
   proper sunflower (`sunflowerNum = 2`), and that the `2`-uniform triangle
   `{{0, 1}, {0, 2}, {1, 2}}` is not a moonflower family (`moonflowerNum = 2`).

## Main declarations

- `Finset.IsUniqueElement`, `Finset.isUniqueElement_def`, `Finset.isUniqueElement_iff`,
  `Finset.IsMoonflower`, `Finset.isMoonflower_def`, `Finset.isMoonflower_iff`,
  `Finset.IsMoonflower.nonempty_of_mem`, `Finset.IsMoonflower.injective`,
  `Finset.IsMoonflower.comp_injective`, `Finset.isMoonflower_empty`,
  `Finset.isMoonflower_of_pairwiseDisjoint_nonempty`, `Finset.IsMoonflower.map_embedding`,
  `Finset.isMoonflower_map_embedding_iff`: unique elements and indexed moonflowers.
- `Finset.IsMoonflowerFamily`, `Finset.isMoonflowerFamily_def`, `Finset.isMoonflowerFamily_iff`,
  `Finset.isMoonflowerFamily_empty`, `Finset.isMoonflowerFamily_singleton`,
  `Finset.IsMoonflowerFamily.empty_notMem`, `Finset.IsMoonflowerFamily.mono`,
  `Finset.isMoonflowerFamily_iff_isMoonflower_subtype`,
  `Finset.IsMoonflowerFamily.exists_fin_indexing`, `Finset.IsMoonflower.isMoonflowerFamily_image`,
  `Finset.IsMoonflowerFamily.insert_of_disjoint_biUnion`,
  `Finset.isMoonflowerFamily_of_pairwiseDisjoint_nonempty`,
  `Finset.IsMoonflowerFamily.image_map_embedding`,
  `Finset.isMoonflowerFamily_image_map_embedding_iff`: finite moonflower families and operations.
- `Finset.isMoonflowerFamily_of_isProperSunflower`,
  `PaperLib.Sunflower.IsProperSunflower.isMoonflowerFamily`,
  `Set.IsProperSunflower.isMoonflowerFamily`,
  `Finset.moonflowerNum`, `Finset.moonflowerNum_def`, `Finset.le_moonflowerNum`,
  `Finset.moonflowerNum_le_iff`, `Finset.exists_isMoonflowerFamily_card_eq_moonflowerNum`,
  `Finset.moonflowerNum_le_card`, `Finset.IsMoonflowerFamily.moonflowerNum_eq_card`,
  `Finset.moonflowerNum_eq_card_iff`, `Finset.moonflowerNum_empty`,
  `Finset.moonflowerNum_singleton_empty`, `Finset.moonflowerNum_singleton_of_nonempty`,
  `Finset.moonflowerNum_mono`, `Finset.moonflowerNum_image_embedding`,
  `Finset.moonflowerNum_image_equiv`, `Finset.sunflowerNum_le_moonflowerNum`,
  `Finset.setMatchingNum_le_moonflowerNum`, `Finset.setMatchingNum_le_moonflowerNum_of_sized`:
  sunflower bridge, moonflower number API, and matching lower bound.
- `Finset.exists_isMoonflowerFamily_not_isProperSunflower`,
  `Finset.exists_not_isMoonflowerFamily`: concrete separation and non-moonflower witnesses on `ℕ`.
-/


namespace Finset

open PaperLib PaperLib.Finset

/-! ### 1. Unique Elements and Indexed Moonflowers -/

section IndexedMoonflower

/-- An element `x : α` is a *unique element* of `A h` in an indexed family `A : ι → Finset α` if
`x ∈ A h` and `x ∉ A t` for every `t ≠ h`. -/
def IsUniqueElement {ι α : Type*} (A : ι → Finset α) (h : ι) (x : α) : Prop :=
  x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t

/-- Definitional equality unfolding `Finset.IsUniqueElement`. -/
theorem isUniqueElement_def {ι α : Type*} (A : ι → Finset α) (h : ι) (x : α) :
    IsUniqueElement A h x = (x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t) := by
  rfl

/-- Characterization of `Finset.IsUniqueElement`. -/
theorem isUniqueElement_iff {ι α : Type*} (A : ι → Finset α) (h : ι) (x : α) :
    IsUniqueElement A h x ↔ x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t :=
  Iff.rfl

/-- An indexed family `A : ι → Finset α` is a *moonflower* if every member `A h` contains at least
one unique element `x` belonging to no other `A t` (`t ≠ h`). -/
def IsMoonflower {ι α : Type*} (A : ι → Finset α) : Prop :=
  ∀ h : ι, ∃ x : α, IsUniqueElement A h x

/-- Definitional equality unfolding `Finset.IsMoonflower`. -/
theorem isMoonflower_def {ι α : Type*} (A : ι → Finset α) :
    IsMoonflower A = ∀ h : ι, ∃ x : α, IsUniqueElement A h x := by
  rfl

/-- Elementwise characterization of `Finset.IsMoonflower`. -/
theorem isMoonflower_iff {ι α : Type*} (A : ι → Finset α) :
    IsMoonflower A ↔ ∀ h : ι, ∃ x : α, x ∈ A h ∧ ∀ t : ι, t ≠ h → x ∉ A t :=
  Iff.rfl

/-- Every member `A h` of an indexed moonflower is nonempty. -/
theorem IsMoonflower.nonempty_of_mem {ι α : Type*} {A : ι → Finset α} (hA : IsMoonflower A)
    (h : ι) : (A h).Nonempty := by
  obtain ⟨x, hx, -⟩ := hA h
  exact ⟨x, hx⟩

/-- An indexed moonflower `A : ι → Finset α` is injective. -/
theorem IsMoonflower.injective {ι α : Type*} {A : ι → Finset α} (hA : IsMoonflower A) :
    Function.Injective A := by
  intro h t hht
  by_contra hne
  obtain ⟨x, hx_mem, hx_not⟩ := hA h
  exact hx_not t (fun hth ↦ hne hth.symm) (hht ▸ hx_mem)

/-- Precomposing an indexed moonflower with an injective map yields an indexed moonflower. -/
theorem IsMoonflower.comp_injective {ι' ι α : Type*} {A : ι → Finset α} (hA : IsMoonflower A)
    {f : ι' → ι} (hf : Function.Injective f) :
    IsMoonflower (A ∘ f) := by
  intro h
  obtain ⟨x, hx_mem, hx_not⟩ := hA (f h)
  exact ⟨x, hx_mem, fun t ht ↦ hx_not (f t) (fun heq ↦ ht (hf heq))⟩

/-- Every family indexed by an empty type is vacuously a moonflower. -/
theorem isMoonflower_empty {ι α : Type*} [IsEmpty ι] (A : ι → Finset α) : IsMoonflower A :=
  fun h ↦ isEmptyElim h

/-- Any pairwise disjoint family of nonempty finite sets is an indexed moonflower. -/
theorem isMoonflower_of_pairwiseDisjoint_nonempty {ι α : Type*} {A : ι → Finset α}
    (hdisj : Pairwise (Function.onFun Disjoint A)) (hne : ∀ h : ι, (A h).Nonempty) :
    IsMoonflower A := by
  intro h
  obtain ⟨x, hx⟩ := hne h
  exact ⟨x, hx, fun t hth hxAt ↦ Finset.disjoint_left.mp (hdisj hth) hxAt hx⟩

/-- Mapping every set in an indexed moonflower along an injective embedding `f : α ↪ β` yields
an indexed moonflower. -/
theorem IsMoonflower.map_embedding {ι α β : Type*} {A : ι → Finset α} (hA : IsMoonflower A)
    (f : α ↪ β) :
    IsMoonflower (fun h ↦ (A h).map f) := by
  intro h
  obtain ⟨x, hx_mem, hx_not⟩ := hA h
  refine ⟨f x, Finset.mem_map_of_mem f hx_mem, fun t ht hmem ↦ ?_⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := Finset.mem_map.mp hmem
  exact hx_not t ht (f.injective hy_eq ▸ hy_mem)

/-- Mapping every set in an indexed family along an injective embedding `f : α ↪ β` preserves and
reflects the indexed moonflower property. -/
theorem isMoonflower_map_embedding_iff {ι α β : Type*} (A : ι → Finset α) (f : α ↪ β) :
    IsMoonflower (fun h ↦ (A h).map f) ↔ IsMoonflower A := by
  refine ⟨fun hmap h ↦ ?_, fun hA ↦ hA.map_embedding f⟩
  obtain ⟨y, hy_mem, hy_not⟩ := hmap h
  obtain ⟨x, hx_mem, rfl⟩ := Finset.mem_map.mp hy_mem
  exact ⟨x, hx_mem, fun t ht hxAt ↦ hy_not t ht (Finset.mem_map_of_mem f hxAt)⟩

end IndexedMoonflower

/-! ### 2. Moonflower Families -/

section MoonflowerFamily

/-- A finite set family `ℱ : Finset (Finset α)` is a *moonflower family* if every `A ∈ ℱ` contains
an element `x ∈ A` belonging to no other `B ∈ ℱ`. -/
def IsMoonflowerFamily {α : Type*} (ℱ : Finset (Finset α)) : Prop :=
  ∀ A ∈ ℱ, ∃ x ∈ A, ∀ B ∈ ℱ, B ≠ A → x ∉ B

/-- Definitional equality unfolding `Finset.IsMoonflowerFamily`. -/
theorem isMoonflowerFamily_def {α : Type*} (ℱ : Finset (Finset α)) :
    IsMoonflowerFamily ℱ = ∀ A ∈ ℱ, ∃ x ∈ A, ∀ B ∈ ℱ, B ≠ A → x ∉ B := by
  rfl

/-- Elementwise characterization of `Finset.IsMoonflowerFamily`. -/
theorem isMoonflowerFamily_iff {α : Type*} (ℱ : Finset (Finset α)) :
    IsMoonflowerFamily ℱ ↔ ∀ A ∈ ℱ, ∃ x ∈ A, ∀ B ∈ ℱ, B ≠ A → x ∉ B :=
  Iff.rfl

/-- The empty family is vacuously a moonflower family. -/
@[simp]
theorem isMoonflowerFamily_empty {α : Type*} :
    IsMoonflowerFamily (∅ : Finset (Finset α)) :=
  fun _ hA ↦ False.elim (Finset.notMem_empty _ hA)

/-- A singleton family `{A}` is a moonflower family if and only if `A` is nonempty. -/
@[simp]
theorem isMoonflowerFamily_singleton {α : Type*} (A : Finset α) :
    IsMoonflowerFamily ({A} : Finset (Finset α)) ↔ A.Nonempty := by
  refine ⟨fun h ↦ ?_, fun h S hS ↦ ?_⟩
  · obtain ⟨x, hx, -⟩ := h A (Finset.mem_singleton_self A)
    exact ⟨x, hx⟩
  · rw [Finset.mem_singleton.mp hS]
    obtain ⟨x, hx⟩ := h
    exact ⟨x, hx, fun B hB hBA ↦ False.elim (hBA (Finset.mem_singleton.mp hB))⟩

/-- No moonflower family contains the empty set `∅`. -/
theorem IsMoonflowerFamily.empty_notMem {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : IsMoonflowerFamily ℱ) : (∅ : Finset α) ∉ ℱ := by
  intro h0
  obtain ⟨x, hx, -⟩ := hℱ ∅ h0
  exact Finset.notMem_empty x hx

/-- Being a moonflower family is downward closed under inclusion. -/
@[gcongr]
theorem IsMoonflowerFamily.mono {α : Type*} {𝒮 ℱ : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ)
    (hℱ : IsMoonflowerFamily ℱ) : IsMoonflowerFamily 𝒮 := by
  intro A hA
  obtain ⟨x, hxA, hx_not⟩ := hℱ A (h𝒮ℱ hA)
  exact ⟨x, hxA, fun B hB hBA ↦ hx_not B (h𝒮ℱ hB) hBA⟩

/-- A finite family `ℱ : Finset (Finset α)` is a moonflower family if and only if the subtype
inclusion `Subtype.val : ↥ℱ → Finset α` is an indexed moonflower. -/
theorem isMoonflowerFamily_iff_isMoonflower_subtype {α : Type*} (ℱ : Finset (Finset α)) :
    IsMoonflowerFamily ℱ ↔ IsMoonflower (Subtype.val : ↥ℱ → Finset α) := by
  refine ⟨fun hℱ ⟨A, hA⟩ ↦ ?_, fun hA A hAℱ ↦ ?_⟩
  · obtain ⟨x, hxA, hx_not⟩ := hℱ A hA
    exact ⟨x, hxA, fun ⟨B, hB⟩ hBA ↦ hx_not B hB (fun heq ↦ hBA (Subtype.ext heq))⟩
  · obtain ⟨x, hxA, hx_not⟩ := hA ⟨A, hAℱ⟩
    exact ⟨x, hxA, fun B hB hBA ↦ hx_not ⟨B, hB⟩ (fun heq ↦ hBA (congrArg Subtype.val heq))⟩

/-- Every moonflower family `ℱ` admits an injective indexing `A : Fin #ℱ → Finset α` ranging over
`ℱ` that is an indexed moonflower. -/
theorem IsMoonflowerFamily.exists_fin_indexing {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : IsMoonflowerFamily ℱ) :
    ∃ A : Fin #ℱ → Finset α,
      Function.Injective A ∧ (∀ h : Fin #ℱ, A h ∈ ℱ) ∧ IsMoonflower A := by
  let e : Fin #ℱ ≃ ↥ℱ := ℱ.equivFin.symm
  refine ⟨fun h ↦ (e h).1, fun h₁ h₂ heq ↦ e.injective (Subtype.ext heq),
    fun h ↦ (e h).2, ?_⟩
  exact ((isMoonflowerFamily_iff_isMoonflower_subtype ℱ).mp hℱ).comp_injective e.injective

/-- The image of a finite index set `s` under an indexed moonflower `A` is a moonflower family. -/
theorem IsMoonflower.isMoonflowerFamily_image {ι α : Type*} [DecidableEq α] {A : ι → Finset α}
    (hA : IsMoonflower A) (s : Finset ι) :
    IsMoonflowerFamily (s.image A) := by
  intro B hB
  obtain ⟨h, -, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨x, hx_mem, hx_not⟩ := hA h
  refine ⟨x, hx_mem, fun C hC hCB ↦ ?_⟩
  obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hC
  exact hx_not t (fun heq ↦ hCB (congrArg A heq))

/-- Adjoining a nonempty set `T` disjoint from `ℱ.biUnion id` to a moonflower family `ℱ`
strictly enlarges `ℱ` and preserves the moonflower family property. -/
theorem IsMoonflowerFamily.insert_of_disjoint_biUnion {α : Type*} [DecidableEq α]
    {ℱ : Finset (Finset α)} (hℱ : IsMoonflowerFamily ℱ) {T : Finset α}
    (hT_nonempty : T.Nonempty) (hdisj : Disjoint T (ℱ.biUnion id)) :
    T ∉ ℱ ∧ IsMoonflowerFamily (insert T ℱ) := by
  have hT_notMem : T ∉ ℱ := by
    intro hT
    obtain ⟨x, hx⟩ := hT_nonempty
    exact Finset.disjoint_left.mp hdisj hx (Finset.mem_biUnion.mpr ⟨T, hT, hx⟩)
  refine ⟨hT_notMem, fun A hA ↦ ?_⟩
  rw [Finset.mem_insert] at hA
  rcases hA with rfl | hA
  · obtain ⟨x, hx⟩ := hT_nonempty
    refine ⟨x, hx, fun B hB hBA ↦ ?_⟩
    rw [Finset.mem_insert] at hB
    rcases hB with rfl | hB
    · exact False.elim (hBA rfl)
    · intro hxB
      exact Finset.disjoint_left.mp hdisj hx (Finset.mem_biUnion.mpr ⟨B, hB, hxB⟩)
  · obtain ⟨x, hxA, hx_not⟩ := hℱ A hA
    refine ⟨x, hxA, fun B hB hBA ↦ ?_⟩
    rw [Finset.mem_insert] at hB
    rcases hB with rfl | hB
    · intro hxT
      exact Finset.disjoint_left.mp hdisj hxT (Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩)
    · exact hx_not B hB hBA

/-- Any pairwise disjoint finite set family `𝒮` with `∅ ∉ 𝒮` is a moonflower family. -/
theorem isMoonflowerFamily_of_pairwiseDisjoint_nonempty {α : Type*} {𝒮 : Finset (Finset α)}
    (hdisj : (𝒮 : Set (Finset α)).PairwiseDisjoint id) (h0 : (∅ : Finset α) ∉ 𝒮) :
    IsMoonflowerFamily 𝒮 := by
  intro A hA
  have hAne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hAe ↦ h0 (hAe ▸ hA)
  obtain ⟨x, hx⟩ := hAne
  refine ⟨x, hx, fun B hB hBA hxB ↦ ?_⟩
  exact Finset.disjoint_left.mp (hdisj hB hA hBA) hxB hx

/-- Mapping a moonflower family along an injective embedding `f : α ↪ β` yields a moonflower
family. -/
theorem IsMoonflowerFamily.image_map_embedding {α β : Type*} [DecidableEq β]
    {ℱ : Finset (Finset α)} (hℱ : IsMoonflowerFamily ℱ) (f : α ↪ β) :
    IsMoonflowerFamily (ℱ.image (Finset.map f)) := by
  intro B' hB'
  obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB'
  obtain ⟨x, hxA, hx_not⟩ := hℱ A hA
  refine ⟨f x, Finset.mem_map_of_mem f hxA, fun C' hC' hCB hmem ↦ ?_⟩
  obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC'
  have hBA : B ≠ A := fun h ↦ hCB (congrArg (Finset.map f) h)
  obtain ⟨y, hyB, hy_eq⟩ := Finset.mem_map.mp hmem
  exact hx_not B hB hBA (f.injective hy_eq ▸ hyB)

/-- Mapping a finite set family along an injective embedding `f : α ↪ β` preserves and reflects
the moonflower family property. -/
theorem isMoonflowerFamily_image_map_embedding_iff {α β : Type*} [DecidableEq β]
    (ℱ : Finset (Finset α)) (f : α ↪ β) :
    IsMoonflowerFamily (ℱ.image (Finset.map f)) ↔ IsMoonflowerFamily ℱ := by
  refine ⟨fun hmap A hA ↦ ?_, fun hℱ ↦ hℱ.image_map_embedding f⟩
  obtain ⟨y, hy_mem, hy_not⟩ := hmap (A.map f) (Finset.mem_image_of_mem _ hA)
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hy_mem
  refine ⟨x, hxA, fun B hB hBA hxB ↦ ?_⟩
  exact hy_not (B.map f) (Finset.mem_image_of_mem _ hB)
    (fun heq ↦ hBA (Finset.map_injective f heq)) (Finset.mem_map_of_mem f hxB)

end MoonflowerFamily

/-! ### 3. Bridge to Proper Sunflowers and the Moonflower Number -/

section MoonflowerNum

/-- Every proper sunflower `𝒮 : Finset (Finset α)` is a moonflower family. -/
theorem isMoonflowerFamily_of_isProperSunflower {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} (h𝒮 : Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    IsMoonflowerFamily 𝒮 := by
  rw [Sunflower.isProperSunflower_def] at h𝒮
  obtain ⟨C, hC⟩ := h𝒮
  obtain ⟨hCsun, hpetals⟩ := isProperSunflowerWithCore_iff_sdiff_nonempty.mp hC
  intro A hA
  obtain ⟨x, hx⟩ := hpetals A hA
  rw [Finset.mem_sdiff] at hx
  refine ⟨x, hx.1, fun B hB hBA hxB ↦ ?_⟩
  have hcap : A ∩ B = C := Sunflower.isSunflowerWithCore_iff.mp hCsun hA hB hBA.symm
  exact hx.2 (hcap ▸ Finset.mem_inter.mpr ⟨hx.1, hxB⟩)

/-- The moonflower number `mf(ℱ)` of a finite set family `ℱ`: the maximum cardinality of a
moonflower subfamily `𝒮 ⊆ ℱ`. -/
noncomputable def moonflowerNum {α : Type*} (ℱ : Finset (Finset α)) : ℕ :=
  sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m}

/-- Definitional equality unfolding `Finset.moonflowerNum`. -/
theorem moonflowerNum_def {α : Type*} (ℱ : Finset (Finset α)) :
    moonflowerNum ℱ =
      sSup {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m} := by
  rfl

private lemma moonflowerNum_set_bddAbove {α : Type*} (ℱ : Finset (Finset α)) :
    BddAbove {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m} :=
  ⟨#ℱ, by rintro _ ⟨_, h𝒮ℱ, _, rfl⟩; exact Finset.card_le_card h𝒮ℱ⟩

private lemma moonflowerNum_set_nonempty {α : Type*} (ℱ : Finset (Finset α)) :
    {m : ℕ | ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = m}.Nonempty :=
  ⟨0, ∅, Finset.empty_subset ℱ, isMoonflowerFamily_empty, Finset.card_empty⟩

/-- Every moonflower subfamily `𝒮 ⊆ ℱ` has cardinality at most `moonflowerNum ℱ`. -/
theorem le_moonflowerNum {α : Type*} {𝒮 ℱ : Finset (Finset α)} (h𝒮ℱ : 𝒮 ⊆ ℱ)
    (h𝒮 : IsMoonflowerFamily 𝒮) : #𝒮 ≤ moonflowerNum ℱ :=
  le_csSup (moonflowerNum_set_bddAbove ℱ) ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩

/-- Characterization of `moonflowerNum ℱ ≤ m`: every moonflower subfamily `𝒮 ⊆ ℱ` has
cardinality at most `m`. -/
theorem moonflowerNum_le_iff {α : Type*} {ℱ : Finset (Finset α)} {m : ℕ} :
    moonflowerNum ℱ ≤ m ↔ ∀ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 → #𝒮 ≤ m := by
  refine ⟨fun h 𝒮 h𝒮ℱ h𝒮 ↦ (le_moonflowerNum h𝒮ℱ h𝒮).trans h, fun h ↦ ?_⟩
  refine csSup_le (moonflowerNum_set_nonempty ℱ) ?_
  rintro k ⟨𝒮, h𝒮ℱ, h𝒮, rfl⟩
  exact h 𝒮 h𝒮ℱ h𝒮

/-- There exists a moonflower subfamily `𝒮 ⊆ ℱ` attaining `#𝒮 = moonflowerNum ℱ`. -/
theorem exists_isMoonflowerFamily_card_eq_moonflowerNum {α : Type*} (ℱ : Finset (Finset α)) :
    ∃ 𝒮 ⊆ ℱ, IsMoonflowerFamily 𝒮 ∧ #𝒮 = moonflowerNum ℱ :=
  Nat.sSup_mem (moonflowerNum_set_nonempty ℱ) (moonflowerNum_set_bddAbove ℱ)

/-- The moonflower number of `ℱ` is at most `#ℱ`. -/
theorem moonflowerNum_le_card {α : Type*} (ℱ : Finset (Finset α)) : moonflowerNum ℱ ≤ #ℱ :=
  moonflowerNum_le_iff.mpr fun _ h𝒮ℱ _ ↦ Finset.card_le_card h𝒮ℱ

/-- Every moonflower family `ℱ` attains `moonflowerNum ℱ = #ℱ`. -/
theorem IsMoonflowerFamily.moonflowerNum_eq_card {α : Type*} {ℱ : Finset (Finset α)}
    (hℱ : IsMoonflowerFamily ℱ) : moonflowerNum ℱ = #ℱ :=
  le_antisymm (moonflowerNum_le_card ℱ) (le_moonflowerNum Finset.Subset.rfl hℱ)

/-- A finite family `ℱ` attains `moonflowerNum ℱ = #ℱ` if and only if `ℱ` is a moonflower
family. -/
theorem moonflowerNum_eq_card_iff {α : Type*} {ℱ : Finset (Finset α)} :
    moonflowerNum ℱ = #ℱ ↔ IsMoonflowerFamily ℱ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.moonflowerNum_eq_card⟩
  obtain ⟨𝒮, h𝒮ℱ, h𝒮, hcard⟩ := exists_isMoonflowerFamily_card_eq_moonflowerNum ℱ
  have h𝒮_eq : 𝒮 = ℱ := Finset.eq_of_subset_of_card_le h𝒮ℱ (by omega)
  exact h𝒮_eq ▸ h𝒮

/-- The moonflower number of the empty family is `0`. -/
@[simp]
theorem moonflowerNum_empty {α : Type*} : moonflowerNum (∅ : Finset (Finset α)) = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using moonflowerNum_le_card (∅ : Finset (Finset α)))

/-- The moonflower number of `{∅}` is `0` because `∅` cannot belong to any moonflower family. -/
@[simp]
theorem moonflowerNum_singleton_empty {α : Type*} :
    moonflowerNum ({∅} : Finset (Finset α)) = 0 := by
  refine Nat.eq_zero_of_le_zero (moonflowerNum_le_iff.mpr fun 𝒮 h𝒮sub h𝒮 ↦ ?_)
  have hemp : 𝒮 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun A hA ↦ by
    have hA0 : A = ∅ := Finset.mem_singleton.mp (h𝒮sub hA)
    exact h𝒮.empty_notMem (hA0 ▸ hA)
  simp [hemp]

/-- The moonflower number of a singleton family `{A}` with `A.Nonempty` is `1`. -/
theorem moonflowerNum_singleton_of_nonempty {α : Type*} {A : Finset α} (hA : A.Nonempty) :
    moonflowerNum ({A} : Finset (Finset α)) = 1 := by
  refine le_antisymm ((moonflowerNum_le_card {A}).trans_eq (Finset.card_singleton A)) ?_
  have hmf : IsMoonflowerFamily ({A} : Finset (Finset α)) :=
    (isMoonflowerFamily_singleton A).mpr hA
  simpa using le_moonflowerNum Finset.Subset.rfl hmf

/-- Monotonicity of `Finset.moonflowerNum` under family inclusion. -/
theorem moonflowerNum_mono {α : Type*} {ℱ 𝒢 : Finset (Finset α)} (hℱ𝒢 : ℱ ⊆ 𝒢) :
    moonflowerNum ℱ ≤ moonflowerNum 𝒢 :=
  moonflowerNum_le_iff.mpr fun _ h𝒮ℱ h𝒮 ↦ le_moonflowerNum (h𝒮ℱ.trans hℱ𝒢) h𝒮

/-- Mapping a family along an injective embedding `f : α ↪ β` preserves `Finset.moonflowerNum`. -/
theorem moonflowerNum_image_embedding {α β : Type*} [DecidableEq β] (f : α ↪ β)
    (ℱ : Finset (Finset α)) :
    moonflowerNum (ℱ.image (Finset.map f)) = moonflowerNum ℱ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [moonflowerNum_le_iff]
    intro 𝒮' h𝒮'sub h𝒮'
    let 𝒮 : Finset (Finset α) := ℱ.filter fun A ↦ A.map f ∈ 𝒮'
    have h𝒮_img : 𝒮.image (Finset.map f) = 𝒮' := by
      ext B
      simp only [𝒮, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨_, ⟨_, hB⟩, hEq⟩ ↦ hEq ▸ hB, fun hB ↦ ?_⟩
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp (h𝒮'sub hB)
      exact ⟨A, ⟨hA, hB⟩, rfl⟩
    have h𝒮_mf : IsMoonflowerFamily 𝒮 :=
      (isMoonflowerFamily_image_map_embedding_iff 𝒮 f).mp (h𝒮_img.symm ▸ h𝒮')
    calc #𝒮' = #(𝒮.image (Finset.map f)) := by rw [h𝒮_img]
      _ = #𝒮 := Finset.card_image_of_injective 𝒮 (Finset.map_injective f)
      _ ≤ moonflowerNum ℱ := le_moonflowerNum (Finset.filter_subset _ ℱ) h𝒮_mf
  · rw [moonflowerNum_le_iff]
    intro 𝒮 h𝒮ℱ h𝒮
    calc #𝒮 = #(𝒮.image (Finset.map f)) :=
          (Finset.card_image_of_injective 𝒮 (Finset.map_injective f)).symm
      _ ≤ moonflowerNum (ℱ.image (Finset.map f)) :=
        le_moonflowerNum (Finset.image_subset_image h𝒮ℱ) (h𝒮.image_map_embedding f)

/-- Equivalence invariance of `Finset.moonflowerNum`. -/
theorem moonflowerNum_image_equiv {α β : Type*} [DecidableEq β] (e : α ≃ β)
    (ℱ : Finset (Finset α)) :
    moonflowerNum (ℱ.image (Finset.map e.toEmbedding)) = moonflowerNum ℱ :=
  moonflowerNum_image_embedding e.toEmbedding ℱ

/-- The sunflower number of any finite set family `ℱ` is at most its moonflower number:
`sunflowerNum ℱ ≤ moonflowerNum ℱ`. -/
theorem sunflowerNum_le_moonflowerNum {α : Type*} [DecidableEq α] (ℱ : Finset (Finset α)) :
    sunflowerNum ℱ ≤ moonflowerNum ℱ := by
  obtain ⟨𝒮, h𝒮ℱ, h𝒮prop, hcard⟩ := exists_isProperSunflower_card_eq_sunflowerNum ℱ
  exact hcard ▸ le_moonflowerNum h𝒮ℱ (isMoonflowerFamily_of_isProperSunflower h𝒮prop)

/-- When `∅ ∉ ℱ`, the matching number `setMatchingNum ℱ` is at most `moonflowerNum ℱ`. -/
theorem setMatchingNum_le_moonflowerNum {α : Type*} {ℱ : Finset (Finset α)}
    (h0 : (∅ : Finset α) ∉ ℱ) : setMatchingNum ℱ ≤ moonflowerNum ℱ := by
  obtain ⟨M, hM, hcard⟩ := exists_isSetMatching_card_eq_setMatchingNum ℱ
  have hM0 : (∅ : Finset α) ∉ M := fun h ↦ h0 (hM.1 h)
  exact hcard ▸ le_moonflowerNum hM.1 (isMoonflowerFamily_of_pairwiseDisjoint_nonempty hM.2 hM0)

/-- For any `k`-uniform family `ℱ` with `1 ≤ k`, `setMatchingNum ℱ ≤ moonflowerNum ℱ`. -/
theorem setMatchingNum_le_moonflowerNum_of_sized {α : Type*} {k : ℕ} (hk : 1 ≤ k)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized k) :
    setMatchingNum ℱ ≤ moonflowerNum ℱ := by
  refine setMatchingNum_le_moonflowerNum fun h0 ↦ ?_
  have hc := hsz h0
  rw [Finset.card_empty] at hc
  omega

end MoonflowerNum

/-! ### 4. Separation and Negative Witnesses on `ℕ` -/

section Witnesses

/-- Separation witness on `ℕ`: the family `ℱ = {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}}` is a
moonflower family (`moonflowerNum ℱ = 3`) that is not a proper sunflower (`sunflowerNum ℱ = 2`),
strictly separating `IsMoonflowerFamily` from `Sunflower.IsProperSunflower` and `sunflowerNum` from
`moonflowerNum`. -/
theorem exists_isMoonflowerFamily_not_isProperSunflower :
    ∃ ℱ : Finset (Finset ℕ),
      IsMoonflowerFamily ℱ ∧
      ¬ Sunflower.IsProperSunflower (ℱ : Set (Finset ℕ)) ∧
      sunflowerNum ℱ = 2 ∧
      moonflowerNum ℱ = 3 := by
  let ℱ : Finset (Finset ℕ) := {{0, 1, 3}, {0, 2, 4}, {1, 2, 5}}
  have hℱ_mf : IsMoonflowerFamily ℱ := by
    intro A hA
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · refine ⟨3, by decide, fun B hB hBA ↦ ?_⟩
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · exact absurd rfl hBA
      · decide
      · decide
    · refine ⟨4, by decide, fun B hB hBA ↦ ?_⟩
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · decide
      · exact absurd rfl hBA
      · decide
    · refine ⟨5, by decide, fun B hB hBA ↦ ?_⟩
      simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl
      · decide
      · decide
      · exact absurd rfl hBA
  have hℱ_not_psf : ¬ Sunflower.IsProperSunflower (ℱ : Set (Finset ℕ)) := by
    rw [Sunflower.isProperSunflower_def]
    rintro ⟨C, hC⟩
    have h013 : ({0, 1, 3} : Finset ℕ) ∈ ℱ := by simp [ℱ]
    have h024 : ({0, 2, 4} : Finset ℕ) ∈ ℱ := by simp [ℱ]
    have h125 : ({1, 2, 5} : Finset ℕ) ∈ ℱ := by simp [ℱ]
    have hcap1 : ({0, 1, 3} : Finset ℕ) ∩ {0, 2, 4} = C :=
      Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore h013 h024 (by decide)
    have hcap2 : ({0, 1, 3} : Finset ℕ) ∩ {1, 2, 5} = C :=
      Sunflower.isSunflowerWithCore_iff.mp hC.isSunflowerWithCore h013 h125 (by decide)
    have hneq : ({0, 1, 3} : Finset ℕ) ∩ {0, 2, 4} ≠ ({0, 1, 3} : Finset ℕ) ∩ {1, 2, 5} := by
      decide
    exact hneq (hcap1.trans hcap2.symm)
  have hℱ_snum : sunflowerNum ℱ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [sunflowerNum_le_iff]
      intro 𝒮 h𝒮ℱ h𝒮
      have hssub : 𝒮 ⊂ ℱ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨h𝒮ℱ, fun heq ↦ hℱ_not_psf (heq ▸ h𝒮)⟩
      have hcard_lt : #𝒮 < #ℱ := Finset.card_lt_card hssub
      have hℱcard : #ℱ = 3 := by decide
      omega
    · let 𝒮₀ : Finset (Finset ℕ) := {{0, 1, 3}, {0, 2, 4}}
      have h𝒮₀_sub : 𝒮₀ ⊆ ℱ := by decide
      have h𝒮₀_prop : Sunflower.IsProperSunflower (𝒮₀ : Set (Finset ℕ)) := by
        rw [Sunflower.isProperSunflower_def]
        refine ⟨{0}, isProperSunflowerWithCore_iff_sdiff_nonempty.mpr
          ⟨Sunflower.isSunflowerWithCore_iff.mpr ?_, ?_⟩⟩
        · intro X hX Y hY hXY
          rw [Finset.mem_coe] at hX hY
          revert X Y hX hY hXY
          decide
        · decide
      have hle := le_sunflowerNum_of_isProperSunflower h𝒮₀_sub h𝒮₀_prop
      have h𝒮₀_card : #𝒮₀ = 2 := by decide
      omega
  have hℱ_mnum : moonflowerNum ℱ = 3 := by
    refine le_antisymm ((moonflowerNum_le_card ℱ).trans (by decide)) ?_
    have hle := le_moonflowerNum Finset.Subset.rfl hℱ_mf
    have hℱcard : #ℱ = 3 := by decide
    omega
  exact ⟨ℱ, hℱ_mf, hℱ_not_psf, hℱ_snum, hℱ_mnum⟩

/-- Negative witness on `ℕ`: the `2`-uniform triangle `ℱ = {{0, 1}, {0, 2}, {1, 2}}` is not a
moonflower family and has `moonflowerNum ℱ = 2`. -/
theorem exists_not_isMoonflowerFamily :
    ∃ ℱ : Finset (Finset ℕ),
      (ℱ : Set (Finset ℕ)).Sized 2 ∧
      #ℱ = 3 ∧
      ¬ IsMoonflowerFamily ℱ ∧
      moonflowerNum ℱ = 2 := by
  let ℱ : Finset (Finset ℕ) := {{0, 1}, {0, 2}, {1, 2}}
  have hℱ_sz : (ℱ : Set (Finset ℕ)).Sized 2 := by
    intro A hA
    rw [Finset.mem_coe] at hA
    revert A hA
    decide
  have hℱ_card : #ℱ = 3 := by decide
  have hℱ_not_mf : ¬ IsMoonflowerFamily ℱ := by
    intro hmf
    obtain ⟨x, hx01, hx_not⟩ := hmf {0, 1} (by simp [ℱ])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx01
    rcases hx01 with rfl | rfl
    · exact hx_not {0, 2} (by simp [ℱ]) (by decide) (by decide)
    · exact hx_not {1, 2} (by simp [ℱ]) (by decide) (by decide)
  have hℱ_mnum : moonflowerNum ℱ = 2 := by
    refine le_antisymm ?_ ?_
    · rw [moonflowerNum_le_iff]
      intro 𝒮 h𝒮ℱ h𝒮
      have hssub : 𝒮 ⊂ ℱ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨h𝒮ℱ, fun heq ↦ hℱ_not_mf (heq ▸ h𝒮)⟩
      have hcard_lt : #𝒮 < #ℱ := Finset.card_lt_card hssub
      omega
    · let 𝒮₀ : Finset (Finset ℕ) := {{0, 1}, {0, 2}}
      have h𝒮₀_sub : 𝒮₀ ⊆ ℱ := by decide
      have h𝒮₀_mf : IsMoonflowerFamily 𝒮₀ := by
        intro A hA
        simp only [𝒮₀, Finset.mem_insert, Finset.mem_singleton] at hA
        rcases hA with rfl | rfl
        · refine ⟨1, by decide, fun B hB hBA ↦ ?_⟩
          simp only [𝒮₀, Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · exact absurd rfl hBA
          · decide
        · refine ⟨2, by decide, fun B hB hBA ↦ ?_⟩
          simp only [𝒮₀, Finset.mem_insert, Finset.mem_singleton] at hB
          rcases hB with rfl | rfl
          · decide
          · exact absurd rfl hBA
      have hle := le_moonflowerNum h𝒮₀_sub h𝒮₀_mf
      have h𝒮₀_card : #𝒮₀ = 2 := by decide
      omega
  exact ⟨ℱ, hℱ_sz, hℱ_card, hℱ_not_mf, hℱ_mnum⟩

end Witnesses

end Finset

namespace Set

/-- Every proper sunflower `𝒮 : Finset (Finset α)` is a moonflower family. -/
theorem IsProperSunflower.isMoonflowerFamily {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} (h𝒮 : PaperLib.Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    Finset.IsMoonflowerFamily 𝒮 :=
  Finset.isMoonflowerFamily_of_isProperSunflower h𝒮

end Set

/-- Every proper sunflower `𝒮 : Finset (Finset α)` is a moonflower family. -/
theorem PaperLib.Sunflower.IsProperSunflower.isMoonflowerFamily {α : Type*} [DecidableEq α]
    {𝒮 : Finset (Finset α)} (h𝒮 : PaperLib.Sunflower.IsProperSunflower (𝒮 : Set (Finset α))) :
    Finset.IsMoonflowerFamily 𝒮 :=
  Finset.isMoonflowerFamily_of_isProperSunflower h𝒮


/- ===== inlined: PaperLib/Algebra/MvPolynomial/BooleanInterpolation.lean ===== -/



/-!
# Multilinear Polynomials and Boolean Cube Interpolation

This module develops multilinear multivariate polynomials over commutative semirings and rings via
Mathlib's `MvPolynomial.restrictDegree σ R 1` and establishes existence and uniqueness of
multilinear polynomial interpolation on the Boolean hypercube `{0, 1}^σ`:

1. **Elementwise characterization and indicator monomials
   (`MvPolynomial.mem_restrictDegree_one_iff`, `MvPolynomial.indicatorMonomial`,
   `MvPolynomial.eq_indicatorMonomial_support_of_le_one`,
   `MvPolynomial.eval_eq_sum_image_support_of_mem_restrictDegree_one`,
   `MvPolynomial.eval_eq_sum_subsets_of_mem_restrictDegree_one`)**: a polynomial
   `f : MvPolynomial σ R` belongs to `MvPolynomial.restrictDegree σ R 1` if and only if every
   monomial in `f.support` has exponent at most `1` in each coordinate, i.e., equals
   `indicatorMonomial m.support`. Consequently, `eval z f` expands over `0`-`1` indicator subsets.
2. **Boolean cube vectors and multilinear Lagrange basis (`MvPolynomial.boolCubeVec`,
   `MvPolynomial.boolLagrangeBasis`, `MvPolynomial.eval_boolLagrangeBasis`,
   `MvPolynomial.mem_restrictDegree_one_boolLagrangeBasis`)**: for finite `σ` and a commutative
   ring `R`, the basis polynomial `boolLagrangeBasis S = ∏ i : σ, if i ∈ S then X i else 1 - X i`
   belongs to `MvPolynomial.restrictDegree σ R 1` and evaluates to `1` at `boolCubeVec S` and
   `0` at `boolCubeVec T` for `T ≠ S`.
3. **Unique multilinear interpolation (`MvPolynomial.multilinearInterpolant`,
   `MvPolynomial.mem_restrictDegree_one_multilinearInterpolant`,
   `MvPolynomial.eval_multilinearInterpolant`, `MvPolynomial.eq_zero_of_eval_boolCubeVec_eq_zero`,
   `MvPolynomial.eq_of_eval_boolCubeVec_eq`,
   `MvPolynomial.existsUnique_multilinear_on_boolCube`)**: every function `g : Finset σ → R`
   admits a unique interpolant in `MvPolynomial.restrictDegree σ R 1` agreeing with `g` on all
   Boolean cube vectors `boolCubeVec S`.
4. **Concrete witnesses on `Fin 2` over `ℤ` (`MvPolynomial.boolOr_fin_two_witness`,
   `MvPolynomial.X_zero_sq_notMem_restrictDegree_one_fin_two`,
   `MvPolynomial.X_zero_sq_eval_boolCubeVec_fin_two`)**: explicit positive interpolation witness
   for the binary Boolean OR function `X 0 + X 1 - X 0 * X 1` and sharpness witness showing that
   `X 0 ^ 2 ∉ MvPolynomial.restrictDegree (Fin 2) ℤ 1` agrees with `X 0` on the Boolean cube.

## Main declarations

* `MvPolynomial.mem_restrictDegree_one_iff`, `MvPolynomial.C_mem_restrictDegree_one`,
  `MvPolynomial.X_mem_restrictDegree_one`,
  `MvPolynomial.monomial_indicatorMonomial_mem_restrictDegree_one`: membership
  characterizations and basic generators in `MvPolynomial.restrictDegree σ R 1`.
* `MvPolynomial.indicatorMonomial`, `MvPolynomial.indicatorMonomial_apply`,
  `MvPolynomial.indicatorMonomial_support`, `MvPolynomial.indicatorMonomial_inj`,
  `MvPolynomial.indicatorMonomial_eq_iff`, `MvPolynomial.eq_indicatorMonomial_support_of_le_one`,
  `MvPolynomial.eval_monomial_indicatorMonomial`,
  `MvPolynomial.eval_eq_sum_image_support_of_mem_restrictDegree_one`,
  `MvPolynomial.eval_eq_sum_subsets_of_mem_restrictDegree_one`: `0`-`1` indicator exponents and
  multilinear subset expansion.
* `MvPolynomial.boolCubeVec`, `MvPolynomial.boolCubeVec_def`, `MvPolynomial.boolCubeVec_apply`,
  `MvPolynomial.prod_boolCubeVec`: characteristic `0`-`1` vectors on the Boolean hypercube.
* `MvPolynomial.boolLagrangeBasis`, `MvPolynomial.boolLagrangeBasis_def`,
  `MvPolynomial.eval_boolLagrangeBasis`, `MvPolynomial.mem_restrictDegree_one_boolLagrangeBasis`:
  multilinear Lagrange basis polynomials on `{0, 1}^σ`.
* `MvPolynomial.multilinearInterpolant`, `MvPolynomial.multilinearInterpolant_def`,
  `MvPolynomial.mem_restrictDegree_one_multilinearInterpolant`,
  `MvPolynomial.eval_multilinearInterpolant`, `MvPolynomial.eq_zero_of_eval_boolCubeVec_eq_zero`,
  `MvPolynomial.eq_of_eval_boolCubeVec_eq`, `MvPolynomial.existsUnique_multilinear_on_boolCube`:
  existence and uniqueness of multilinear interpolation on the Boolean cube.
* `MvPolynomial.boolOr_fin_two_witness`,
  `MvPolynomial.X_zero_sq_notMem_restrictDegree_one_fin_two`,
  `MvPolynomial.X_zero_sq_eval_boolCubeVec_fin_two`: concrete positive and sharpness witnesses on
  `Fin 2` over `ℤ`.
-/


namespace MvPolynomial

/-! ### 1. Multilinear polynomials and indicator monomials -/

section Indicator

variable {σ : Type*} [DecidableEq σ]

/-- The `0`-`1` exponent multi-index `σ →₀ ℕ` taking value `1` on `T : Finset σ` and `0`
outside `T`. -/
noncomputable def indicatorMonomial (T : Finset σ) : σ →₀ ℕ :=
  Finsupp.onFinset T (fun i ↦ if i ∈ T then 1 else 0) (by
    intro i hi
    by_contra hnot
    simp [hnot] at hi)

/-- Pointwise evaluation of `indicatorMonomial T` returns `1` on `T` and `0` outside `T`. -/
@[simp]
theorem indicatorMonomial_apply (T : Finset σ) (i : σ) :
    indicatorMonomial T i = if i ∈ T then 1 else 0 := by
  rfl

/-- The support of `indicatorMonomial T` equals `T`. -/
@[simp]
theorem indicatorMonomial_support (T : Finset σ) :
    (indicatorMonomial T).support = T := by
  ext i
  simp

/-- The map `T ↦ indicatorMonomial T` from finite subsets of `σ` to `σ →₀ ℕ` is injective. -/
theorem indicatorMonomial_inj {T₁ T₂ : Finset σ}
    (h : indicatorMonomial T₁ = indicatorMonomial T₂) : T₁ = T₂ := by
  rw [← indicatorMonomial_support T₁, ← indicatorMonomial_support T₂, h]

/-- Two indicator monomials coincide if and only if their underlying finite subsets coincide. -/
@[simp]
theorem indicatorMonomial_eq_iff {T₁ T₂ : Finset σ} :
    indicatorMonomial T₁ = indicatorMonomial T₂ ↔ T₁ = T₂ :=
  ⟨indicatorMonomial_inj, fun h ↦ congrArg indicatorMonomial h⟩

/-- Every exponent multi-index `m : σ →₀ ℕ` bounded coordinatewise by `1` equals
`indicatorMonomial m.support`. -/
theorem eq_indicatorMonomial_support_of_le_one {m : σ →₀ ℕ} (hm : ∀ i : σ, m i ≤ 1) :
    m = indicatorMonomial m.support := by
  ext i
  simp only [indicatorMonomial_apply, Finsupp.mem_support_iff]
  have hle := hm i
  by_cases h0 : m i = 0
  · simp [h0]
  · have h1 : m i = 1 := by omega
    simp [h1]

end Indicator

section CommSemiring

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate polynomial `f : MvPolynomial σ R` belongs to
`MvPolynomial.restrictDegree σ R 1` if and only if every variable has degree at most `1` in every
monomial in `f.support`. -/
theorem mem_restrictDegree_one_iff (f : MvPolynomial σ R) :
    f ∈ MvPolynomial.restrictDegree σ R 1 ↔ ∀ m ∈ f.support, ∀ i : σ, m i ≤ 1 :=
  MvPolynomial.mem_restrictDegree σ f 1

/-- Every constant polynomial belongs to `MvPolynomial.restrictDegree σ R 1`. -/
theorem C_mem_restrictDegree_one (c : R) :
    (C c : MvPolynomial σ R) ∈ MvPolynomial.restrictDegree σ R 1 := by
  rw [C_apply]
  exact (monomial_mem_restrictSupport (σ := σ) (R := R)).mpr (Or.inl fun i ↦ Nat.zero_le 1)

/-- Every coordinate indeterminate `X i` belongs to `MvPolynomial.restrictDegree σ R 1`. -/
theorem X_mem_restrictDegree_one (i : σ) :
    (X i : MvPolynomial σ R) ∈ MvPolynomial.restrictDegree σ R 1 := by
  classical
  rw [X]
  refine (monomial_mem_restrictSupport (σ := σ) (R := R)).mpr (Or.inl fun j ↦ ?_)
  by_cases hj : i = j <;> simp [hj]

/-- Every scalar multiple of an indicator monomial belongs to `MvPolynomial.restrictDegree σ R 1`.
-/
theorem monomial_indicatorMonomial_mem_restrictDegree_one [DecidableEq σ] (T : Finset σ)
    (c : R) :
    monomial (indicatorMonomial T) c ∈ MvPolynomial.restrictDegree σ R 1 := by
  refine (monomial_mem_restrictSupport (σ := σ) (R := R)).mpr (Or.inl fun i ↦ ?_)
  rw [indicatorMonomial_apply]
  split_ifs <;> decide

/-- Evaluating `monomial (indicatorMonomial T) c` at `z : σ → R` gives `c * ∏ i ∈ T, z i`. -/
theorem eval_monomial_indicatorMonomial [DecidableEq σ] (T : Finset σ) (c : R) (z : σ → R) :
    eval z (monomial (indicatorMonomial T) c) = c * ∏ i ∈ T, z i := by
  rw [eval_monomial, Finsupp.prod, indicatorMonomial_support]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp [hi]

/-- Expansion of any polynomial `f ∈ MvPolynomial.restrictDegree σ R 1` as a sum over the finite
set `f.support.image Finsupp.support` of active variable subsets. -/
theorem eval_eq_sum_image_support_of_mem_restrictDegree_one [DecidableEq σ]
    {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.restrictDegree σ R 1) (z : σ → R) :
    eval z f =
      ∑ T ∈ f.support.image Finsupp.support,
        f.coeff (indicatorMonomial T) * ∏ i ∈ T, z i := by
  have hinj : Set.InjOn Finsupp.support (f.support : Set (σ →₀ ℕ)) := by
    intro m₁ hm₁ m₂ hm₂ hsupp
    have h1 := eq_indicatorMonomial_support_of_le_one
      ((mem_restrictDegree_one_iff f).mp hf m₁ hm₁)
    have h2 := eq_indicatorMonomial_support_of_le_one
      ((mem_restrictDegree_one_iff f).mp hf m₂ hm₂)
    rw [h1, h2, hsupp]
  rw [Finset.sum_image hinj]
  conv_lhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_eq : m = indicatorMonomial m.support :=
    eq_indicatorMonomial_support_of_le_one ((mem_restrictDegree_one_iff f).mp hf m hm)
  conv_lhs => rw [hm_eq, eval_monomial_indicatorMonomial]

/-- Expansion of any polynomial `f ∈ MvPolynomial.restrictDegree σ R 1` over a finite index type
`σ` as `∑ T : Finset σ, f.coeff (indicatorMonomial T) * ∏ i ∈ T, z i`. -/
theorem eval_eq_sum_subsets_of_mem_restrictDegree_one [Fintype σ] [DecidableEq σ]
    {f : MvPolynomial σ R} (hf : f ∈ MvPolynomial.restrictDegree σ R 1) (z : σ → R) :
    eval z f = ∑ T : Finset σ, f.coeff (indicatorMonomial T) * ∏ i ∈ T, z i := by
  rw [eval_eq_sum_image_support_of_mem_restrictDegree_one hf z]
  refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
  have hnot : indicatorMonomial T ∉ f.support := by
    intro hmem
    apply hT
    rw [Finset.mem_image]
    exact ⟨indicatorMonomial T, hmem, indicatorMonomial_support T⟩
  rw [notMem_support_iff.mp hnot, zero_mul]

end CommSemiring

/-! ### 2. Boolean cube vectors and multilinear Lagrange basis -/

section BoolCube

variable {σ R : Type*} [DecidableEq σ]

/-- Characteristic `0`-`1` vector `boolCubeVec S : σ → R` of a subset `S : Finset σ`, taking
value `1` on `S` and `0` outside `S`. -/
def boolCubeVec [Zero R] [One R] (S : Finset σ) : σ → R :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Unapplied definitional formula for `boolCubeVec`. -/
theorem boolCubeVec_def [Zero R] [One R] (S : Finset σ) :
    (boolCubeVec S : σ → R) = fun i ↦ if i ∈ S then 1 else 0 := by
  rfl

/-- Coordinatewise evaluation of `boolCubeVec S` returns `1` on `S` and `0` outside `S`. -/
@[simp]
theorem boolCubeVec_apply [Zero R] [One R] (S : Finset σ) (i : σ) :
    boolCubeVec S i = if i ∈ S then (1 : R) else 0 := by
  rfl

/-- Product of the coordinates of `boolCubeVec S` over `T : Finset σ` equals `1` if `T ⊆ S` and
`0` otherwise. -/
theorem prod_boolCubeVec [CommSemiring R] (T S : Finset σ) :
    (∏ i ∈ T, (boolCubeVec S i : R)) = if T ⊆ S then 1 else 0 := by
  by_cases hTS : T ⊆ S
  · simp only [hTS, ↓reduceIte]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    simp [hTS hi]
  · simp only [hTS, ↓reduceIte]
    rw [Finset.not_subset] at hTS
    rcases hTS with ⟨i, hiT, hiS⟩
    exact Finset.prod_eq_zero hiT (by simp [hiS])

end BoolCube

private theorem mem_restrictDegree_one_prod_boolFactor {σ R : Type*} [DecidableEq σ] [CommRing R]
    (s S : Finset σ) :
    (∏ i ∈ s, if i ∈ S then (X i : MvPolynomial σ R) else 1 - X i) ∈
        MvPolynomial.restrictDegree σ R 1 ∧
      ∀ m ∈ (∏ i ∈ s, if i ∈ S then (X i : MvPolynomial σ R) else 1 - X i).support,
        ∀ j : σ, j ∉ s → m j = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · rw [← C_1]
      exact C_mem_restrictDegree_one 1
    · intro m hm j _
      rw [← C_1, mem_support_iff, coeff_C] at hm
      have hm0 : m = 0 := by
        by_contra hne
        simp [Ne.symm hne] at hm
      subst hm0
      rfl
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk]
    let Q : MvPolynomial σ R := if k ∈ S then X k else 1 - X k
    have hQ : ∀ q ∈ Q.support, q k ≤ 1 ∧ ∀ j : σ, j ≠ k → q j = 0 := by
      intro q hq
      have hq_cases : q = 0 ∨ q = Finsupp.single k 1 := by
        by_cases hkS : k ∈ S
        · simp only [Q, hkS, ↓reduceIte, X] at hq
          exact Or.inr (Finset.mem_singleton.mp (support_monomial_subset hq))
        · simp only [Q, hkS, ↓reduceIte, sub_eq_add_neg] at hq
          rcases Finset.mem_union.mp (support_add hq) with hq1 | hq2
          · rw [← C_1, mem_support_iff, coeff_C] at hq1
            left
            by_contra hne
            simp [Ne.symm hne] at hq1
          · rw [mem_support_iff] at hq2
            simp only [X, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg, Pi.neg_apply,
              coeff_monomial, ne_eq, neg_eq_zero, ite_eq_right_iff, Classical.not_imp] at hq2
            refine Or.inr ?_
            by_contra hne
            apply hq2
            show (MvPolynomial.coeff q (-(monomial (Finsupp.single k 1) 1)) : R) = 0
            rw [show (-(monomial (Finsupp.single k 1) (1:R))) = monomial (Finsupp.single k 1) (-1) by simp [MvPolynomial.monomial, AddMonoidAlgebra.single_neg], MvPolynomial.coeff_monomial, if_neg (Ne.symm hne)]
      rcases hq_cases with rfl | rfl
      · exact ⟨Nat.zero_le 1, fun j _ ↦ rfl⟩
      · exact ⟨by simp, fun j hj ↦ Finsupp.single_eq_of_ne hj⟩
    refine ⟨(mem_restrictDegree_one_iff _).mpr fun m hm j ↦ ?_, fun m hm j hj ↦ ?_⟩
    · obtain ⟨q, hq, p, hp, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
      by_cases hjk : j = k
      · subst hjk
        rw [Finsupp.add_apply, ih.2 p hp j hk, add_zero]
        exact (hQ q hq).1
      · rw [Finsupp.add_apply, (hQ q hq).2 j hjk, zero_add]
        exact (mem_restrictDegree_one_iff _).mp ih.1 p hp j
    · obtain ⟨q, hq, p, hp, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hm)
      have hjk : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_insert_self k s)
      have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
      rw [Finsupp.add_apply, (hQ q hq).2 j hjk, ih.2 p hp j hjs, add_zero]

section LagrangeBasis

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Multilinear Lagrange basis polynomial `∏ i : σ, if i ∈ S then X i else 1 - X i` on the
Boolean cube `{0, 1}^σ`. -/
noncomputable def boolLagrangeBasis (S : Finset σ) : MvPolynomial σ R :=
  ∏ i : σ, if i ∈ S then X i else 1 - X i

/-- Definitional product formula for `boolLagrangeBasis`. -/
theorem boolLagrangeBasis_def (S : Finset σ) :
    (boolLagrangeBasis S : MvPolynomial σ R) = ∏ i : σ, if i ∈ S then X i else 1 - X i := by
  rfl

/-- Evaluating `boolLagrangeBasis S` at `boolCubeVec T` gives `1` if `T = S` and `0` otherwise. -/
@[simp]
theorem eval_boolLagrangeBasis (S T : Finset σ) :
    eval (boolCubeVec T) (boolLagrangeBasis S : MvPolynomial σ R) = if T = S then 1 else 0 := by
  rw [boolLagrangeBasis_def, map_prod]
  by_cases hTS : T = S
  · subst hTS
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    by_cases hi : i ∈ T <;> simp [hi]
  · simp only [hTS, ↓reduceIte]
    have hex : ∃ i : σ, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hall
      apply hTS
      ext i
      by_cases hS : i ∈ S <;> by_cases hT : i ∈ T
      · simp [hS, hT]
      · exact False.elim (hall ⟨i, Or.inl ⟨hS, hT⟩⟩)
      · exact False.elim (hall ⟨i, Or.inr ⟨hS, hT⟩⟩)
      · simp [hS, hT]
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    rcases hi₀ with ⟨hS, hT⟩ | ⟨hS, hT⟩ <;> simp [hS, hT]

/-- Every Boolean Lagrange basis polynomial `boolLagrangeBasis S` belongs to
`MvPolynomial.restrictDegree σ R 1`. -/
theorem mem_restrictDegree_one_boolLagrangeBasis (S : Finset σ) :
    (boolLagrangeBasis S : MvPolynomial σ R) ∈ MvPolynomial.restrictDegree σ R 1 := by
  rw [boolLagrangeBasis_def]
  exact (mem_restrictDegree_one_prod_boolFactor Finset.univ S).1

end LagrangeBasis

/-! ### 3. Canonical multilinear interpolant and uniqueness on `{0, 1}^σ` -/

section Interpolation

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Canonical multilinear interpolant `∑ S : Finset σ, C (g S) * boolLagrangeBasis S` of a
function `g : Finset σ → R` on the Boolean cube `{0, 1}^σ`. -/
noncomputable def multilinearInterpolant (g : Finset σ → R) : MvPolynomial σ R :=
  ∑ S : Finset σ, C (g S) * boolLagrangeBasis S

/-- Definitional sum formula for `multilinearInterpolant`. -/
theorem multilinearInterpolant_def (g : Finset σ → R) :
    multilinearInterpolant g = ∑ S : Finset σ, C (g S) * boolLagrangeBasis S := by
  rfl

/-- The canonical interpolant `multilinearInterpolant g` belongs to
`MvPolynomial.restrictDegree σ R 1`. -/
theorem mem_restrictDegree_one_multilinearInterpolant (g : Finset σ → R) :
    multilinearInterpolant g ∈ MvPolynomial.restrictDegree σ R 1 := by
  rw [multilinearInterpolant_def]
  refine Submodule.sum_mem (MvPolynomial.restrictDegree σ R 1) fun S _ ↦ ?_
  rw [← smul_eq_C_mul]
  exact Submodule.smul_mem _ (g S) (mem_restrictDegree_one_boolLagrangeBasis S)

/-- Evaluating `multilinearInterpolant g` at `boolCubeVec T` recovers `g T`. -/
@[simp]
theorem eval_multilinearInterpolant (g : Finset σ → R) (T : Finset σ) :
    eval (boolCubeVec T) (multilinearInterpolant g) = g T := by
  rw [multilinearInterpolant_def, map_sum]
  have hterm : ∀ S : Finset σ,
      eval (boolCubeVec T) (C (g S) * boolLagrangeBasis S) = if T = S then g S else 0 := by
    intro S
    rw [map_mul, eval_C, eval_boolLagrangeBasis]
    by_cases hTS : T = S <;> simp [hTS]
  simp [hterm]

end Interpolation

section Uniqueness

variable {σ R : Type*} [DecidableEq σ] [CommRing R]

/-- Any polynomial `f ∈ MvPolynomial.restrictDegree σ R 1` that vanishes at every Boolean cube
vector `boolCubeVec S` is identically zero. -/
theorem eq_zero_of_eval_boolCubeVec_eq_zero {f : MvPolynomial σ R}
    (hf : f ∈ MvPolynomial.restrictDegree σ R 1)
    (heval : ∀ S : Finset σ, eval (boolCubeVec S) f = 0) :
    f = 0 := by
  let 𝒜 : Finset (Finset σ) := f.support.image Finsupp.support
  have hcoeff : ∀ (k : ℕ) (S : Finset σ), S.card = k →
      f.coeff (indicatorMonomial S) = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro S hScard
      by_cases hS : S ∈ 𝒜
      · have h1 := heval S
        rw [eval_eq_sum_image_support_of_mem_restrictDegree_one hf] at h1
        simp only [prod_boolCubeVec, mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h1
        change (∑ T ∈ 𝒜.filter (fun T ↦ T ⊆ S), f.coeff (indicatorMonomial T)) = 0 at h1
        have hSfilt : S ∈ 𝒜.filter (fun T ↦ T ⊆ S) :=
          Finset.mem_filter.mpr ⟨hS, Finset.Subset.rfl⟩
        rw [← Finset.insert_erase hSfilt,
          Finset.sum_insert (Finset.notMem_erase S (𝒜.filter (fun T ↦ T ⊆ S)))] at h1
        have hrest : (∑ T ∈ (𝒜.filter (fun T ↦ T ⊆ S)).erase S,
            f.coeff (indicatorMonomial T)) = 0 := by
          refine Finset.sum_eq_zero fun T hT ↦ ?_
          have hT_ne : T ≠ S := Finset.ne_of_mem_erase hT
          have hT_sub : T ⊆ S := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hT)).2
          have hT_lt : T.card < k :=
            hScard ▸ Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hT_sub, hT_ne⟩)
          exact ih T.card hT_lt T rfl
        rw [hrest, add_zero] at h1
        exact h1
      · have hnot : indicatorMonomial S ∉ f.support := by
          intro hmem
          apply hS
          rw [Finset.mem_image]
          exact ⟨indicatorMonomial S, hmem, indicatorMonomial_support S⟩
        exact notMem_support_iff.mp hnot
  ext m
  simp only [MvPolynomial.coeff_zero]
  by_cases hm : ∀ i : σ, m i ≤ 1
  · rw [eq_indicatorMonomial_support_of_le_one hm]
    exact hcoeff m.support.card m.support rfl
  · have hnot : m ∉ f.support := fun hmem ↦ hm ((mem_restrictDegree_one_iff f).mp hf m hmem)
    exact notMem_support_iff.mp hnot

/-- Two polynomials in `MvPolynomial.restrictDegree σ R 1` that agree on all Boolean cube vectors
`boolCubeVec S` are equal. -/
theorem eq_of_eval_boolCubeVec_eq {f₁ f₂ : MvPolynomial σ R}
    (hf₁ : f₁ ∈ MvPolynomial.restrictDegree σ R 1)
    (hf₂ : f₂ ∈ MvPolynomial.restrictDegree σ R 1)
    (heval : ∀ S : Finset σ, eval (boolCubeVec S) f₁ = eval (boolCubeVec S) f₂) :
    f₁ = f₂ := by
  refine sub_eq_zero.mp (eq_zero_of_eval_boolCubeVec_eq_zero
    ((MvPolynomial.restrictDegree σ R 1).sub_mem hf₁ hf₂) fun S ↦ ?_)
  rw [map_sub, heval S, sub_self]

/-- **Existence and uniqueness of multilinear interpolation on the Boolean cube**: for every
`g : Finset σ → R` over a finite index type `σ`, there exists a unique polynomial
`f ∈ MvPolynomial.restrictDegree σ R 1` such that `eval (boolCubeVec S) f = g S` for every
`S : Finset σ`. -/
theorem existsUnique_multilinear_on_boolCube [Finite σ] (g : Finset σ → R) :
    ∃! f : MvPolynomial σ R,
      f ∈ MvPolynomial.restrictDegree σ R 1 ∧
        ∀ S : Finset σ, eval (boolCubeVec S) f = g S := by
  let _ : Fintype σ := Fintype.ofFinite σ
  refine ⟨multilinearInterpolant g,
    ⟨mem_restrictDegree_one_multilinearInterpolant g, eval_multilinearInterpolant g⟩, ?_⟩
  rintro f ⟨hf_multi, hf_eval⟩
  exact eq_of_eval_boolCubeVec_eq hf_multi (mem_restrictDegree_one_multilinearInterpolant g)
    fun S ↦ (hf_eval S).trans (eval_multilinearInterpolant g S).symm

end Uniqueness

/-! ### 4. Concrete positive and negative witnesses on `Fin 2` over `ℤ` -/

section Witnesses

/-- Positive interpolation witness on `Fin 2` over `ℤ`: the polynomial `X 0 + X 1 - X 0 * X 1`
lies in `MvPolynomial.restrictDegree (Fin 2) ℤ 1`, agrees with the binary Boolean OR indicator
`fun S ↦ if S.Nonempty then 1 else 0` on all Boolean cube points, and therefore equals its
canonical `multilinearInterpolant`. -/
theorem boolOr_fin_two_witness :
    (X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℤ) ∈
        MvPolynomial.restrictDegree (Fin 2) ℤ 1 ∧
      (∀ S : Finset (Fin 2),
        eval (boolCubeVec S) (X 0 + X 1 - X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
          if S.Nonempty then 1 else 0) ∧
      multilinearInterpolant (fun S : Finset (Fin 2) ↦ if S.Nonempty then (1 : ℤ) else 0) =
        X 0 + X 1 - X 0 * X 1 := by
  let p : MvPolynomial (Fin 2) ℤ := X 0 + X 1 - X 0 * X 1
  have hp_mem : p ∈ MvPolynomial.restrictDegree (Fin 2) ℤ 1 := by
    refine (MvPolynomial.restrictDegree (Fin 2) ℤ 1).sub_mem
      ((MvPolynomial.restrictDegree (Fin 2) ℤ 1).add_mem
        (X_mem_restrictDegree_one 0) (X_mem_restrictDegree_one 1)) ?_
    have hexp : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 =
        indicatorMonomial ({0, 1} : Finset (Fin 2)) := by
      ext i
      fin_cases i <;> simp
    have hmul : (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) =
        monomial (indicatorMonomial ({0, 1} : Finset (Fin 2))) 1 := by
      rw [X, X, MvPolynomial.monomial_mul, one_mul, hexp]
    rw [hmul]
    exact monomial_indicatorMonomial_mem_restrictDegree_one {0, 1} 1
  have hp_eval : ∀ S : Finset (Fin 2),
      eval (boolCubeVec S) p = if S.Nonempty then 1 else 0 := by
    intro S
    have hne : S.Nonempty ↔ (0 : Fin 2) ∈ S ∨ (1 : Fin 2) ∈ S := by
      constructor
      · rintro ⟨i, hi⟩
        fin_cases i
        · exact Or.inl hi
        · exact Or.inr hi
      · rintro (h0 | h1)
        · exact ⟨0, h0⟩
        · exact ⟨1, h1⟩
    simp only [p, map_sub, map_add, map_mul, eval_X, boolCubeVec_apply, hne]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;> simp [h0, h1]
  refine ⟨hp_mem, hp_eval, ?_⟩
  exact eq_of_eval_boolCubeVec_eq
    (mem_restrictDegree_one_multilinearInterpolant _) hp_mem fun S ↦ by
      rw [eval_multilinearInterpolant, hp_eval S]

/-- Negative witness on `Fin 2` over `ℤ`: `X 0 ^ 2` does not belong to
`MvPolynomial.restrictDegree (Fin 2) ℤ 1`. -/
theorem X_zero_sq_notMem_restrictDegree_one_fin_two :
    (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) ∉ MvPolynomial.restrictDegree (Fin 2) ℤ 1 := by
  intro hmem
  have hsq : (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) = monomial (Finsupp.single 0 2) 1 := by
    rw [X_pow_eq_monomial]
  have hsupp : Finsupp.single (0 : Fin 2) 2 ∈ (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ).support := by
    rw [hsq, mem_support_iff, coeff_monomial]
    simp
  have hle := (mem_restrictDegree_one_iff _).mp hmem _ hsupp 0
  simp at hle

/-- Sharpness witness showing non-uniqueness without the `MvPolynomial.restrictDegree` hypothesis:
`X 0 ^ 2` and `X 0` agree on every Boolean cube vector `boolCubeVec S` in `Fin 2` over `ℤ`, even
though `X 0 ^ 2 ≠ X 0`. -/
theorem X_zero_sq_eval_boolCubeVec_fin_two (S : Finset (Fin 2)) :
    eval (boolCubeVec S) (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) =
      eval (boolCubeVec S) (X 0 : MvPolynomial (Fin 2) ℤ) := by
  simp only [map_pow, eval_X, boolCubeVec_apply]
  split_ifs <;> norm_num

end Witnesses

end MvPolynomial

/- ===== inlined: PaperLib/LinearAlgebra/Matrix/MultilinearRank.lean ===== -/
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/



/-!
# Multilinear Matrix Polynomials and Hadamard Rank Bounds

This module develops entrywise evaluation of multivariate polynomials at families of matrices and
proves the exponential multilinear matrix rank bound via iterated Hadamard products, together with
the rank lower bound for off-diagonal all-ones (`J - I`) matrices and concrete witnesses over
`ℚ` and characteristic-`2` fields (all proved unconditionally using only standard Lean axioms):

1. **Entrywise matrix polynomial evaluation and iterated Hadamard products**: for
   `B : Fin d → Matrix M N R` and `T : Finset (Fin d)`, `(hadamardProd B T) i j` equals
   `∏ h ∈ T, B h i j`, equals the all-ones rank-one matrix `Matrix.vecMulVec 1 1` when `T = ∅`,
   and satisfies `(hadamardProd B T).rank ≤ n ^ T.card` over any field `F` whenever
   `(B h).rank ≤ n` for all `h ∈ T`.
2. **Multilinear Hadamard expansion and rank bound**: when
   `f ∈ MvPolynomial.restrictDegree (Fin d) F 1`, `evalMatrix f B` expands as a linear combination
   of `hadamardProd B T` over `T : Finset (Fin d)`, yielding `(evalMatrix f B).rank ≤ (n + 1) ^ d`.
3. **Rank lower bound for `J - I`**: any square matrix `P : Matrix H H F` with `0` on the diagonal
   and `1` off the diagonal satisfies `Fintype.card H - 1 ≤ P.rank`, proved via
   `Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1) + (-P) = 1`.
4. **Concrete witnesses**: `J - I` on `Fin 3` has rank `3` over `ℚ` and rank `2 = 3 - 1` in
   characteristic `2` (tightness), binary Boolean OR on two rank-`1` matrices achieves rank
   `3 ≤ (1 + 1)^2`, and the non-multilinear polynomial `1 + X 0 + X 0 ^ 2` violates the
   `(1 + 1)^1 = 2` bound on a rank-`1` matrix.

## Main definitions

* `Matrix.evalMatrix`: entrywise evaluation of `f : MvPolynomial (Fin d) R` at
  `B : Fin d → Matrix M N R` (with `Matrix.evalMatrix_def`, `Matrix.evalMatrix_apply`).
* `Matrix.hadamardProd`: iterated Hadamard product over `T : Finset (Fin d)` (with
  `Matrix.hadamardProd_def`, `Matrix.hadamardProd_apply`).

## Main results

* `Matrix.hadamardProd_empty`, `Matrix.hadamardProd_insert`: base and step identities for
  iterated Hadamard products.
* `Matrix.rank_hadamardProd_le`: Hadamard-product rank bound
  `(hadamardProd B T).rank ≤ n ^ T.card`.
* `Matrix.evalMatrix_eq_sum_hadamardProd_of_mem_restrictDegree`: multilinear decomposition into
  iterated Hadamard products.
* `Matrix.rank_evalMatrix_multilinear_le`: multilinear matrix rank bound
  `(evalMatrix f B).rank ≤ (n + 1) ^ d`.
* `Matrix.card_sub_one_le_rank_vecMulVec_sub_one`: lower bound `Fintype.card H - 1 ≤ P.rank`
  for `J - I`.
* `Matrix.rank_vecMulVec_sub_one_fin_three_rat`,
  `Matrix.exists_field_rank_vecMulVec_sub_one_fin_three_eq_two`,
  `Matrix.evalMatrix_boolOr_fin_three_rat_witness`,
  `Matrix.not_rank_evalMatrix_le_of_non_multilinear_witness`: concrete sharpness, positive, and
  non-multilinear counterexample witnesses.

## References

* Roger A. Horn and Charles R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press,
  1991, ISBN 978-0-521-30587-7, doi:10.1017/cbo9780511840371.
* Noga Alon, "Perturbed Identity Matrices Have High Rank: Proof and Applications",
  *Combinatorics, Probability and Computing* **18** (2008), no. 1–2, 3–15,
  doi:10.1017/s0963548307008917.
* Richard P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  ISBN 978-0-521-56069-6, doi:10.1017/cbo9780511609589.
-/


open scoped Matrix

namespace Matrix

/-! ### 1. Entrywise matrix evaluation and iterated Hadamard products -/

section EntrywiseAndHadamard

/-- Entrywise evaluation matrix `(evalMatrix f B) i j = MvPolynomial.eval (fun h ↦ B h i j) f`
of a multivariate polynomial `f : MvPolynomial (Fin d) R` at a family of matrices
`B : Fin d → Matrix M N R`. -/
noncomputable def evalMatrix {M N R : Type*} [CommSemiring R] {d : ℕ}
    (f : MvPolynomial (Fin d) R) (B : Fin d → Matrix M N R) : Matrix M N R :=
  Matrix.of fun i j ↦ MvPolynomial.eval (fun h ↦ B h i j) f

/-- Unapplied definitional formula for `Matrix.evalMatrix`. -/
theorem evalMatrix_def {M N R : Type*} [CommSemiring R] {d : ℕ}
    (f : MvPolynomial (Fin d) R) (B : Fin d → Matrix M N R) :
    evalMatrix f B = Matrix.of fun i j ↦ MvPolynomial.eval (fun h ↦ B h i j) f := by
  rfl

/-- Pointwise entry formula for `Matrix.evalMatrix`. -/
@[simp]
theorem evalMatrix_apply {M N R : Type*} [CommSemiring R] {d : ℕ}
    (f : MvPolynomial (Fin d) R) (B : Fin d → Matrix M N R) (i : M) (j : N) :
    evalMatrix f B i j = MvPolynomial.eval (fun h ↦ B h i j) f := by
  rfl

/-- Iterated Hadamard product of a family of matrices `B : Fin d → Matrix M N R` indexed by a
finite subset `T : Finset (Fin d)`, defined entrywise by `∏ h ∈ T, B h i j`. -/
def hadamardProd {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) (T : Finset (Fin d)) : Matrix M N R :=
  Matrix.of fun i j ↦ ∏ h ∈ T, B h i j

/-- Unapplied definitional formula for `Matrix.hadamardProd`. -/
theorem hadamardProd_def {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) (T : Finset (Fin d)) :
    hadamardProd B T = Matrix.of fun i j ↦ ∏ h ∈ T, B h i j := by
  rfl

/-- Pointwise entry formula for `Matrix.hadamardProd`. -/
@[simp]
theorem hadamardProd_apply {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) (T : Finset (Fin d)) (i : M) (j : N) :
    hadamardProd B T i j = ∏ h ∈ T, B h i j := by
  rfl

/-- The empty iterated Hadamard product equals the all-ones outer product
`Matrix.vecMulVec 1 1`. -/
theorem hadamardProd_empty {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) :
    hadamardProd B ∅ = Matrix.vecMulVec (fun _ : M ↦ (1 : R)) (fun _ : N ↦ (1 : R)) := by
  ext i j
  simp [Matrix.vecMulVec_apply]

/-- Inserting an element `h ∉ T` multiplies the iterated Hadamard product on the left by `B h`. -/
theorem hadamardProd_insert {M N R : Type*} [CommSemiring R] {d : ℕ}
    (B : Fin d → Matrix M N R) {h : Fin d} {T : Finset (Fin d)} (hh : h ∉ T) :
    hadamardProd B (insert h T) = B h ⊙ hadamardProd B T := by
  ext i j
  simp [Finset.prod_insert hh]

/-- **Hadamard-product rank inequality**: if `(B h).rank ≤ n` for every `h ∈ T`, then
`(hadamardProd B T).rank ≤ n ^ T.card`. -/
theorem rank_hadamardProd_le {M N F : Type*} [Field F] [Fintype N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (T : Finset (Fin d)) (hB : ∀ h ∈ T, (B h).rank ≤ n) :
    (hadamardProd B T).rank ≤ n ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    rw [hadamardProd_empty, Finset.card_empty, pow_zero]
    exact Matrix.rank_vecMulVec_le _ _
  | @insert h T hh ih =>
    rw [hadamardProd_insert B hh, Finset.card_insert_of_notMem hh, pow_succ']
    have hBh : (B h).rank ≤ n := hB h (Finset.mem_insert_self h T)
    have hBT : (hadamardProd B T).rank ≤ n ^ T.card :=
      ih (fun k hk ↦ hB k (Finset.mem_insert_of_mem hk))
    calc
      (B h ⊙ hadamardProd B T).rank
          ≤ (B h).rank * (hadamardProd B T).rank :=
            Matrix.rank_hadamard_le_aux (B h) (hadamardProd B T)
      _ ≤ n * n ^ T.card := Nat.mul_le_mul hBh hBT

end EntrywiseAndHadamard

/-! ### 2. Multilinear Hadamard expansion and rank bound -/

section MultilinearRankBound

/-- Expansion of `evalMatrix f B` as a linear combination of iterated Hadamard products
`hadamardProd B T` whenever `f ∈ MvPolynomial.restrictDegree (Fin d) R 1`. -/
theorem evalMatrix_eq_sum_hadamardProd_of_mem_restrictDegree {M N R : Type*} [CommSemiring R]
    {d : ℕ} {f : MvPolynomial (Fin d) R}
    (hf : f ∈ MvPolynomial.restrictDegree (Fin d) R 1) (B : Fin d → Matrix M N R) :
    evalMatrix f B =
      ∑ T : Finset (Fin d), f.coeff (MvPolynomial.indicatorMonomial T) • hadamardProd B T := by
  ext i j
  rw [evalMatrix_apply,
    MvPolynomial.eval_eq_sum_subsets_of_mem_restrictDegree_one hf (fun h ↦ B h i j)]
  simp [Matrix.sum_apply]

private theorem rank_smul_le {M N F : Type*} [Field F] [Fintype N]
    (c : F) (A : Matrix M N F) :
    (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · subst hc
    simp
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

private theorem rank_sum_le {ι M N F : Type*} [Field F] [Fintype N]
    (s : Finset ι) (A : ι → Matrix M N F) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Matrix.rank_add_le_aux (A i) (∑ j ∈ s, A j)).trans (Nat.add_le_add_left ih _)

private theorem sum_pow_card_subsets (d n : ℕ) :
    (∑ T : Finset (Fin d), n ^ T.card) = (n + 1) ^ d := by
  have hprod := Finset.prod_one_add (Finset.univ : Finset (Fin d)) (f := fun _ ↦ n)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.powerset_univ] at hprod
  simpa [add_comm] using hprod.symm

/-- **Multilinear matrix polynomial rank bound**: if `B : Fin d → Matrix M N F` satisfies
`(B h).rank ≤ n` for all `h : Fin d` and `f ∈ MvPolynomial.restrictDegree (Fin d) F 1`, then
`(evalMatrix f B).rank ≤ (n + 1) ^ d`. -/
theorem rank_evalMatrix_multilinear_le {M N F : Type*} [Field F] [Fintype N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (hB : ∀ h : Fin d, (B h).rank ≤ n)
    {f : MvPolynomial (Fin d) F} (hf : f ∈ MvPolynomial.restrictDegree (Fin d) F 1) :
    (evalMatrix f B).rank ≤ (n + 1) ^ d := by
  rw [evalMatrix_eq_sum_hadamardProd_of_mem_restrictDegree hf B]
  calc
    (∑ T : Finset (Fin d), f.coeff (MvPolynomial.indicatorMonomial T) • hadamardProd B T).rank
        ≤ ∑ T : Finset (Fin d),
            (f.coeff (MvPolynomial.indicatorMonomial T) • hadamardProd B T).rank :=
          rank_sum_le Finset.univ _
    _ ≤ ∑ T : Finset (Fin d), (hadamardProd B T).rank :=
          Finset.sum_le_sum fun _ _ ↦ rank_smul_le _ _
    _ ≤ ∑ T : Finset (Fin d), n ^ T.card :=
          Finset.sum_le_sum fun T _ ↦ rank_hadamardProd_le B T (fun h _ ↦ hB h)
    _ = (n + 1) ^ d := sum_pow_card_subsets d n

end MultilinearRankBound

/-! ### 3. Rank lower bound for `J - I` and concrete witnesses -/

section LowerBoundAndWitnesses

/-- **Rank lower bound for `J - I`**: over any field `F`, any matrix `P : Matrix H H F` with
diagonal entries `0` and off-diagonal entries `1` satisfies `Fintype.card H - 1 ≤ P.rank`. -/
theorem card_sub_one_le_rank_vecMulVec_sub_one {H F : Type*} [Field F] [Fintype H] [DecidableEq H]
    {P : Matrix H H F} (hP : ∀ h t : H, P h t = if h = t then 0 else 1) :
    Fintype.card H - 1 ≤ P.rank := by
  let J : Matrix H H F := Matrix.vecMulVec (fun _ : H ↦ (1 : F)) (fun _ : H ↦ (1 : F))
  have hId : (1 : Matrix H H F) = J + (-P) := by
    ext h t
    simp only [J, Matrix.add_apply, Matrix.neg_apply, Matrix.vecMulVec_apply, mul_one,
      hP h t, Matrix.one_apply]
    by_cases hht : h = t <;> simp [hht]
  have h1 : Fintype.card H ≤ J.rank + P.rank := by
    calc
      Fintype.card H
          = (1 : Matrix H H F).rank := Matrix.rank_one.symm
      _ = (J + (-P)).rank := by rw [hId]
      _ ≤ J.rank + (-P).rank := Matrix.rank_add_le_aux J (-P)
      _ = J.rank + P.rank := by rw [Matrix.rank_neg_aux]
  have hJ : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  omega

end LowerBoundAndWitnesses

end Matrix

/- ===== inlined: PaperLib/LinearAlgebra/Matrix/ModularSmithForm.lean ===== -/
/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/



/-!
# Coefficient Extraction and Smith Normal Form over $\mathbb{Z}_{q^b}$

This module develops the prime-power coefficient extraction map
$\tau_q : \mathbb{Z}_{q^b} \to \mathbb{Z}_q$ on the ideal $q^{b-1}\mathbb{Z}_{q^b}$, a
rectangular Smith normal form over $\mathbb{Z}_{q^b}$ for prime $q$, and the resulting rank bound
for $\tau_q$ applied entrywise to matrix products lying in $q^{b-1}\mathbb{Z}_{q^b}$. All
definitions and results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `ZMod.tauCoeff`: the coefficient extraction map
  $\tau_q(a) = \lfloor a.\mathrm{val} / q^{b-1} \rfloor \bmod q$ from $\mathbb{Z}_{q^b}$ to
  $\mathbb{Z}_q$.
* `Matrix.IsSmithDiagonal`: predicate characterizing rectangular matrices having at most one
  nonzero entry in each row and column.

## Main results

* `ZMod.tauCoeff_def`, `ZMod.tauCoeff_apply`, `ZMod.tauCoeff_zero`, `ZMod.tauCoeff_mul_pow`,
  `ZMod.eq_pow_mul_div_of_dvd`, `ZMod.dvd_val_pow_mul`,
  `ZMod.natCast_pow_sub_one_dvd_iff_dvd_val`, `ZMod.tauCoeff_add_of_dvd`,
  `ZMod.tauCoeff_sum_of_dvd`, `ZMod.tauCoeff_mul_of_dvd`,
  `ZMod.tauCoeff_ne_zero_of_dvd_of_ne_zero`: ideal-membership equivalence in $\mathbb{Z}_{q^b}$,
  $\mathbb{Z}_{q^b}$-linearity of `ZMod.tauCoeff` on $q^{b-1}\mathbb{Z}_{q^b}$, and nonvanishing on
  nonzero ideal elements.
* `Matrix.isSmithDiagonal_def`, `Matrix.isSmithDiagonal_iff`, `Matrix.isSmithDiagonal_zero`,
  `Matrix.isSmithDiagonal_diagonal`, `Matrix.isSmithDiagonal_one`,
  `Matrix.isSmithDiagonal_transpose`: basic API and closure properties of `Matrix.IsSmithDiagonal`.
* `Matrix.exists_smith_normal_form_zmod_pow`: every finite rectangular matrix over
  $\mathbb{Z}_{q^b}$ ($q$ prime) factors as $X = A D B$ with invertible $A, B$ and a Smith
  diagonal matrix $D$ supported on at most $|N|$ rows.
* `Matrix.rank_tauCoeff_mul_le`, `Matrix.rank_tauCoeff_mul_le_of_dvd_val`: if
  $X \in \mathbb{Z}_{q^b}^{M \times n}$ and $Y \in \mathbb{Z}_{q^b}^{n \times N}$ have product
  entries in $q^{b-1}\mathbb{Z}_{q^b}$, then the $\mathbb{F}_q$-matrix $(\tau_q((XY)_{ij}))$ has
  rank at most $n$.
* `Matrix.rank_tauCoeff_mul_le_witness_fin2`,
  `Matrix.not_rank_tauCoeff_mul_le_without_dvd_witness`,
  `Matrix.not_isSmithDiagonal_witness_fin2`: concrete $2 \times 2$ witnesses over $\mathbb{Z}_4$
  showing sharpness of the rank bound and ideal-divisibility hypothesis, and a non-diagonal matrix
  refuting `Matrix.IsSmithDiagonal`.

## References

* J. A. Howell, *Spans in the module $(\mathbb{Z}_m)^s$*, Linear and Multilinear Algebra **19**
  (1986), no. 1, 67–77, `doi:10.1080/03081088608817705`.
* C. C. Mac Duffee, *The Theory of Matrices*, Ergebnisse der Mathematik und ihrer Grenzgebiete,
  Vol. 2, Springer, Berlin, 1933, `doi:10.1007/978-3-642-99234-6`, `ISBN 978-3-642-98421-1`.
* N. Bourbaki, *Algebra. I. Chapters 1–3*, Springer-Verlag, Berlin, 1998, `ISBN 3-540-64243-9`.

## Tags

Smith normal form, prime-power modular ring, ZMod, matrix rank, coefficient extraction
-/


namespace ZMod

/-! ### Part 1: The coefficient extraction map on prime-power modular rings -/

/-- For `a : ZMod (q ^ b)`, `ZMod.tauCoeff q b a : ZMod q` extracts the coefficient of
`q ^ (b - 1)` modulo `q`, defined as `((a.val / q ^ (b - 1) : ℕ) : ZMod q)`. On the ideal
`q ^ (b - 1) * ZMod (q ^ b)`, this behaves as a `ZMod (q ^ b)`-linear map into `ZMod q`. -/
def tauCoeff (q b : ℕ) (a : ZMod (q ^ b)) : ZMod q :=
  ((a.val / q ^ (b - 1) : ℕ) : ZMod q)

/-- Definitional equation for `ZMod.tauCoeff`. -/
theorem tauCoeff_def (q b : ℕ) :
    tauCoeff q b = fun a : ZMod (q ^ b) ↦ ((a.val / q ^ (b - 1) : ℕ) : ZMod q) := by
  rfl

/-- Entrywise evaluation of `ZMod.tauCoeff`. -/
theorem tauCoeff_apply (q b : ℕ) (a : ZMod (q ^ b)) :
    tauCoeff q b a = ((a.val / q ^ (b - 1) : ℕ) : ZMod q) := by
  rfl

/-- `ZMod.tauCoeff` sends `0` to `0`. -/
@[simp]
theorem tauCoeff_zero (q b : ℕ) : tauCoeff q b 0 = 0 := by
  simp [tauCoeff_apply]

private theorem val_pow_mul {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c).val = q ^ (b - 1) * (c.val % q) := by
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne'⟩
  have hqb : q ^ b = q ^ (b - 1) * q := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  have h1 : (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c) =
      ((q ^ (b - 1) * c.val : ℕ) : ZMod (q ^ b)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hmod : (q ^ (b - 1) * c.val) % (q ^ b) = q ^ (b - 1) * (c.val % q) := by
    conv_lhs => rhs; rw [hqb]
    exact Nat.mul_mod_mul_left (q ^ (b - 1)) c.val q
  rw [h1, ZMod.val_natCast, hmod]

/-- For `0 < q` and `1 ≤ b`, `tauCoeff q b (q ^ (b - 1) * c) = ZMod.cast c`. -/
theorem tauCoeff_mul_pow {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    tauCoeff q b (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c) = ZMod.cast c := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [tauCoeff_apply, val_pow_mul hq hb c, Nat.mul_div_right _ (pow_pos hq (b - 1)),
    ZMod.cast_eq_val, ZMod.natCast_mod]

/-- Any `a : ZMod (q ^ b)` with `q ^ (b - 1) ∣ a.val` factors in `ZMod (q ^ b)` as
`q ^ (b - 1)` times `((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))`. -/
theorem eq_pow_mul_div_of_dvd {q b : ℕ} (hq : 0 < q) {a : ZMod (q ^ b)}
    (ha : q ^ (b - 1) ∣ a.val) :
    a = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * ((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b)) := by
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne'⟩
  rw [← Nat.cast_mul, Nat.mul_div_cancel' ha, ZMod.natCast_zmod_val]

/-- Any multiple `q ^ (b - 1) * c` in `ZMod (q ^ b)` has `.val` divisible by `q ^ (b - 1)`. -/
theorem dvd_val_pow_mul {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    q ^ (b - 1) ∣ (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c).val := by
  rw [val_pow_mul hq hb c]
  exact dvd_mul_right (q ^ (b - 1)) (c.val % q)

/-- For `0 < q` and `1 ≤ b`, ring divisibility by `((q ^ (b - 1) : ℕ) : ZMod (q ^ b))` is
equivalent to natural-number divisibility `q ^ (b - 1) ∣ a.val`. -/
theorem natCast_pow_sub_one_dvd_iff_dvd_val {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} :
    ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ a ↔ q ^ (b - 1) ∣ a.val := by
  constructor
  · rintro ⟨c, rfl⟩
    exact dvd_val_pow_mul hq hb c
  · intro ha
    exact ⟨((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b)), eq_pow_mul_div_of_dvd hq ha⟩

/-- Additivity of `ZMod.tauCoeff` and closure of `q ^ (b - 1) ∣ _.val` under addition. -/
theorem tauCoeff_add_of_dvd {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a₁ a₂ : ZMod (q ^ b)} (ha₁ : q ^ (b - 1) ∣ a₁.val) (ha₂ : q ^ (b - 1) ∣ a₂.val) :
    (q ^ (b - 1) ∣ (a₁ + a₂).val) ∧
      tauCoeff q b (a₁ + a₂) = tauCoeff q b a₁ + tauCoeff q b a₂ := by
  let c₁ : ZMod (q ^ b) := ((a₁.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))
  let c₂ : ZMod (q ^ b) := ((a₂.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))
  have h₁ : a₁ = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c₁ := eq_pow_mul_div_of_dvd hq ha₁
  have h₂ : a₂ = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c₂ := eq_pow_mul_div_of_dvd hq ha₂
  have hsum : a₁ + a₂ = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * (c₁ + c₂) := by
    rw [h₁, h₂, mul_add]
  refine ⟨hsum ▸ dvd_val_pow_mul hq hb (c₁ + c₂), ?_⟩
  have hdvd : q ∣ q ^ b := dvd_pow_self q (by omega)
  rw [hsum, tauCoeff_mul_pow hq hb, ZMod.cast_add hdvd c₁ c₂]
  have ht₁ : tauCoeff q b a₁ = ZMod.cast c₁ := by rw [h₁, tauCoeff_mul_pow hq hb]
  have ht₂ : tauCoeff q b a₂ = ZMod.cast c₂ := by rw [h₂, tauCoeff_mul_pow hq hb]
  rw [ht₁, ht₂]

/-- Finite-sum linearity of `ZMod.tauCoeff` on elements whose `.val` is divisible by
`q ^ (b - 1)`. -/
theorem tauCoeff_sum_of_dvd {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) {ι : Type*}
    (s : Finset ι) (f : ι → ZMod (q ^ b)) (hf : ∀ i ∈ s, q ^ (b - 1) ∣ (f i).val) :
    (q ^ (b - 1) ∣ (∑ i ∈ s, f i).val) ∧
      tauCoeff q b (∑ i ∈ s, f i) = ∑ i ∈ s, tauCoeff q b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hfi : q ^ (b - 1) ∣ (f i).val := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, q ^ (b - 1) ∣ (f j).val :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rcases ih hfs with ⟨hdvd_s, htau_s⟩
    rcases tauCoeff_add_of_dvd hq hb hfi hdvd_s with ⟨hdvd_ins, htau_ins⟩
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨hdvd_ins, htau_ins.trans (by rw [htau_s])⟩

/-- Scalar equivariance of `ZMod.tauCoeff` on `q ^ (b - 1) * ZMod (q ^ b)`. -/
theorem tauCoeff_mul_of_dvd {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    (r : ZMod (q ^ b)) {a : ZMod (q ^ b)} (ha : q ^ (b - 1) ∣ a.val) :
    (q ^ (b - 1) ∣ (r * a).val) ∧
      tauCoeff q b (r * a) = (ZMod.cast r : ZMod q) * tauCoeff q b a := by
  let c : ZMod (q ^ b) := ((a.val / q ^ (b - 1) : ℕ) : ZMod (q ^ b))
  have h₁ : a = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c := eq_pow_mul_div_of_dvd hq ha
  have hmul : r * a = ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * (r * c) := by
    rw [h₁]; ring
  refine ⟨hmul ▸ dvd_val_pow_mul hq hb (r * c), ?_⟩
  have hdvd : q ∣ q ^ b := dvd_pow_self q (by omega)
  rw [hmul, tauCoeff_mul_pow hq hb, ZMod.cast_mul hdvd r c]
  have ht : tauCoeff q b a = ZMod.cast c := by rw [h₁, tauCoeff_mul_pow hq hb]
  rw [ht]

/-- If `q ^ (b - 1) ∣ a.val` and `a ≠ 0` in `ZMod (q ^ b)`, then `tauCoeff q b a ≠ 0`. -/
theorem tauCoeff_ne_zero_of_dvd_of_ne_zero {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} (hdvd : q ^ (b - 1) ∣ a.val) (ha : a ≠ 0) :
    tauCoeff q b a ≠ 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne'⟩
  intro htau
  rw [tauCoeff_apply, CharP.cast_eq_zero_iff (ZMod q) q] at htau
  rcases htau with ⟨k, hk⟩
  have hval : a.val = q ^ b * k := by
    calc a.val = q ^ (b - 1) * (a.val / q ^ (b - 1)) := (Nat.mul_div_cancel' hdvd).symm
      _ = q ^ (b - 1) * (q * k) := by rw [hk]
      _ = (q ^ (b - 1) * q) * k := by ring
      _ = q ^ b * k := by rw [← pow_succ, Nat.sub_add_cancel hb]
  have ha_pos : 0 < a.val := Nat.pos_of_ne_zero fun h0 ↦ ha ((ZMod.val_eq_zero a).mp h0)
  have hqb_le : q ^ b ≤ a.val := Nat.le_of_dvd ha_pos ⟨k, hval⟩
  exact Nat.not_le_of_gt (ZMod.val_lt a) hqb_le

end ZMod

namespace Matrix

open scoped Matrix

universe u₁ u₂

/-! ### Part 2: Smith diagonal predicate and rectangular Smith normal form over `ZMod (q ^ b)` -/

/-- A rectangular matrix `D : Matrix M N R` is *Smith diagonal* if every row and every column
contains at most one nonzero entry. -/
def IsSmithDiagonal {M N R : Type*} [Zero R] (D : Matrix M N R) : Prop :=
  (∀ i j₁ j₂, D i j₁ ≠ 0 → D i j₂ ≠ 0 → j₁ = j₂) ∧
    (∀ i₁ i₂ j, D i₁ j ≠ 0 → D i₂ j ≠ 0 → i₁ = i₂)

/-- Definitional equation for `Matrix.IsSmithDiagonal`. -/
theorem isSmithDiagonal_def {M N R : Type*} [Zero R] (D : Matrix M N R) :
    IsSmithDiagonal D =
      ((∀ i j₁ j₂, D i j₁ ≠ 0 → D i j₂ ≠ 0 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, D i₁ j ≠ 0 → D i₂ j ≠ 0 → i₁ = i₂)) := by
  rfl

/-- Equational characterization of `Matrix.IsSmithDiagonal`. -/
@[grind =]
theorem isSmithDiagonal_iff {M N R : Type*} [Zero R] {D : Matrix M N R} :
    IsSmithDiagonal D ↔
      (∀ i j₁ j₂, D i j₁ ≠ 0 → D i j₂ ≠ 0 → j₁ = j₂) ∧
        (∀ i₁ i₂ j, D i₁ j ≠ 0 → D i₂ j ≠ 0 → i₁ = i₂) := by
  rfl

/-- The zero matrix is Smith diagonal. -/
@[simp]
theorem isSmithDiagonal_zero {M N R : Type*} [Zero R] :
    IsSmithDiagonal (0 : Matrix M N R) := by
  rw [isSmithDiagonal_iff]
  exact ⟨fun _ _ _ h₁ _ ↦ absurd rfl h₁, fun _ _ _ h₁ _ ↦ absurd rfl h₁⟩

/-- Any square diagonal matrix `Matrix.diagonal d` is Smith diagonal. -/
@[simp]
theorem isSmithDiagonal_diagonal {M R : Type*} [DecidableEq M] [Zero R] (d : M → R) :
    IsSmithDiagonal (Matrix.diagonal d) := by
  rw [isSmithDiagonal_iff]
  refine ⟨fun i j₁ j₂ h₁ h₂ ↦ ?_, fun i₁ i₂ j h₁ h₂ ↦ ?_⟩
  · by_cases hj₁ : i = j₁ <;> by_cases hj₂ : i = j₂
    · exact hj₁.symm.trans hj₂
    · simp [hj₂] at h₂
    · simp [hj₁] at h₁
    · simp [hj₁] at h₁
  · by_cases hi₁ : i₁ = j <;> by_cases hi₂ : i₂ = j
    · exact hi₁.trans hi₂.symm
    · simp [hi₂] at h₂
    · simp [hi₁] at h₁
    · simp [hi₁] at h₁

/-- The identity matrix is Smith diagonal. -/
@[simp]
theorem isSmithDiagonal_one {M R : Type*} [DecidableEq M] [Zero R] [One R] :
    IsSmithDiagonal (1 : Matrix M M R) := by
  rw [← Matrix.diagonal_one]
  exact isSmithDiagonal_diagonal (fun _ ↦ 1)

/-- Transposition preserves `Matrix.IsSmithDiagonal`. -/
@[simp]
theorem isSmithDiagonal_transpose {M N R : Type*} [Zero R] {D : Matrix M N R} :
    IsSmithDiagonal Dᵀ ↔ IsSmithDiagonal D := by
  rw [isSmithDiagonal_iff, isSmithDiagonal_iff]
  constructor
  · rintro ⟨hcol, hrow⟩
    exact ⟨fun i j₁ j₂ h₁ h₂ ↦ hrow j₁ j₂ i h₁ h₂,
      fun i₁ i₂ j h₁ h₂ ↦ hcol j i₁ i₂ h₁ h₂⟩
  · rintro ⟨hrow, hcol⟩
    exact ⟨fun i j₁ j₂ h₁ h₂ ↦ hcol j₁ j₂ i h₁ h₂,
      fun i₁ i₂ j h₁ h₂ ↦ hrow j i₁ i₂ h₁ h₂⟩

private def gcdPow (q b : ℕ) (x : ZMod (q ^ b)) : ℕ :=
  Nat.gcd x.val (q ^ b)

private theorem natCast_gcdPow_eq_mul_gcdA {q b : ℕ} [NeZero (q ^ b)] (x : ZMod (q ^ b)) :
    ((gcdPow q b x : ℕ) : ZMod (q ^ b)) =
      x * (Nat.gcdA x.val (q ^ b) : ZMod (q ^ b)) := by
  have hbez := Nat.gcd_eq_gcd_ab x.val (q ^ b)
  have hcast : (((gcdPow q b x : ℕ) : ℤ) : ZMod (q ^ b)) =
      (((x.val : ℤ) * Nat.gcdA x.val (q ^ b) +
        (q ^ b : ℕ) * Nat.gcdB x.val (q ^ b) : ℤ) : ZMod (q ^ b)) :=
    congrArg (Int.cast : ℤ → ZMod (q ^ b)) hbez
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact hcast

private theorem gcdPow_dvd_of_le {q b : ℕ} (hq : q.Prime)
    {x y : ZMod (q ^ b)} (hle : gcdPow q b x ≤ gcdPow q b y) :
    gcdPow q b x ∣ gcdPow q b y := by
  have hdx : gcdPow q b x ∣ q ^ b := Nat.gcd_dvd_right x.val (q ^ b)
  have hdy : gcdPow q b y ∣ q ^ b := Nat.gcd_dvd_right y.val (q ^ b)
  rw [Nat.dvd_prime_pow hq] at hdx hdy
  rcases hdx with ⟨i, _, hx⟩
  rcases hdy with ⟨j, _, hy⟩
  rw [hx, hy] at hle ⊢
  have hij : i ≤ j := (Nat.pow_le_pow_iff_right hq.one_lt).mp hle
  exact pow_dvd_pow q hij

private theorem dvd_of_gcdPow_le {q b : ℕ} (hq : q.Prime)
    {x y : ZMod (q ^ b)} (hle : gcdPow q b x ≤ gcdPow q b y) :
    x ∣ y := by
  have : NeZero (q ^ b) := ⟨pow_ne_zero b hq.ne_zero⟩
  have hdvd_gcd : gcdPow q b x ∣ gcdPow q b y := gcdPow_dvd_of_le hq hle
  have hdvd_y : gcdPow q b x ∣ y.val :=
    dvd_trans hdvd_gcd (Nat.gcd_dvd_left y.val (q ^ b))
  refine ⟨(Nat.gcdA x.val (q ^ b) : ZMod (q ^ b)) *
    ((y.val / gcdPow q b x : ℕ) : ZMod (q ^ b)), ?_⟩
  rw [← mul_assoc, ← natCast_gcdPow_eq_mul_gcdA]
  conv_lhs => rw [← ZMod.natCast_zmod_val y, ← Nat.mul_div_cancel' hdvd_y]
  push_cast
  rfl

private def rowElimMatrix {M R : Type*} [DecidableEq M] [Zero R] [One R] [Add R]
    (i₀ : M) (r : M → R) : Matrix M M R :=
  Matrix.of fun i k ↦ (if i = k then 1 else 0) + (if k = i₀ then r i else 0)

@[simp]
private theorem rowElimMatrix_apply {M R : Type*} [DecidableEq M] [Zero R] [One R] [Add R]
    (i₀ : M) (r : M → R) (i k : M) :
    rowElimMatrix i₀ r i k = (if i = k then 1 else 0) + (if k = i₀ then r i else 0) :=
  rfl

private theorem rowElimMatrix_zero {M R : Type*} [DecidableEq M] [AddMonoidWithOne R]
    (i₀ : M) :
    rowElimMatrix i₀ (0 : M → R) = 1 := by
  ext i k
  simp [Matrix.one_apply]

private theorem rowElimMatrix_mul {M R : Type*} [Fintype M] [DecidableEq M] [Semiring R]
    (i₀ : M) (r₁ r₂ : M → R) (h₂ : r₂ i₀ = 0) :
    rowElimMatrix i₀ r₁ * rowElimMatrix i₀ r₂ = rowElimMatrix i₀ (r₁ + r₂) := by
  ext i l
  rw [Matrix.mul_apply, rowElimMatrix_apply]
  simp only [rowElimMatrix_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  have h1 : (∑ k : M, (if i = k then (1 : R) else 0) * (if k = l then 1 else 0)) =
      if i = l then 1 else 0 := by
    simp
  have h2 : (∑ k : M, (if i = k then (1 : R) else 0) * (if l = i₀ then r₂ k else 0)) =
      if l = i₀ then r₂ i else 0 := by
    simp
  have h3 : (∑ k : M, (if k = i₀ then r₁ i else 0) * (if k = l then (1 : R) else 0)) =
      if l = i₀ then r₁ i else 0 := by
    by_cases hl : l = i₀
    · subst hl; simp
    · simp only [hl, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = i₀
      · subst hk; simp [Ne.symm hl]
      · simp [hk]
  have h4 :
      (∑ k : M, (if k = i₀ then r₁ i else (0 : R)) * (if l = i₀ then r₂ k else 0)) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k = i₀
    · subst hk; simp [h₂]
    · simp [hk]
  rw [h1, h2, h3, h4, add_zero]
  by_cases hl : l = i₀
  · subst hl; simp [add_assoc]
  · simp [hl]

private def rowElimUnit {M R : Type*} [Fintype M] [DecidableEq M] [Ring R]
    (i₀ : M) (r : M → R) (hr : r i₀ = 0) : (Matrix M M R)ˣ where
  val := rowElimMatrix i₀ r
  inv := rowElimMatrix i₀ (-r)
  val_inv := by
    rw [rowElimMatrix_mul i₀ r (-r) (by simp [hr]), add_neg_cancel, rowElimMatrix_zero]
  inv_val := by
    rw [rowElimMatrix_mul i₀ (-r) r hr, neg_add_cancel, rowElimMatrix_zero]

private theorem rowElimMatrix_mul_apply {M N R : Type*} [Fintype M] [DecidableEq M] [Semiring R]
    (i₀ : M) (r : M → R) (X : Matrix M N R) (i : M) (j : N) :
    (rowElimMatrix i₀ r * X) i j = X i j + r i * X i₀ j := by
  rw [Matrix.mul_apply]
  simp [rowElimMatrix_apply, add_mul, Finset.sum_add_distrib]

private def colElimMatrix {N R : Type*} [DecidableEq N] [Zero R] [One R] [Add R]
    (j₀ : N) (c : N → R) : Matrix N N R :=
  Matrix.of fun k j ↦ (if k = j then 1 else 0) + (if k = j₀ then c j else 0)

@[simp]
private theorem colElimMatrix_apply {N R : Type*} [DecidableEq N] [Zero R] [One R] [Add R]
    (j₀ : N) (c : N → R) (k j : N) :
    colElimMatrix j₀ c k j = (if k = j then 1 else 0) + (if k = j₀ then c j else 0) :=
  rfl

private theorem colElimMatrix_zero {N R : Type*} [DecidableEq N] [AddMonoidWithOne R]
    (j₀ : N) :
    colElimMatrix j₀ (0 : N → R) = 1 := by
  ext k j
  simp [Matrix.one_apply]

private theorem colElimMatrix_mul {N R : Type*} [Fintype N] [DecidableEq N] [Semiring R]
    (j₀ : N) (c₁ c₂ : N → R) (h₁ : c₁ j₀ = 0) :
    colElimMatrix j₀ c₁ * colElimMatrix j₀ c₂ = colElimMatrix j₀ (c₁ + c₂) := by
  ext k l
  rw [Matrix.mul_apply, colElimMatrix_apply]
  simp only [colElimMatrix_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.add_apply]
  have h1 : (∑ j : N, (if k = j then (1 : R) else 0) * (if j = l then 1 else 0)) =
      if k = l then 1 else 0 := by
    simp
  have h2 : (∑ j : N, (if k = j then (1 : R) else 0) * (if j = j₀ then c₂ l else 0)) =
      if k = j₀ then c₂ l else 0 := by
    simp
  have h3 : (∑ j : N, (if k = j₀ then c₁ j else 0) * (if j = l then (1 : R) else 0)) =
      if k = j₀ then c₁ l else 0 := by
    simp
  have h4 :
      (∑ j : N, (if k = j₀ then c₁ j else (0 : R)) * (if j = j₀ then c₂ l else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj; simp [h₁]
    · simp [hj]
  rw [h1, h2, h3, h4, add_zero]
  by_cases hk : k = j₀
  · subst hk; simp [add_assoc]
  · simp [hk]

private def colElimUnit {N R : Type*} [Fintype N] [DecidableEq N] [Ring R]
    (j₀ : N) (c : N → R) (hc : c j₀ = 0) : (Matrix N N R)ˣ where
  val := colElimMatrix j₀ c
  inv := colElimMatrix j₀ (-c)
  val_inv := by
    rw [colElimMatrix_mul j₀ c (-c) hc, add_neg_cancel, colElimMatrix_zero]
  inv_val := by
    rw [colElimMatrix_mul j₀ (-c) c (by simp [hc]), neg_add_cancel, colElimMatrix_zero]

private theorem mul_colElimMatrix_apply {M N R : Type*} [Fintype N] [DecidableEq N] [Semiring R]
    (X : Matrix M N R) (j₀ : N) (c : N → R) (i : M) (j : N) :
    (X * colElimMatrix j₀ c) i j = X i j + X i j₀ * c j := by
  rw [Matrix.mul_apply]
  simp [colElimMatrix_apply, mul_add, Finset.sum_add_distrib]

private def liftSubMatrix {M N R : Type*} [DecidableEq M] [DecidableEq N] [Zero R]
    (i₀ : M) (j₀ : N) (v : R)
    (D' : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R) : Matrix M N R :=
  Matrix.of fun i j ↦
    if hi : i = i₀ then
      if j = j₀ then v else 0
    else if hj : j = j₀ then
      0
    else
      D' ⟨i, hi⟩ ⟨j, hj⟩

@[simp]
private theorem liftSubMatrix_apply {M N R : Type*} [DecidableEq M] [DecidableEq N] [Zero R]
    (i₀ : M) (j₀ : N) (v : R)
    (D' : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R) (i : M) (j : N) :
    liftSubMatrix i₀ j₀ v D' i j =
      if hi : i = i₀ then
        if j = j₀ then v else 0
      else if hj : j = j₀ then
        0
      else
        D' ⟨i, hi⟩ ⟨j, hj⟩ :=
  rfl

private theorem liftSubMatrix_one {M R : Type*} [DecidableEq M] [Zero R] [One R] (i₀ : M) :
    liftSubMatrix i₀ i₀ (1 : R) (1 : Matrix {i : M // i ≠ i₀} {i : M // i ≠ i₀} R) = 1 := by
  ext i k
  rw [liftSubMatrix_apply, Matrix.one_apply]
  by_cases hi : i = i₀
  · subst hi
    by_cases hk : i = k <;> simp [hk, eq_comm]
  · by_cases hk : k = i₀
    · subst hk; simp [hi]
    · simp [hi, hk, Matrix.one_apply, Subtype.ext_iff]

private theorem liftSubMatrix_mul {M N P R : Type*}
    [DecidableEq M] [Fintype N] [DecidableEq N] [DecidableEq P] [Semiring R]
    (i₀ : M) (j₀ : N) (k₀ : P) (v w : R)
    (A : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R)
    (B : Matrix {j : N // j ≠ j₀} {k : P // k ≠ k₀} R) :
    liftSubMatrix i₀ j₀ v A * liftSubMatrix j₀ k₀ w B =
      liftSubMatrix i₀ k₀ (v * w) (A * B) := by
  ext i k
  rw [Matrix.mul_apply, liftSubMatrix_apply,
    ← Finset.insert_erase (Finset.mem_univ j₀),
    Finset.sum_insert (Finset.notMem_erase j₀ Finset.univ)]
  by_cases hi : i = i₀
  · subst hi
    simp only [liftSubMatrix_apply, ↓reduceDIte, ↓reduceIte]
    have hz : (∑ x ∈ Finset.univ.erase j₀,
        (if x = j₀ then v else 0) *
          if hx : x = j₀ then if k = k₀ then w else 0
          else if hk : k = k₀ then 0 else B ⟨x, hx⟩ ⟨k, hk⟩) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    rw [hz, add_zero]
    by_cases hk : k = k₀ <;> simp [hk]
  · simp only [liftSubMatrix_apply, hi, ↓reduceDIte, zero_mul, zero_add]
    by_cases hk : k = k₀
    · subst hk
      simp only [↓reduceDIte]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]
    · simp only [hk, ↓reduceDIte]
      rw [Matrix.mul_apply]
      refine Finset.sum_bij (fun x hx ↦ ⟨x, (Finset.mem_erase.mp hx).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x _ ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        fun x hx ↦ ?_
      simp [Finset.ne_of_mem_erase hx]

private def liftSubUnit {M R : Type*} [Fintype M] [DecidableEq M] [Semiring R]
    (i₀ : M) (A : (Matrix {i : M // i ≠ i₀} {i : M // i ≠ i₀} R)ˣ) : (Matrix M M R)ˣ where
  val := liftSubMatrix i₀ i₀ 1 A.val
  inv := liftSubMatrix i₀ i₀ 1 A.inv
  val_inv := by rw [liftSubMatrix_mul, A.val_inv, one_mul, liftSubMatrix_one]
  inv_val := by rw [liftSubMatrix_mul, A.inv_val, one_mul, liftSubMatrix_one]

private theorem isSmithDiagonal_liftSubMatrix {M N R : Type*}
    [DecidableEq M] [DecidableEq N] [Zero R] (i₀ : M) (j₀ : N) (v : R)
    {D' : Matrix {i : M // i ≠ i₀} {j : N // j ≠ j₀} R} (hD' : IsSmithDiagonal D') :
    IsSmithDiagonal (liftSubMatrix i₀ j₀ v D') := by
  rw [isSmithDiagonal_iff] at hD' ⊢
  constructor
  · intro i j₁ j₂ h₁ h₂
    simp only [liftSubMatrix_apply] at h₁ h₂
    by_cases hi : i = i₀
    · subst hi
      by_cases hj₁ : j₁ = j₀ <;> by_cases hj₂ : j₂ = j₀ <;> simp_all
    · by_cases hj₁ : j₁ = j₀ <;> by_cases hj₂ : j₂ = j₀
      · subst hj₁ hj₂; rfl
      · simp [hi, hj₁] at h₁
      · simp [hi, hj₂] at h₂
      · simp only [hi, hj₁, hj₂, ↓reduceDIte] at h₁ h₂
        exact congrArg Subtype.val (hD'.1 ⟨i, hi⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h₁ h₂)
  · intro i₁ i₂ j h₁ h₂
    simp only [liftSubMatrix_apply] at h₁ h₂
    by_cases hj : j = j₀
    · subst hj
      by_cases hi₁ : i₁ = i₀ <;> by_cases hi₂ : i₂ = i₀ <;> simp_all
    · by_cases hi₁ : i₁ = i₀ <;> by_cases hi₂ : i₂ = i₀
      · subst hi₁ hi₂; rfl
      · simp [hi₁, hj] at h₁
      · simp [hi₂, hj] at h₂
      · simp only [hi₁, hi₂, hj, ↓reduceDIte] at h₁ h₂
        exact congrArg Subtype.val (hD'.2 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ ⟨j, hj⟩ h₁ h₂)

private theorem exists_smith_normal_form_zmod_pow_aux {q b : ℕ} (hq : q.Prime) :
    ∀ (k : ℕ) {M : Type u₁} {N : Type u₂}
      [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N],
      Fintype.card N = k → ∀ (X : Matrix M N (ZMod (q ^ b))),
      ∃ (A : (Matrix M M (ZMod (q ^ b)))ˣ)
        (B : (Matrix N N (ZMod (q ^ b)))ˣ)
        (D : Matrix M N (ZMod (q ^ b)))
        (S : Finset M),
        S.card ≤ k ∧
        IsSmithDiagonal D ∧
        (∀ i ∉ S, ∀ j : N, D i j = 0) ∧
        X = A.val * D * B.val
  | 0, M, N, _, _, _, _, hk, X => by
    have : IsEmpty N := Fintype.card_eq_zero_iff.mp hk
    refine ⟨1, 1, 0, ∅, by simp, isSmithDiagonal_zero, ?_, ?_⟩
    · intro _ _ j; exact isEmptyElim j
    · ext i j; exact isEmptyElim j
  | k + 1, M, N, _, _, _, _, hk, X => by
    classical
    by_cases hM : Nonempty M
    · -- Step 1: Select a pivot `(i₀, j₀)` minimizing `gcdPow q b (X i j)` so `X i₀ j₀` divides
      -- every entry of `X`, and clear row `i₀` and column `j₀` via elementary elimination units.
      have : Nonempty N := Fintype.card_pos_iff.mp (by omega)
      have huniv : (Finset.univ : Finset (M × N)).Nonempty := Finset.univ_nonempty
      rcases Finset.exists_min_image Finset.univ
        (fun p : M × N ↦ gcdPow q b (X p.1 p.2)) huniv with ⟨⟨i₀, j₀⟩, _, hmin⟩
      have hdvd_all : ∀ (i : M) (j : N), X i₀ j₀ ∣ X i j := fun i j ↦
        dvd_of_gcdPow_le hq (hmin (i, j) (Finset.mem_univ _))
      have hr_ex : ∀ i : M, ∃ r : ZMod (q ^ b),
          (i = i₀ → r = 0) ∧ (i ≠ i₀ → X i j₀ = r * X i₀ j₀) := by
        intro i
        by_cases hi : i = i₀
        · exact ⟨0, fun _ ↦ rfl, fun hne ↦ False.elim (hne hi)⟩
        · rcases hdvd_all i j₀ with ⟨r, hr⟩
          exact ⟨r, fun heq ↦ False.elim (hi heq), fun _ ↦ by rw [hr, mul_comm]⟩
      choose r hr₀ hr_eq using hr_ex
      have hc_ex : ∀ j : N, ∃ c : ZMod (q ^ b),
          (j = j₀ → c = 0) ∧ (j ≠ j₀ → X i₀ j = X i₀ j₀ * c) := by
        intro j
        by_cases hj : j = j₀
        · exact ⟨0, fun _ ↦ rfl, fun hne ↦ False.elim (hne hj)⟩
        · rcases hdvd_all i₀ j with ⟨c, hc⟩
          exact ⟨c, fun heq ↦ False.elim (hj heq), fun _ ↦ hc⟩
      choose c hc₀ hc_eq using hc_ex
      let Ur := rowElimUnit i₀ r (hr₀ i₀ rfl)
      let Uc := colElimUnit j₀ c (hc₀ j₀ rfl)
      let X₁ : Matrix M N (ZMod (q ^ b)) := Ur.inv * X * Uc.inv
      have hX₁_i₀_j₀ : X₁ i₀ j₀ = X i₀ j₀ := by
        dsimp only [X₁, Ur, Uc, rowElimUnit, colElimUnit]
        rw [mul_colElimMatrix_apply, rowElimMatrix_mul_apply]
        simp [hr₀ i₀ rfl, hc₀ j₀ rfl]
      have hX₁_row : ∀ j ≠ j₀, X₁ i₀ j = 0 := by
        intro j hj
        dsimp only [X₁, Ur, Uc, rowElimUnit, colElimUnit]
        rw [mul_colElimMatrix_apply, rowElimMatrix_mul_apply, rowElimMatrix_mul_apply]
        simp [hr₀ i₀ rfl, hc_eq j hj]
      have hX₁_col : ∀ i ≠ i₀, X₁ i j₀ = 0 := by
        intro i hi
        dsimp only [X₁, Ur, Uc, rowElimUnit, colElimUnit]
        rw [mul_colElimMatrix_apply, rowElimMatrix_mul_apply]
        simp [hc₀ j₀ rfl, hr_eq i hi]
      -- Step 2: Apply the induction hypothesis to the complementary submatrix `X'` on `M' × N'`.
      let M' := {i : M // i ≠ i₀}
      let N' := {j : N // j ≠ j₀}
      have hcardN' : Fintype.card N' = k := by
        rw [Fintype.card_subtype_compl, hk, Fintype.card_unique, Nat.add_sub_cancel]
      let X' : Matrix M' N' (ZMod (q ^ b)) := Matrix.of fun i' j' ↦ X₁ i'.1 j'.1
      rcases exists_smith_normal_form_zmod_pow_aux hq k hcardN' X' with
        ⟨A', B', D', S', hS'_card, hD'_diag, hD'_supp, hX'_eq⟩
      -- Step 3: Lift `(A', B', D', S')` back to `M × N` and compose with `Ur` and `Uc`.
      let A_lift := liftSubUnit i₀ A'
      let B_lift := liftSubUnit j₀ B'
      let D : Matrix M N (ZMod (q ^ b)) := liftSubMatrix i₀ j₀ (X i₀ j₀) D'
      let S : Finset M := insert i₀ (S'.image Subtype.val)
      have hS_card : S.card ≤ k + 1 := by
        calc S.card ≤ (S'.image Subtype.val).card + 1 := Finset.card_insert_le _ _
          _ ≤ S'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ k + 1 := Nat.add_le_add_right hS'_card 1
      have hD_diag : IsSmithDiagonal D := isSmithDiagonal_liftSubMatrix i₀ j₀ (X i₀ j₀) hD'_diag
      have hD_supp : ∀ i ∉ S, ∀ j : N, D i j = 0 := by
        intro i hiS j
        have hi₀ : i ≠ i₀ := fun heq ↦ hiS (heq ▸ Finset.mem_insert_self i₀ _)
        have hiS' : (⟨i, hi₀⟩ : M') ∉ S' := fun hm ↦
          hiS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hm))
        simp only [D, liftSubMatrix_apply]
        by_cases hj : j = j₀
        · simp [hi₀, hj]
        · simp [hi₀, hj, hD'_supp ⟨i, hi₀⟩ hiS' ⟨j, hj⟩]
      have hX₁_eq : X₁ = A_lift.val * D * B_lift.val := by
        dsimp only [A_lift, B_lift, liftSubUnit, D]
        rw [liftSubMatrix_mul, liftSubMatrix_mul, one_mul, mul_one, ← hX'_eq]
        ext i j
        rw [liftSubMatrix_apply]
        by_cases hi : i = i₀
        · subst hi
          by_cases hj : j = j₀
          · subst hj; simp [hX₁_i₀_j₀]
          · simp [hj, hX₁_row j hj]
        · by_cases hj : j = j₀
          · subst hj; simp [hi, hX₁_col i hi]
          · simp [hi, hj, X']
      refine ⟨Ur * A_lift, B_lift * Uc, D, S, hS_card, hD_diag, hD_supp, ?_⟩
      calc X = Ur.val * (Ur.inv * X * Uc.inv) * Uc.val := by
            simp [Matrix.mul_assoc]
        _ = Ur.val * (A_lift.val * D * B_lift.val) * Uc.val := by rw [← hX₁_eq]
        _ = (Ur * A_lift).val * D * (B_lift * Uc).val := by
            simp [Matrix.mul_assoc]
    · have : IsEmpty M := not_nonempty_iff.mp hM
      refine ⟨1, 1, 0, ∅, by simp, isSmithDiagonal_zero, ?_, ?_⟩
      · intro i; exact isEmptyElim i
      · ext i; exact isEmptyElim i

/-- **Smith Normal Form over `ZMod (q ^ b)`**: for prime `q`, every finite matrix
`X : Matrix M N (ZMod (q ^ b))` factors as `X = A.val * D * B.val` with invertible `A, B` and a
Smith diagonal matrix `D` whose nonzero entries lie in a row subset `S` of cardinality at most
`Fintype.card N`. -/
theorem exists_smith_normal_form_zmod_pow {q b : ℕ} (hq : q.Prime)
    {M : Type u₁} {N : Type u₂} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (X : Matrix M N (ZMod (q ^ b))) :
    ∃ (A : (Matrix M M (ZMod (q ^ b)))ˣ)
      (B : (Matrix N N (ZMod (q ^ b)))ˣ)
      (D : Matrix M N (ZMod (q ^ b)))
      (S : Finset M),
      S.card ≤ Fintype.card N ∧
      IsSmithDiagonal D ∧
      (∀ i ∉ S, ∀ j : N, D i j = 0) ∧
      X = A.val * D * B.val :=
  exists_smith_normal_form_zmod_pow_aux hq (Fintype.card N) rfl X

/-- **Rank bound for `tauCoeff` of matrix products over `ZMod (q ^ b)`**: if `q` is prime,
`1 ≤ b`, and every entry `(X * Y) i j` lies in the ideal `((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * R`,
then the `ZMod q`-matrix `Matrix.of fun i j ↦ ZMod.tauCoeff q b ((X * Y) i j)` has rank at most
`n`. -/
theorem rank_tauCoeff_mul_le {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Fintype N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ (X * Y) i j) :
    (Matrix.of fun (i : M) (j : N) ↦ ZMod.tauCoeff q b ((X * Y) i j)).rank ≤ n := by
  classical
  -- Step 1: Factor `X = A * D * B` over `ZMod (q ^ b)` with `D` supported on `S` (`S.card ≤ n`),
  -- and set `Z = D * (B * Y) = A⁻¹ * (X * Y)`.
  cases nonempty_fintype M
  have : Fact q.Prime := ⟨hq⟩
  rcases exists_smith_normal_form_zmod_pow hq X with
    ⟨A, B, D, S, hS_card, _, hD_supp, hX_eq⟩
  rw [Fintype.card_fin] at hS_card
  let Z : Matrix M N (ZMod (q ^ b)) := D * (B.val * Y)
  have hXY_eq_AZ : X * Y = A.val * Z := by
    dsimp only [Z]
    rw [hX_eq]
    simp [Matrix.mul_assoc]
  have hZ_eq : Z = A.inv * (X * Y) := by
    rw [hXY_eq_AZ, ← Matrix.mul_assoc, A.inv_val, Matrix.one_mul]
  -- Step 2: Check `Z i j ∈ q ^ (b - 1) * ZMod (q ^ b)` and factor `L = A_bar * L'` over `ZMod q`.
  have hZ_dvd : ∀ (i : M) (j : N), q ^ (b - 1) ∣ (Z i j).val := by
    intro i j
    have hZ_ideal : ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ Z i j := by
      rw [hZ_eq, Matrix.mul_apply]
      exact Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_right (hXY k j) (A.inv i k)
    exact (ZMod.natCast_pow_sub_one_dvd_iff_dvd_val hq.pos hb).mp hZ_ideal
  let L' : Matrix M N (ZMod q) := Matrix.of fun i j ↦ ZMod.tauCoeff q b (Z i j)
  let A_bar : Matrix M M (ZMod q) := Matrix.of fun i k ↦ ZMod.cast (A.val i k)
  let L : Matrix M N (ZMod q) := Matrix.of fun i j ↦ ZMod.tauCoeff q b ((X * Y) i j)
  have hL_eq : L = A_bar * L' := by
    ext i j
    dsimp only [L, A_bar, L', Matrix.of_apply]
    rw [hXY_eq_AZ, Matrix.mul_apply, Matrix.mul_apply]
    have hsum := (ZMod.tauCoeff_sum_of_dvd hq.pos hb Finset.univ
      (fun k : M ↦ A.val i k * Z k j)
      (fun k _ ↦ (ZMod.tauCoeff_mul_of_dvd hq.pos hb (A.val i k) (hZ_dvd k j)).1)).2
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact (ZMod.tauCoeff_mul_of_dvd hq.pos hb (A.val i k) (hZ_dvd k j)).2
  -- Step 3: Bound `L.rank ≤ L'.rank ≤ S.card ≤ n` via row support of `L'` inside `S`.
  have hL'_supp : Function.support L'.row ⊆ (S : Set M) := by
    intro i hi
    rw [Function.mem_support] at hi
    by_contra hiS
    apply hi
    ext j
    have hZ0 : Z i j = 0 := by
      dsimp only [Z]
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hD_supp i hiS k, zero_mul]
    simp [L', Matrix.row_apply, hZ0]
  calc L.rank = (A_bar * L').rank := by rw [hL_eq]
    _ ≤ L'.rank := Matrix.rank_mul_le_right A_bar L'
    _ ≤ S.card := Matrix.rank_le_card_of_support_subset L' S hL'_supp
    _ ≤ n := hS_card

/-- Corollary of `Matrix.rank_tauCoeff_mul_le` phrased via natural-number `.val` divisibility
`q ^ (b - 1) ∣ ((X * Y) i j).val`. -/
theorem rank_tauCoeff_mul_le_of_dvd_val {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Fintype N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), q ^ (b - 1) ∣ ((X * Y) i j).val) :
    (Matrix.of fun (i : M) (j : N) ↦ ZMod.tauCoeff q b ((X * Y) i j)).rank ≤ n :=
  rank_tauCoeff_mul_le hq hb X Y fun i j ↦
    (ZMod.natCast_pow_sub_one_dvd_iff_dvd_val hq.pos hb).mpr (hXY i j)

/-! ### Part 3: Concrete witnesses and sharpness counterexamples -/

private theorem tauCoeff_2_2_one : ZMod.tauCoeff 2 2 1 = 0 := by
  rw [ZMod.tauCoeff_apply]
  decide

private theorem tauCoeff_2_2_two : ZMod.tauCoeff 2 2 2 = 1 := by
  rw [ZMod.tauCoeff_apply]
  decide

private theorem tauCoeff_2_2_three : ZMod.tauCoeff 2 2 3 = 1 := by
  rw [ZMod.tauCoeff_apply]
  decide

end Matrix

/- ===== inlined: Papers/arxiv_2608_27859/Defs.lean ===== -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2608_27859/README.md.
-/



/-!
# Definitions and Preliminaries for $3$-Restricted Matching Vector Families

This module formalizes Section 1 (Definitions 1 and 2) and Section 2.1–2.2 (Lemma 5, Definition 6,
Lemma 7, and Definition 8) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`), on top of canonical shared
carriers in `PaperLib`:

- **Definition 1 (`def:mvf`)**: $S$-matching vector families (`IsSMatchingVectorFamily`),
  unrestricted matching vector families (`IsMatchingVectorFamily`), $r$-restricted matching vector
  families (`IsRestrictedMVF`), and the extremal quantities $\mathrm{MV}(m, n)$ (`maxMVFSize`) and
  $\mathrm{MV}(m, n, r)$ (`maxRestrictedMVFSize`).
- **Definition 2 (`def:ldc`)**: Adaptive oracle algorithms (`OracleQueryAlg`) and
  $(r, \delta, \varepsilon)$-locally decodable codes (`LocallyDecodableDecoder`,
  `IsLocallyDecodableCode`).
- **Lemma 5 (`lem:residues_bdl`)**: A divisor-minimal $S$-matching vector family modulo $m$ has
  at most $|S|$ distinct prime factors (`primeFactors_card_le_of_minimal_sMVF`).
- **Definition 6 (`def:typical-mvf`)**: Typical $3$-restricted matching vector families modulo
  $m = p^a q^b$ (`IsTypicalThreeRestrictedMVF`), together with prime-power obstruction
  (`not_isTypicalThreeRestrictedMVF_of_isPrimePow`).
- **Lemma 7 (`lem:residues`)**: Every divisor-minimal $3$-restricted matching vector family modulo
  a non-prime-power modulus $m \ge 2$ is typical
  (`isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow`).
- **Definition 8 (`def:moonflower`)**: $L$-moonflowers (`IsUniqueElement`, `IsMoonflower`,
  `IsMoonflowerFamily`, `moonflowerNum`).
-/

namespace Papers.arxiv_2608_27859

open scoped BigOperators


/-! ## Section 1: Matching Vector Families (Definition 1) -/

/-- **Definition 1 (`def:mvf`)**: $S$-matching vector family in $\mathbb{Z}_m^n$. -/
abbrev IsSMatchingVectorFamily := @InformationTheory.IsSMatchingVectorFamily

/-- **Definition 1 (`def:mvf`)**: Unrestricted matching vector family in $\mathbb{Z}_m^n$. -/
abbrev IsMatchingVectorFamily := @InformationTheory.IsMatchingVectorFamily

/-- **Definition 1 (`def:mvf`)**: $r$-restricted matching vector family in $\mathbb{Z}_m^n$. -/
abbrev IsRestrictedMVF := @InformationTheory.IsRestrictedMVF

/-- $\mathrm{MV}(m, n)$ (`def:mvf`): maximum size of a matching vector family in
$\mathbb{Z}_m^n$. -/
noncomputable abbrev maxMVFSize := InformationTheory.maxMVFSize

/-- $\mathrm{MV}(m, n, r)$ (`def:mvf`): maximum size of an $r$-restricted matching vector family
in $\mathbb{Z}_m^n$. -/
noncomputable abbrev maxRestrictedMVFSize := InformationTheory.maxRestrictedMVFSize

/-! ## Section 2: Locally Decodable Codes (Definition 2) -/

/-- **Adaptive $r$-query oracle algorithm (`def:ldc`)**: decision tree making at most $r$ adaptive
coordinate queries to a received word $y : \mathrm{Fin}\ N \to A$. -/
abbrev OracleQueryAlg.{u} := @InformationTheory.OracleQueryAlg.{u}

/-- **Definition 2 (`def:ldc`)**: Randomized $(r, \delta, \varepsilon)$-local decoder for a code
$C : (\mathrm{Fin}\ K \to A) \to (\mathrm{Fin}\ N \to A)$. -/
abbrev LocallyDecodableDecoder.{v, u} := @InformationTheory.LocallyDecodableDecoder.{v, u}

/-- **Definition 2 (`def:ldc`)**: Predicate asserting that a code admits an
$(r, \delta, \varepsilon)$-local decoder. -/
abbrev IsLocallyDecodableCode.{v, u} := @InformationTheory.IsLocallyDecodableCode.{v, u}

/-! ## Section 3: Reduction Modulo Divisors and Typical $3$-Restricted MVFs -/

/-- Entrywise reduction of a vector family in $\mathbb{Z}_m^n$ modulo $m'$. -/
abbrev reduceFamilyMod := @InformationTheory.reduceFamilyMod

/-- **Lemma 5 (`lem:residues_bdl`, `prelims.tex` lines 23–25)**: A divisor-minimal $S$-matching
vector family modulo $m$ has at most $|S|$ distinct prime factors. -/
theorem primeFactors_card_le_of_minimal_sMVF {m n K : ℕ} {S : Finset (ZMod m)}
    {u v : Fin K → Fin n → ZMod m} (hMVF : IsSMatchingVectorFamily S u v)
    (hmin : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v)) :
    m.primeFactors.card ≤ S.card :=
  InformationTheory.primeFactors_card_le_of_minimal_sMVF hMVF hmin

/-- For $x \in \mathbb{Z}_m$ with $m \neq 0$, its reduction modulo $d$ is $0$ if and only if
$d \mid x.\mathrm{val}$. -/
private theorem zmod_cast_eq_zero_iff_dvd_val {m d : ℕ} [NeZero m] (x : ZMod m) :
    (ZMod.cast x : ZMod d) = 0 ↔ d ∣ x.val := by
  rw [ZMod.cast_eq_val, CharP.cast_eq_zero_iff (ZMod d) d x.val]

/-- **Definition 6 (`def:typical-mvf`, `prelims.tex` lines 29–43)**: A $3$-restricted matching
vector family $(\mathcal{U}, \mathcal{V})$ modulo $m$ is *typical* if $m = p^a q^b$ for distinct
primes $p \neq q$ and integers $a, b \ge 1$, and there exist $\alpha, \beta \in \mathbb{Z}_m$ such
that $(\mathcal{U}, \mathcal{V})$ is an $\{\alpha, \beta\}$-MVF satisfying
$\alpha \equiv 0 \pmod{p^a q^{b-1}}$, $\alpha \not\equiv 0 \pmod{q^b}$,
$\beta \equiv 0 \pmod{p^{a-1} q^b}$, and $\beta \not\equiv 0 \pmod{p^a}$. -/
def IsTypicalThreeRestrictedMVF {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) : Prop :=
  ∃ (p q a b : ℕ) (α β : ZMod m),
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
    m = p ^ a * q ^ b ∧
    IsSMatchingVectorFamily {α, β} u v ∧
    p ^ a * q ^ (b - 1) ∣ α.val ∧ ¬ (q ^ b ∣ α.val) ∧
    p ^ (a - 1) * q ^ b ∣ β.val ∧ ¬ (p ^ a ∣ β.val)

theorem isTypicalThreeRestrictedMVF_def {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsTypicalThreeRestrictedMVF u v =
      (∃ (p q a b : ℕ) (α β : ZMod m),
        p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
        m = p ^ a * q ^ b ∧
        IsSMatchingVectorFamily {α, β} u v ∧
        p ^ a * q ^ (b - 1) ∣ α.val ∧ ¬ (q ^ b ∣ α.val) ∧
        p ^ (a - 1) * q ^ b ∣ β.val ∧ ¬ (p ^ a ∣ β.val)) := by
  rfl

theorem isTypicalThreeRestrictedMVF_iff {m n K : ℕ} (u v : Fin K → Fin n → ZMod m) :
    IsTypicalThreeRestrictedMVF u v ↔
      ∃ (p q a b : ℕ) (α β : ZMod m),
        p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
        m = p ^ a * q ^ b ∧
        IsSMatchingVectorFamily {α, β} u v ∧
        p ^ a * q ^ (b - 1) ∣ α.val ∧ ¬ (q ^ b ∣ α.val) ∧
        p ^ (a - 1) * q ^ b ∣ β.val ∧ ¬ (p ^ a ∣ β.val) :=
  Iff.rfl

/-- Every typical $3$-restricted matching vector family has a nonzero modulus $m$. -/
theorem IsTypicalThreeRestrictedMVF.neZero_m {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : NeZero m := by
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨p, q, a, b, _, _, hp, hq, _, _, _, rfl, _⟩
  exact ⟨mul_ne_zero (pow_ne_zero a hp.ne_zero) (pow_ne_zero b hq.ne_zero)⟩

/-- Every typical $3$-restricted matching vector family has modulus $m \ge 6$ (hence $m \ge 2$). -/
theorem IsTypicalThreeRestrictedMVF.six_le_modulus {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : 6 ≤ m := by
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨p, q, a, b, _, _, hp, hq, hpq, ha, hb, rfl, _⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hq2 : 2 ≤ q := hq.two_le
  have hpa : p ≤ p ^ a := Nat.le_self_pow (by omega) p
  have hqb : q ≤ q ^ b := Nat.le_self_pow (by omega) q
  by_cases hp_eq : p = 2
  · have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    nlinarith
  · have hp3 : 3 ≤ p := by omega
    nlinarith

/-- Every typical $3$-restricted matching vector family is in particular $3$-restricted. -/
theorem IsTypicalThreeRestrictedMVF.isRestrictedMVF {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : IsRestrictedMVF 3 u v := by
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨_, _, _, _, α, β, _, _, _, _, _, _, hMVF, _⟩
  refine (InformationTheory.isRestrictedMVF_iff 3 u v).mpr ⟨{α, β}, ?_, hMVF⟩
  have hcard : ({α, β} : Finset (ZMod m)).card ≤ 2 := Finset.card_le_two
  omega

/-- Every typical $3$-restricted matching vector family is an unrestricted matching vector
family. -/
theorem IsTypicalThreeRestrictedMVF.isMatchingVectorFamily {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (h : IsTypicalThreeRestrictedMVF u v) :
    IsMatchingVectorFamily u v :=
  h.isRestrictedMVF.isMatchingVectorFamily

/-- The left vector list of any typical $3$-restricted matching vector family is injective. -/
theorem IsTypicalThreeRestrictedMVF.injective_left {m n K : ℕ} {u v : Fin K → Fin n → ZMod m}
    (h : IsTypicalThreeRestrictedMVF u v) : Function.Injective u :=
  h.isMatchingVectorFamily.injective_left

/-- No matching vector family modulo a prime power can be typical. -/
theorem not_isTypicalThreeRestrictedMVF_of_isPrimePow {m n K : ℕ}
    (u v : Fin K → Fin n → ZMod m) (hpp : IsPrimePow m) :
    ¬ IsTypicalThreeRestrictedMVF u v := by
  intro h
  rw [isTypicalThreeRestrictedMVF_iff] at h
  rcases h with ⟨p, q, a, b, _, _, hp, hq, hpq, ha, hb, hm, _⟩
  rw [hm] at hpp
  rcases hpp with ⟨r, k, hr, hk, hrk⟩
  have hrp : r.Prime := Nat.prime_iff.mpr hr
  have hp_dvd : p ∣ r ^ k := by
    rw [hrk]
    exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) (q ^ b)
  have hq_dvd : q ∣ r ^ k := by
    rw [hrk]
    exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) (p ^ a)
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp hrp).mp (hp.dvd_of_dvd_pow hp_dvd)
  have hqr : q = r := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hq_dvd)
  exact hpq (hpr.trans hqr.symm)

/-- **Lemma 7 (`lem:residues`, `prelims.tex` lines 47–49)**: Let $(\mathcal{U}, \mathcal{V})$ be a
$3$-restricted matching vector family modulo $m \ge 2$ such that for any proper divisor $m' \mid m$,
$(\mathcal{U}, \mathcal{V})$ is not a $3$-restricted matching vector family modulo $m'$, and $m$ is
not a prime power. Then $(\mathcal{U}, \mathcal{V})$ is a typical $3$-restricted matching vector
family. -/
theorem isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow {m n K : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hm2 : 2 ≤ m) (h3 : IsRestrictedMVF 3 u v)
    (hmin : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsRestrictedMVF 3 (reduceFamilyMod m' u) (reduceFamilyMod m' v))
    (hnotpp : ¬ IsPrimePow m) :
    IsTypicalThreeRestrictedMVF u v := by
  classical
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  rcases (InformationTheory.isRestrictedMVF_iff 3 u v).mp h3 with ⟨S, hScard, hSMVF⟩
  have hmin_mvf : ∀ m' : ℕ, m' ∣ m → m' < m →
      ¬ IsMatchingVectorFamily (reduceFamilyMod m' u) (reduceFamilyMod m' v) := by
    intro m' hdvd hlt hmvf
    exact hmin m' hdvd hlt
      ((hSMVF.isRestrictedMVF_reduceFamilyMod_of_isMatchingVectorFamily hdvd hmvf).mono hScard)
  have hpf_le : m.primeFactors.card ≤ S.card :=
    primeFactors_card_le_of_minimal_sMVF hSMVF hmin_mvf
  have hpf_ne_zero : m.primeFactors.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero, Nat.primeFactors_eq_empty] at h0
    omega
  have hpf_ne_one : m.primeFactors.card ≠ 1 := by
    intro h1
    rw [Finset.card_eq_one] at h1
    rcases h1 with ⟨p, hp_eq⟩
    have hp_mem : p ∈ m.primeFactors := by simp [hp_eq]
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have ha_pos : 0 < m.factorization p :=
      hp_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp_mem)
    have hm_pow : m = p ^ m.factorization p := by
      have hprod := Nat.prod_primeFactors_pow_factorization hm0
      simpa [hp_eq] using hprod
    exact hnotpp (hm_pow ▸ hp_prime.isPrimePow.pow ha_pos.ne')
  have hpf_eq_two : m.primeFactors.card = 2 := by omega
  have hS_eq_two : S.card = 2 := by omega
  rw [Finset.card_eq_two] at hpf_eq_two
  rcases hpf_eq_two with ⟨p, q, hpq, hpf_eq⟩
  have hp_mem : p ∈ m.primeFactors := by simp [hpf_eq]
  have hq_mem : q ∈ m.primeFactors := by simp [hpf_eq]
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  let a := m.factorization p
  let b := m.factorization q
  have ha : 1 ≤ a := hp_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hp_mem)
  have hb : 1 ≤ b := hq_prime.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq_mem)
  have hm_eq : m = p ^ a * q ^ b := by
    have hprod := Nat.prod_primeFactors_pow_factorization hm0
    rw [hpf_eq, Finset.prod_pair hpq] at hprod
    exact hprod
  have hcop_pq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
  have hcop_pow : Nat.Coprime (p ^ a) (q ^ b) := hcop_pq.pow a b
  -- First proper divisor: m₁ = p^a * q^(b-1)
  let m₁ := p ^ a * q ^ (b - 1)
  have hm₁_dvd : m₁ ∣ m := ⟨q, by
    dsimp [m₁]
    rw [hm_eq, mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]⟩
  have hm₁_lt : m₁ < m := by
    have hm_m₁ : m = m₁ * q := by
      dsimp [m₁]
      rw [hm_eq, mul_assoc, ← pow_succ, Nat.sub_add_cancel hb]
    have hm₁_pos : 0 < m₁ := mul_pos (pow_pos hp_prime.pos a) (pow_pos hq_prime.pos (b - 1))
    rw [hm_m₁]
    exact lt_mul_of_one_lt_right hm₁_pos hq_prime.one_lt
  have hnot₁ := hmin_mvf m₁ hm₁_dvd hm₁_lt
  dsimp only [IsMatchingVectorFamily] at hnot₁
  rw [InformationTheory.isMatchingVectorFamily_iff, not_and_or] at hnot₁
  have hdiag₁ : ∀ i : Fin K, reduceFamilyMod m₁ u i ⬝ᵥ reduceFamilyMod m₁ v i = 0 := by
    intro i
    rw [InformationTheory.reduceFamilyMod_dotProduct hm₁_dvd, hSMVF.dotProduct_self i,
      ZMod.cast_zero]
  have hex₁ : ∃ α ∈ S, m₁ ∣ α.val := by
    rcases hnot₁ with h1 | h2
    · exact False.elim (h1 hdiag₁)
    · push Not at h2
      rcases h2 with ⟨i, j, hij, hz⟩
      rw [InformationTheory.reduceFamilyMod_dotProduct hm₁_dvd,
        zmod_cast_eq_zero_iff_dvd_val] at hz
      exact ⟨u i ⬝ᵥ v j, hSMVF.dotProduct_mem_of_ne hij, hz⟩
  rcases hex₁ with ⟨α, hαS, hα_dvd⟩
  have hα_ndvd : ¬ (q ^ b ∣ α.val) := by
    intro hqb
    have hpa : p ^ a ∣ α.val := dvd_trans (dvd_mul_right (p ^ a) (q ^ (b - 1))) hα_dvd
    have hm_dvd : m ∣ α.val := by
      conv_lhs => rw [hm_eq]
      exact hcop_pow.mul_dvd_of_dvd_of_dvd hpa hqb
    have hα_pos : 0 < α.val := by
      by_contra h0
      have : α = 0 := (ZMod.val_eq_zero α).mp (Nat.le_zero.mp (not_lt.mp h0))
      exact hSMVF.zero_notMem (this ▸ hαS)
    exact Nat.not_le_of_gt (ZMod.val_lt α) (Nat.le_of_dvd hα_pos hm_dvd)
  -- Second proper divisor: m₂ = p^(a-1) * q^b
  let m₂ := p ^ (a - 1) * q ^ b
  have hm₂_dvd : m₂ ∣ m := ⟨p, by
    dsimp [m₂]
    rw [hm_eq]
    calc p ^ a * q ^ b = p ^ ((a - 1) + 1) * q ^ b := by rw [Nat.sub_add_cancel ha]
      _ = (p ^ (a - 1) * q ^ b) * p := by rw [pow_succ]; ring⟩
  have hm₂_lt : m₂ < m := by
    have hm_m₂ : m = m₂ * p := by
      dsimp [m₂]
      rw [hm_eq]
      calc p ^ a * q ^ b = p ^ ((a - 1) + 1) * q ^ b := by rw [Nat.sub_add_cancel ha]
        _ = (p ^ (a - 1) * q ^ b) * p := by rw [pow_succ]; ring
    have hm₂_pos : 0 < m₂ := mul_pos (pow_pos hp_prime.pos (a - 1)) (pow_pos hq_prime.pos b)
    rw [hm_m₂]
    exact lt_mul_of_one_lt_right hm₂_pos hp_prime.one_lt
  have hnot₂ := hmin_mvf m₂ hm₂_dvd hm₂_lt
  dsimp only [IsMatchingVectorFamily] at hnot₂
  rw [InformationTheory.isMatchingVectorFamily_iff, not_and_or] at hnot₂
  have hdiag₂ : ∀ i : Fin K, reduceFamilyMod m₂ u i ⬝ᵥ reduceFamilyMod m₂ v i = 0 := by
    intro i
    rw [InformationTheory.reduceFamilyMod_dotProduct hm₂_dvd, hSMVF.dotProduct_self i,
      ZMod.cast_zero]
  have hex₂ : ∃ β ∈ S, m₂ ∣ β.val := by
    rcases hnot₂ with h1 | h2
    · exact False.elim (h1 hdiag₂)
    · push Not at h2
      rcases h2 with ⟨i, j, hij, hz⟩
      rw [InformationTheory.reduceFamilyMod_dotProduct hm₂_dvd,
        zmod_cast_eq_zero_iff_dvd_val] at hz
      exact ⟨u i ⬝ᵥ v j, hSMVF.dotProduct_mem_of_ne hij, hz⟩
  rcases hex₂ with ⟨β, hβS, hβ_dvd⟩
  have hβ_ndvd : ¬ (p ^ a ∣ β.val) := by
    intro hpa
    have hqb : q ^ b ∣ β.val := dvd_trans (dvd_mul_left (q ^ b) (p ^ (a - 1))) hβ_dvd
    have hm_dvd : m ∣ β.val := by
      conv_lhs => rw [hm_eq]
      exact hcop_pow.mul_dvd_of_dvd_of_dvd hpa hqb
    have hβ_pos : 0 < β.val := by
      by_contra h0
      have : β = 0 := (ZMod.val_eq_zero β).mp (Nat.le_zero.mp (not_lt.mp h0))
      exact hSMVF.zero_notMem (this ▸ hβS)
    exact Nat.not_le_of_gt (ZMod.val_lt β) (Nat.le_of_dvd hβ_pos hm_dvd)
  have hαβ : α ≠ β := by
    intro heq
    apply hα_ndvd
    rw [heq]
    exact dvd_trans (dvd_mul_left (q ^ b) (p ^ (a - 1))) hβ_dvd
  have hS_pair : ({α, β} : Finset (ZMod m)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hS_eq_two, Finset.card_pair hαβ]
  have hMVF_pair : IsSMatchingVectorFamily {α, β} u v := by
    rwa [hS_pair]
  exact ⟨p, q, a, b, α, β, hp_prime, hq_prime, hpq, ha, hb, hm_eq, hMVF_pair,
    hα_dvd, hα_ndvd, hβ_dvd, hβ_ndvd⟩

/-! ## Section 4: Moonflowers (Definition 8) -/

/-- **Definition 8 (`def:moonflower`)**: Unique element $x \in A_h$ belonging to no other
$A_t$ ($t \neq h$). -/
abbrev IsUniqueElement := @Finset.IsUniqueElement

/-- **Definition 8 (`def:moonflower`)**: Indexed moonflower family. -/
abbrev IsMoonflower := @Finset.IsMoonflower

/-- Finite set-family formulation of a moonflower. -/
abbrev IsMoonflowerFamily := @Finset.IsMoonflowerFamily

/-- Maximum size of a moonflower subfamily inside a finite set family. -/
noncomputable abbrev moonflowerNum := @Finset.moonflowerNum

end Papers.arxiv_2608_27859

/- ===== inlined: Papers/arxiv_2608_27859/LinearAlgebra.lean ===== -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2608_27859/README.md.
-/


/-!
# Coefficient Extraction and Smith Normal Form Rank Bound (Lemma 9)

This module recalls Lemma 9 (`lem:coeff_rank`, Section 2.3 "Linear Algebra") of Sidhant Saraogi,
*"Improved Subexponential Upper Bounds for $3$-Restricted Matching Vector Families"*
(`arXiv:2608.27859v1`) from `PaperLib.LinearAlgebra.Matrix.ModularSmithForm`:

- **Coefficient extraction map $\tau_q$ (`prelims.tex` lines 84–88)**: `tauCoeff q b a` extracts the
  coefficient of $q^{b-1}$ modulo $q$ on $q^{b-1}\mathbb{Z}_{q^b}$, satisfying
  `natCast_pow_sub_one_dvd_iff_dvd_val`, `tauCoeff_mul_pow`, and
  `tauCoeff_ne_zero_of_dvd_of_ne_zero`.
- **Smith Normal Form over $\mathbb{Z}_{q^b}$ and Lemma 9 (`lem:coeff_rank`)**:
  `exists_smith_normal_form_zmod_pow`, `rank_tauCoeff_mul_le` (stated with the primary ideal
  membership condition `(q ^ (b - 1) : ZMod (q ^ b)) ∣ (X * Y) i j`), and
  `rank_tauCoeff_mul_le_of_dvd_val`.
-/

namespace Papers.arxiv_2608_27859

open scoped Matrix

universe u₁ u₂


/-- Coefficient extraction map $\tau_q : \mathbb{Z}_{q^b} \to \mathbb{Z}_q$ (`prelims.tex` lines
84–88). -/
abbrev tauCoeff := ZMod.tauCoeff

/-- Predicate asserting that each row and column of a matrix has at most one nonzero entry. -/
abbrev IsSmithDiagonal := @Matrix.IsSmithDiagonal

/-- Equivalence between ring divisibility by $(q^{b-1} : \mathbb{Z}_{q^b})$ and natural-number
divisibility $q^{b-1} \mid a.\mathrm{val}$ when $q > 0$ and $b \ge 1$. -/
theorem natCast_pow_sub_one_dvd_iff_dvd_val {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} :
    ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ a ↔ q ^ (b - 1) ∣ a.val :=
  ZMod.natCast_pow_sub_one_dvd_iff_dvd_val hq hb

/-- Formula $\tau_q(q^{b-1} c) = c \bmod q$ (`prelims.tex` line 86). -/
theorem tauCoeff_mul_pow {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b) (c : ZMod (q ^ b)) :
    tauCoeff q b (((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) * c) = ZMod.cast c :=
  ZMod.tauCoeff_mul_pow hq hb c

/-- If $a \in q^{b-1}\mathbb{Z}_{q^b}$ and $a \neq 0$ in $\mathbb{Z}_{q^b}$, then
$\tau_q(a) \neq 0$ in $\mathbb{F}_q$ (`main.tex` line 55). -/
theorem tauCoeff_ne_zero_of_dvd_of_ne_zero {q b : ℕ} (hq : 0 < q) (hb : 1 ≤ b)
    {a : ZMod (q ^ b)} (hdvd : q ^ (b - 1) ∣ a.val) (ha : a ≠ 0) :
    tauCoeff q b a ≠ 0 :=
  ZMod.tauCoeff_ne_zero_of_dvd_of_ne_zero hq hb hdvd ha

/-- **Smith Normal Form over $\mathbb{Z}_{q^b}$ (`prelims.tex` lines 107–110)**: Every matrix
$X \in \mathbb{Z}_{q^b}^{M \times N}$ admits a decomposition $X = A D B$ where $A, B$ are
invertible and $D$ is diagonal with at most $|N|$ nonzero rows. -/
theorem exists_smith_normal_form_zmod_pow {q b : ℕ} (hq : q.Prime)
    {M : Type u₁} {N : Type u₂} [Fintype M] [DecidableEq M] [Fintype N] [DecidableEq N]
    (X : Matrix M N (ZMod (q ^ b))) :
    ∃ (A : (Matrix M M (ZMod (q ^ b)))ˣ)
      (B : (Matrix N N (ZMod (q ^ b)))ˣ)
      (D : Matrix M N (ZMod (q ^ b)))
      (S : Finset M),
      S.card ≤ Fintype.card N ∧
      IsSmithDiagonal D ∧
      (∀ i ∉ S, ∀ j : N, D i j = 0) ∧
      X = A.val * D * B.val :=
  Matrix.exists_smith_normal_form_zmod_pow hq X

/-- **Lemma 9 (`lem:coeff_rank`, `prelims.tex` lines 89–131)**: Let $R = \mathbb{Z}_{q^b}$ where $q$
is a prime and $b \ge 1$. Let $X \in R^{M \times n}$ and $Y \in R^{n \times N}$. Suppose every
entry of $X Y$ lies in $q^{b-1} R$. Define $L \in \mathbb{F}_q^{M \times N}$ by
$L_{ij} = \tau_q((XY)_{ij})$. Then $\mathrm{rank}_{\mathbb{F}_q}(L) \le n$. -/
theorem rank_tauCoeff_mul_le {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Fintype N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), ((q ^ (b - 1) : ℕ) : ZMod (q ^ b)) ∣ (X * Y) i j) :
    (Matrix.of fun (i : M) (j : N) ↦ tauCoeff q b ((X * Y) i j)).rank ≤ n :=
  Matrix.rank_tauCoeff_mul_le hq hb X Y hXY

/-- Corollary of Lemma 9 (`lem:coeff_rank`) formulated in terms of natural-number divisibility
$q^{b-1} \mid ((XY)_{ij}).\mathrm{val}$. -/
theorem rank_tauCoeff_mul_le_of_dvd_val {q b n : ℕ} (hq : q.Prime) (hb : 1 ≤ b)
    {M N : Type*} [Finite M] [Fintype N]
    (X : Matrix M (Fin n) (ZMod (q ^ b)))
    (Y : Matrix (Fin n) N (ZMod (q ^ b)))
    (hXY : ∀ (i : M) (j : N), q ^ (b - 1) ∣ ((X * Y) i j).val) :
    (Matrix.of fun (i : M) (j : N) ↦ tauCoeff q b ((X * Y) i j)).rank ≤ n :=
  Matrix.rank_tauCoeff_mul_le_of_dvd_val hq hb X Y hXY

end Papers.arxiv_2608_27859

/- ===== inlined: Papers/arxiv_2608_27859/Multilinear.lean ===== -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2608_27859/README.md.
-/


/-!
# Multilinear Matrix Polynomials and Boolean Cube Interpolation

This module recalls Lemma 10 (`lem:polynomial_rank`) and multilinear interpolation on the Boolean
cube $\{0, 1\}^d$ (`main.tex` lines 114–120) from Sidhant Saraogi, *"Improved Subexponential Upper
Bounds for $3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`) via
`PaperLib.Algebra.MvPolynomial.BooleanInterpolation` and
`PaperLib.LinearAlgebra.Matrix.MultilinearRank`:

- **Lemma 10 (`lem:polynomial_rank`, `prelims.tex` lines 135–180)**:
  `rank_hadamardProd_le` and `rank_evalMatrix_multilinear_le`.
- **Rank lower bound for $J - I$ (`main.tex` line 128)**:
  `card_sub_one_le_rank_vecMulVec_sub_one`.
- **Multilinear interpolation on the Boolean cube (`main.tex` lines 114–120)**:
  `boolCubeVec`, `boolLagrangeBasis`, `multilinearInterpolant`, and
  `existsUnique_multilinear_on_boolCube`.
-/

namespace Papers.arxiv_2608_27859

open scoped Matrix


/-- A multivariate polynomial $f \in R[z_1, \dots, z_d]$ is *multilinear* (`prelims.tex` line 142)
if every variable has degree at most $1$ in every monomial of $f$. -/
abbrev IsMultilinear {d : ℕ} {R : Type*} [CommSemiring R] (f : MvPolynomial (Fin d) R) : Prop :=
  f ∈ MvPolynomial.restrictDegree (Fin d) R 1

/-- The $0$-$1$ exponent `Fin d →₀ ℕ` corresponding to a subset $T \subseteq [d]$. -/
noncomputable abbrev indicatorMonomial := @MvPolynomial.indicatorMonomial

/-- Entrywise evaluation matrix $P_{ij} = f((B_1)_{ij}, \dots, (B_d)_{ij})$. -/
noncomputable abbrev evalMatrix := @Matrix.evalMatrix

/-- Iterated Hadamard product $(B_T)_{ij} = \prod_{h \in T} (B_h)_{ij}$. -/
abbrev hadamardProd := @Matrix.hadamardProd

/-- Characteristic $0$-$1$ vector $\mathbf{1}_S \in R^d$ of a subset $S \subseteq [d]$. -/
abbrev boolCubeVec := @MvPolynomial.boolCubeVec

/-- Multilinear Lagrange basis polynomial on the Boolean cube $\{0, 1\}^d$. -/
noncomputable abbrev boolLagrangeBasis := @MvPolynomial.boolLagrangeBasis

/-- Canonical multilinear interpolant on the Boolean cube $\{0, 1\}^d$. -/
noncomputable abbrev multilinearInterpolant := @MvPolynomial.multilinearInterpolant

/-- **Hadamard-product rank inequality (`prelims.tex` lines 162–167)**: If
$\mathrm{rank}_{\mathbb{F}}(B_h) \le n$ for all $h \in T$, then
$\mathrm{rank}_{\mathbb{F}}(B_T) \le n^{|T|}$. -/
theorem rank_hadamardProd_le {M N F : Type*} [Field F] [Fintype N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (T : Finset (Fin d))
    (hB : ∀ h ∈ T, (B h).rank ≤ n) :
    (hadamardProd B T).rank ≤ n ^ T.card :=
  Matrix.rank_hadamardProd_le B T hB

/-- **Lemma 10 (`lem:polynomial_rank`, `prelims.tex` lines 135–180)**: Let $B_1, \dots, B_d$ be
$M \times N$ matrices over a field $\mathbb{F}$ such that $\mathrm{rank}_{\mathbb{F}}(B_h)
\le n$ for every $h \in [d]$. Let $f \in \mathbb{F}[z_1, \dots, z_d]$ be multilinear, and define
$P$ entrywise by $P_{ij} = f((B_1)_{ij}, \dots, (B_d)_{ij})$. Then
$\mathrm{rank}_{\mathbb{F}}(P) \le (n + 1)^d$. -/
theorem rank_evalMatrix_multilinear_le {M N F : Type*} [Field F] [Fintype N] {d n : ℕ}
    (B : Fin d → Matrix M N F) (hB : ∀ h : Fin d, (B h).rank ≤ n)
    {f : MvPolynomial (Fin d) F} (hf : IsMultilinear f) :
    (evalMatrix f B).rank ≤ (n + 1) ^ d :=
  Matrix.rank_evalMatrix_multilinear_le B hB hf

/-- **Rank lower bound for $J - I$ (`main.tex` line 128, `eqn:lower`)**: Over any field $F$, a
matrix $P = J - I \in F^{H \times H}$ with $0$ on the diagonal and $1$ off the diagonal satisfies
$|H| - 1 \le \mathrm{rank}_F(P)$. -/
theorem card_sub_one_le_rank_vecMulVec_sub_one {H F : Type*} [Field F] [Fintype H]
    [DecidableEq H] {P : Matrix H H F} (hP : ∀ h t : H, P h t = if h = t then 0 else 1) :
    Fintype.card H - 1 ≤ P.rank :=
  Matrix.card_sub_one_le_rank_vecMulVec_sub_one hP

/-- **Uniqueness and existence of multilinear interpolation on the Boolean cube
(`main.tex` lines 114–120)**: For every function $g : \{0, 1\}^d \to R$ (indexed by subsets
$S \subseteq [d]$), there exists a unique multilinear polynomial $f \in R[z_1, \dots, z_d]$
such that $f(\mathbf{1}_S) = g(S)$ for all $S \subseteq [d]$. -/
theorem existsUnique_multilinear_on_boolCube {d : ℕ} {R : Type*} [CommRing R]
    (g : Finset (Fin d) → R) :
    ∃! f : MvPolynomial (Fin d) R,
      IsMultilinear f ∧ ∀ S : Finset (Fin d), MvPolynomial.eval (boolCubeVec S) f = g S :=
  MvPolynomial.existsUnique_multilinear_on_boolCube g

end Papers.arxiv_2608_27859

/- ===== inlined: Papers/arxiv_2608_27859/Moonflower.lean ===== -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2608_27859/README.md.
-/



/-!
# Collision Classes and the Equal-Sum Moonflower Bound (Lemma 11)

This module formalizes Section 3 (collision classes $C_w^{(d)}$ and Lemma 11,
`lem:equal-sum-moonflower`) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`):

- **Subset sum $u_A$ and collision class $C_w^{(d)}$ (`main.tex` lines 3–12)**:
  `subsetSum u A = ∑ i ∈ A, u i` and
  `collisionClass u d w = {A ∈ ([K] choose d) : u_A = w}`.
- **Equal-sum moonflower bound (Lemma 11, `lem:equal-sum-moonflower`, `main.tex` lines 16–143)**:
  For any typical $3$-restricted MVF $(\mathcal{U}, \mathcal{V})$ modulo $m = p^a q^b$, every
  $w \in \mathbb{Z}_m^n$, and every $d \ge 1$, if $A_1, \dots, A_L \in C_w^{(d)}$ is a moonflower,
  then $L \le d((n + 1)^d + 1)$ (`equal_sum_moonflower_bound`).
- **Equal-level prime-power rank bound**: When a prime power $q^b \mid m$ ($b \ge 1$) satisfies
  $q^{b-1} \mid \alpha.\mathrm{val}$, $q^b \nmid \alpha.\mathrm{val}$,
  $q^{b-1} \mid \beta.\mathrm{val}$, and $q^b \nmid \beta.\mathrm{val}$, the Hadamard product of
  the shifted $\tau_q$-matrices yields the identity matrix $I_K$ over $\mathbb{F}_q$, giving
  $K \le (n + 1)^2$ (`card_le_add_one_sq_of_same_primePow_level`).
-/

namespace Papers.arxiv_2608_27859

open scoped Matrix


/-! ## Part 1: Subset Sums $u_A$ and Collision Classes $C_w^{(d)}$ (`main.tex` lines 3–12) -/

/-- For a vector family $u : \mathrm{Fin}\ K \to \mathrm{Fin}\ n \to \mathbb{Z}_m$ and a subset
$A \subseteq [K]$, $u_A := \sum_{i \in A} u_i \in \mathbb{Z}_m^n$ (`main.tex` lines 4–6). -/
def subsetSum {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (A : Finset (Fin K)) :
    Fin n → ZMod m :=
  ∑ i ∈ A, u i

theorem subsetSum_def {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (A : Finset (Fin K)) :
    subsetSum u A = ∑ i ∈ A, u i := by
  rfl

@[simp]
theorem subsetSum_empty {K n m : ℕ} (u : Fin K → Fin n → ZMod m) :
    subsetSum u ∅ = 0 :=
  Finset.sum_empty

theorem subsetSum_insert {K n m : ℕ} (u : Fin K → Fin n → ZMod m)
    {i : Fin K} {A : Finset (Fin K)} (hi : i ∉ A) :
    subsetSum u (insert i A) = u i + subsetSum u A :=
  Finset.sum_insert hi

theorem subsetSum_erase_add {K n m : ℕ} (u : Fin K → Fin n → ZMod m)
    {i : Fin K} {A : Finset (Fin K)} (hi : i ∈ A) :
    subsetSum u (A.erase i) + u i = subsetSum u A :=
  Finset.sum_erase_add _ _ hi

@[simp]
theorem subsetSum_singleton {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (i : Fin K) :
    subsetSum u {i} = u i :=
  Finset.sum_singleton _ _

theorem subsetSum_dotProduct {K n m : ℕ} (u : Fin K → Fin n → ZMod m)
    (A : Finset (Fin K)) (x : Fin n → ZMod m) :
    subsetSum u A ⬝ᵥ x = ∑ j ∈ A, (u j ⬝ᵥ x) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [subsetSum]
  | @insert j A hj ih =>
    rw [subsetSum_insert u hj, add_dotProduct, ih, Finset.sum_insert hj]

/-- The collision class $C_w^{(d)} := \{A \in \binom{[K]}{d} : u_A = w\}$ of $d$-subsets of $[K]$
whose vectors in $\mathcal{U}$ sum to $w \in \mathbb{Z}_m^n$ (`main.tex` lines 7–12). -/
def collisionClass {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (d : ℕ)
    (w : Fin n → ZMod m) : Finset (Finset (Fin K)) :=
  (Finset.powersetCard d Finset.univ).filter fun A ↦ subsetSum u A = w

theorem collisionClass_def {K n m : ℕ} (u : Fin K → Fin n → ZMod m) (d : ℕ)
    (w : Fin n → ZMod m) :
    collisionClass u d w =
      (Finset.powersetCard d Finset.univ).filter fun A ↦ subsetSum u A = w := by
  rfl

@[simp]
theorem mem_collisionClass_iff {K n m : ℕ} {u : Fin K → Fin n → ZMod m} {d : ℕ}
    {w : Fin n → ZMod m} {A : Finset (Fin K)} :
    A ∈ collisionClass u d w ↔ A.card = d ∧ subsetSum u A = w := by
  simp [collisionClass, Finset.mem_powersetCard]

/-- The collision classes $C_w^{(d)}$ partition $\binom{[K]}{d}$ as $w$ ranges over
$\mathbb{Z}_m^n$: $\sum_{w \in \mathbb{Z}_m^n} |C_w^{(d)}| = \binom{K}{d}$
(`main.tex` lines 187–191). -/
theorem sum_card_collisionClass_eq_choose {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) :
    (∑ w : Fin n → ZMod m, (collisionClass u d w).card) = K.choose d := by
  unfold collisionClass
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := Finset.powersetCard d (Finset.univ : Finset (Fin K)))
    (t := (Finset.univ : Finset (Fin n → ZMod m)))
    (f := subsetSum u)
    (fun A _ ↦ Finset.mem_univ _)
  rw [← hpart, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Part 2: $\tau_q$-Indicator Rank Bounds and the Equal-Level Prime-Power Case -/

/-- Reduction of the inner-product matrix $M_{ij} = \langle u_j, v_i \rangle \in \mathbb{Z}_m$
modulo a prime-power divisor $q^b \mid m$ equals $X Y$ where $X_{ik} = (v_i(k) : \mathbb{Z}_{q^b})$
and $Y_{kj} = (u_j(k) : \mathbb{Z}_{q^b})$. -/
private theorem cast_dotProduct_eq_mul_apply {K n m q b : ℕ} (hdvd : q ^ b ∣ m)
    (u v : Fin K → Fin n → ZMod m) (i j : Fin K) :
    (ZMod.castHom hdvd (ZMod (q ^ b))) (u j ⬝ᵥ v i) =
      (Matrix.of (fun i' (k : Fin n) ↦ (ZMod.castHom hdvd (ZMod (q ^ b))) (v i' k)) *
        Matrix.of (fun (k : Fin n) j' ↦ (ZMod.castHom hdvd (ZMod (q ^ b))) (u j' k))) i j := by
  rw [Matrix.mul_apply, dotProduct, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [map_mul, mul_comm]

private theorem dvd_val_castHom_of_dvd {m d : ℕ} [NeZero m] (hdvd : d ∣ m)
    (x : ZMod m) {k : ℕ} (hkd : k ∣ d) (hkx : k ∣ x.val) :
    k ∣ ((ZMod.castHom hdvd (ZMod d)) x).val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  exact Nat.dvd_mod_iff hkd |>.mpr hkx

private theorem not_dvd_val_castHom_of_not_dvd {m d : ℕ} [NeZero m] (hdvd : d ∣ m)
    (x : ZMod m) (hdx : ¬ d ∣ x.val) :
    ((ZMod.castHom hdvd (ZMod d)) x) ≠ 0 := by
  intro h0
  apply hdx
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h0
  exact h0

/-- **Equal-level prime-power rank bound**: If $(u, v)$ is an $\{\alpha, \beta\}$-MVF in
$\mathbb{Z}_m^n$ and a prime power $q^b \mid m$ ($q$ prime, $b \ge 1$) satisfies
$q^{b-1} \mid \alpha.\mathrm{val}$, $q^b \nmid \alpha.\mathrm{val}$,
$q^{b-1} \mid \beta.\mathrm{val}$, and $q^b \nmid \beta.\mathrm{val}$, then
$K \le (n + 1)^2$. -/
theorem card_le_add_one_sq_of_same_primePow_level {K n m q b : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} {α β : ZMod m}
    (hMVF : IsSMatchingVectorFamily ({α, β} : Finset (ZMod m)) u v)
    (hq : q.Prime) (hb : 1 ≤ b) (hdvd : q ^ b ∣ m)
    (hα_low : q ^ (b - 1) ∣ α.val) (hα_high : ¬ q ^ b ∣ α.val)
    (hβ_low : q ^ (b - 1) ∣ β.val) (hβ_high : ¬ q ^ b ∣ β.val) :
    K ≤ (n + 1) ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  have hqb_pos : 0 < q ^ b := Nat.pow_pos hq.pos
  have : NeZero (q ^ b) := ⟨ne_of_gt hqb_pos⟩
  have hpow_dvd : q ^ (b - 1) ∣ q ^ b := Nat.pow_dvd_pow q (by omega)
  let phCast := ZMod.castHom hdvd (ZMod (q ^ b))
  let X : Matrix (Fin K) (Fin n) (ZMod (q ^ b)) := Matrix.of fun i k ↦ phCast (v i k)
  let Y : Matrix (Fin n) (Fin K) (ZMod (q ^ b)) := Matrix.of fun k j ↦ phCast (u j k)
  have hXY_apply : ∀ i j : Fin K, (X * Y) i j = phCast (u j ⬝ᵥ v i) := fun i j ↦
    (cast_dotProduct_eq_mul_apply hdvd u v i j).symm
  have hXY_dvd : ∀ i j : Fin K, q ^ (b - 1) ∣ ((X * Y) i j).val := by
    intro i j
    rw [hXY_apply]
    by_cases hij : j = i
    · subst hij
      rw [hMVF.dotProduct_self, map_zero, ZMod.val_zero]
      exact dvd_zero _
    · have hmem := hMVF.dotProduct_mem_of_ne hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · rw [hα]; exact dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low
      · rw [hβ]; exact dvd_val_castHom_of_dvd hdvd β hpow_dvd hβ_low
  let Q : Matrix (Fin K) (Fin K) (ZMod q) := Matrix.of fun i j ↦ tauCoeff q b ((X * Y) i j)
  have hQ_rank : Q.rank ≤ n := rank_tauCoeff_mul_le_of_dvd_val hq hb X Y hXY_dvd
  let γ₁ : ZMod q := tauCoeff q b (phCast α)
  let γ₂ : ZMod q := tauCoeff q b (phCast β)
  have hγ₁_ne : γ₁ ≠ 0 := tauCoeff_ne_zero_of_dvd_of_ne_zero hq.pos hb
    (dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low)
    (not_dvd_val_castHom_of_not_dvd hdvd α hα_high)
  have hγ₂_ne : γ₂ ≠ 0 := tauCoeff_ne_zero_of_dvd_of_ne_zero hq.pos hb
    (dvd_val_castHom_of_dvd hdvd β hpow_dvd hβ_low)
    (not_dvd_val_castHom_of_not_dvd hdvd β hβ_high)
  let J : Matrix (Fin K) (Fin K) (ZMod q) :=
    Matrix.vecMulVec (fun _ : Fin K ↦ (1 : ZMod q)) (fun _ : Fin K ↦ (1 : ZMod q))
  have hJ : J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
  let A₁ : Matrix (Fin K) (Fin K) (ZMod q) := J + (-γ₁⁻¹) • Q
  let A₂ : Matrix (Fin K) (Fin K) (ZMod q) := J + (-γ₂⁻¹) • Q
  have hA₁_rank : A₁.rank ≤ n + 1 := by
    have hsmul : ((-γ₁⁻¹) • Q).rank ≤ Q.rank := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q
        (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hγ₁_ne)))]
    calc A₁.rank ≤ J.rank + ((-γ₁⁻¹) • Q).rank := Matrix.rank_add_le_aux _ _
      _ ≤ 1 + n := Nat.add_le_add hJ (hsmul.trans hQ_rank)
      _ = n + 1 := Nat.add_comm 1 n
  have hA₂_rank : A₂.rank ≤ n + 1 := by
    have hsmul : ((-γ₂⁻¹) • Q).rank ≤ Q.rank := by
      rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q
        (mem_nonZeroDivisors_of_ne_zero (neg_ne_zero.mpr (inv_ne_zero hγ₂_ne)))]
    calc A₂.rank ≤ J.rank + ((-γ₂⁻¹) • Q).rank := Matrix.rank_add_le_aux _ _
      _ ≤ 1 + n := Nat.add_le_add hJ (hsmul.trans hQ_rank)
      _ = n + 1 := Nat.add_comm 1 n
  have hHad : A₁ ⊙ A₂ = (1 : Matrix (Fin K) (Fin K) (ZMod q)) := by
    ext i j
    simp only [Matrix.hadamard_apply, A₁, A₂, J, Q, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, mul_one, Matrix.of_apply, smul_eq_mul, neg_mul, hXY_apply,
      Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [hMVF.dotProduct_self, ZMod.tauCoeff_zero]
    · simp only [hij, ↓reduceIte]
      have hji : j ≠ i := Ne.symm hij
      have hmem := hMVF.dotProduct_mem_of_ne hji
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · rw [hα]
        have h1 : (1 : ZMod q) + -(γ₁⁻¹ * γ₁) = 0 := by
          rw [inv_mul_cancel₀ hγ₁_ne, add_neg_cancel]
        change (1 + -(γ₁⁻¹ * γ₁)) * (1 + -(γ₂⁻¹ * γ₁)) = 0
        rw [h1, zero_mul]
      · rw [hβ]
        have h2 : (1 : ZMod q) + -(γ₂⁻¹ * γ₂) = 0 := by
          rw [inv_mul_cancel₀ hγ₂_ne, add_neg_cancel]
        change (1 + -(γ₁⁻¹ * γ₂)) * (1 + -(γ₂⁻¹ * γ₂)) = 0
        rw [h2, mul_zero]
  calc K = Fintype.card (Fin K) := (Fintype.card_fin K).symm
    _ = (1 : Matrix (Fin K) (Fin K) (ZMod q)).rank := Matrix.rank_one.symm
    _ = (A₁ ⊙ A₂).rank := by rw [hHad]
    _ ≤ A₁.rank * A₂.rank := Matrix.rank_hadamard_le_aux A₁ A₂
    _ ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hA₁_rank hA₂_rank
    _ = (n + 1) ^ 2 := (sq (n + 1)).symm

/-! ## Part 3: Proof of Lemma 11 (`lem:equal-sum-moonflower`, `main.tex` lines 16–143) -/

/-- Decomposition of a sum $\sum_{j \in S} f(j)$ where $f(j) \in \{\alpha, \beta\}$ for all
$j \in S$: if $r = |\{j \in S : f(j) = \alpha\}|$, then
$\sum_{j \in S} f(j) = r \cdot \alpha + (|S| - r) \cdot \beta$. -/
private theorem sum_eq_count_alpha_add_sub_beta {ι R : Type*} [AddCommMonoid R]
    (S : Finset ι) (f : ι → R) (α β : R) [DecidablePred fun j ↦ f j = α]
    (hmem : ∀ j ∈ S, f j = α ∨ f j = β) :
    (∑ j ∈ S, f j) =
      (S.filter fun j ↦ f j = α).card • α +
        (S.card - (S.filter fun j ↦ f j = α).card) • β := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun j ↦ f j = α)]
  congr 1
  · trans (∑ _j ∈ S.filter (fun j ↦ f j = α), α)
    · refine Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
    · rw [Finset.sum_const]
  · trans (∑ _j ∈ S.filter (fun j ↦ ¬ f j = α), β)
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases Finset.mem_filter.mp hj with ⟨hjS, hjnot⟩
      rcases hmem j hjS with hα | hβ
      · exact False.elim (hjnot hα)
      · exact hβ
    · rw [Finset.sum_const]
      congr 1
      have hcard := Finset.card_filter_add_card_filter_not (fun j ↦ f j = α) (s := S)
      omega

/-- Pigeonhole principle on `Fin L → Fin d` for $d \ge 1$: there exists $\ell : \mathrm{Fin}\ d$
whose fiber $H = \{h : \mathrm{Fin}\ L \mid \mathrm{ idx}(h) = \ell\}$ satisfies
$L \le d \cdot |H|$. -/
private theorem exists_fiber_card_mul_ge {L d : ℕ} (hd : 1 ≤ d) (idx : Fin L → Fin d) :
    ∃ ℓ : Fin d, L ≤ d * (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hd)
  rcases Finset.exists_max_image Finset.univ
    (fun ℓ : Fin d ↦ (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card) hne with
    ⟨ℓ₀, _, hmax⟩
  refine ⟨ℓ₀, ?_⟩
  have hsum : L = ∑ ℓ : Fin d, (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card := by
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin L)))
      (t := (Finset.univ : Finset (Fin d)))
      (f := idx)
      (fun h _ ↦ Finset.mem_univ _)
    simpa using h1
  calc L = ∑ ℓ : Fin d, (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ).card := hsum
    _ ≤ ∑ _ℓ : Fin d, (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ₀).card :=
      Finset.sum_le_sum fun ℓ hℓ ↦ hmax ℓ hℓ
    _ = d * (Finset.univ.filter fun h : Fin L ↦ idx h = ℓ₀).card := by
      simp [Finset.sum_const]

/-- **Equal-sum moonflower bound from a prime-power separator (`main.tex` lines 16–143)**:
Suppose $(u, v)$ is an $\{\alpha, \beta\}$-matching vector family in $\mathbb{Z}_m^n$ with
$\beta \ne 0$, and $q^b \mid m$ ($q$ prime, $b \ge 1$) satisfies
$q^{b-1} \mid \alpha.\mathrm{val}$, $q^b \nmid \alpha.\mathrm{val}$, and
$q^b \mid \beta.\mathrm{val}$. Then for every $w \in \mathbb{Z}_m^n$, every $d \ge 1$, and every
moonflower $A_1, \dots, A_L \in C_w^{(d)}$, we have
$$L \le d \left((n + 1)^d + 1\right).$$ -/
theorem equal_sum_moonflower_bound_of_primePow_dvd {K n m q b : ℕ} [NeZero m]
    {u v : Fin K → Fin n → ZMod m} {α β : ZMod m}
    (hMVF : IsSMatchingVectorFamily ({α, β} : Finset (ZMod m)) u v)
    (hβ_ne : β ≠ 0) (hq : q.Prime) (hb : 1 ≤ b) (hdvd : q ^ b ∣ m)
    (hα_low : q ^ (b - 1) ∣ α.val) (hα_high : ¬ q ^ b ∣ α.val)
    (hβ_div : q ^ b ∣ β.val)
    (w : Fin n → ZMod m) {d L : ℕ} (hd : 1 ≤ d)
    (A : Fin L → Finset (Fin K))
    (hA_mem : ∀ h : Fin L, A h ∈ collisionClass u d w)
    (hA_mf : IsMoonflower A) :
    L ≤ d * ((n + 1) ^ d + 1) := by
  classical
  have : Fact q.Prime := ⟨hq⟩
  have hqb_pos : 0 < q ^ b := Nat.pow_pos hq.pos
  have : NeZero (q ^ b) := ⟨ne_of_gt hqb_pos⟩
  have hpow_dvd : q ^ (b - 1) ∣ q ^ b := Nat.pow_dvd_pow q (by omega)
  have hα_ne_zero : α ≠ 0 := by
    intro h0
    apply hα_high
    rw [h0, ZMod.val_zero]
    exact dvd_zero _
  have hα_ne_β : α ≠ β := by
    intro heq
    apply hα_high
    rw [heq]
    exact hβ_div
  -- Step 1: Moving from ℤ_m to 𝔽_q (`main.tex` lines 39–62).
  let phCast := ZMod.castHom hdvd (ZMod (q ^ b))
  let X : Matrix (Fin K) (Fin n) (ZMod (q ^ b)) := Matrix.of fun i k ↦ phCast (v i k)
  let Y : Matrix (Fin n) (Fin K) (ZMod (q ^ b)) := Matrix.of fun k j ↦ phCast (u j k)
  have hXY_apply : ∀ i j : Fin K, (X * Y) i j = phCast (u j ⬝ᵥ v i) := fun i j ↦
    (cast_dotProduct_eq_mul_apply hdvd u v i j).symm
  have hφβ : phCast β = 0 := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact hβ_div
  have hXY_dvd : ∀ i j : Fin K, q ^ (b - 1) ∣ ((X * Y) i j).val := by
    intro i j
    rw [hXY_apply]
    by_cases hij : j = i
    · subst hij
      rw [hMVF.dotProduct_self, map_zero, ZMod.val_zero]
      exact dvd_zero _
    · have hmem := hMVF.dotProduct_mem_of_ne hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · rw [hα]; exact dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low
      · rw [hβ, hφβ, ZMod.val_zero]; exact dvd_zero _
  let Q : Matrix (Fin K) (Fin K) (ZMod q) := Matrix.of fun i j ↦ tauCoeff q b ((X * Y) i j)
  have hQ_rank : Q.rank ≤ n := rank_tauCoeff_mul_le_of_dvd_val hq hb X Y hXY_dvd
  let γ : ZMod q := tauCoeff q b (phCast α)
  have hγ_ne : γ ≠ 0 := tauCoeff_ne_zero_of_dvd_of_ne_zero hq.pos hb
    (dvd_val_castHom_of_dvd hdvd α hpow_dvd hα_low)
    (not_dvd_val_castHom_of_not_dvd hdvd α hα_high)
  let PiMat : Matrix (Fin K) (Fin K) (ZMod q) := γ⁻¹ • Q
  have hPi_rank : PiMat.rank ≤ n := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors Q
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hγ_ne))]
    exact hQ_rank
  have hPi_apply : ∀ i j : Fin K,
      PiMat i j = if u j ⬝ᵥ v i = α then (1 : ZMod q) else 0 := by
    intro i j
    dsimp [PiMat, Q]
    rw [hXY_apply]
    by_cases hij : j = i
    · subst hij
      rw [hMVF.dotProduct_self]
      simp [Ne.symm hα_ne_zero, ZMod.tauCoeff_zero]
    · have hmem := hMVF.dotProduct_mem_of_ne hij
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hα | hβ
      · simp [hα, γ, inv_mul_cancel₀ hγ_ne]
      · simp [hβ, Ne.symm hα_ne_β, hφβ, ZMod.tauCoeff_zero]
  -- Step 2: From elements to sums (`main.tex` lines 63–112).
  choose i_u hi_mem hi_notMem using fun h : Fin L ↦ (Finset.isMoonflower_iff A).mp hA_mf h
  have hA_card : ∀ t : Fin L, (A t).card = d :=
    fun t ↦ (mem_collisionClass_iff.mp (hA_mem t)).1
  have hA_sum : ∀ t : Fin L, subsetSum u (A t) = w :=
    fun t ↦ (mem_collisionClass_iff.mp (hA_mem t)).2
  let alphaCount (h t : Fin L) : ℕ :=
    ((A t).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α).card
  have hℓ_lt : ∀ h : Fin L, alphaCount h h < d := by
    intro h
    have hsub : ((A h).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α) ⊆ (A h).erase (i_u h) := by
      intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hjA, hjα⟩
      refine Finset.mem_erase.mpr ⟨?_, hjA⟩
      intro hjeq
      subst hjeq
      rw [hMVF.dotProduct_self] at hjα
      exact hα_ne_zero hjα.symm
    have hle : alphaCount h h ≤ (A h).card - 1 := by
      simpa [alphaCount, Finset.card_erase_of_mem (hi_mem h)] using Finset.card_le_card hsub
    rw [hA_card h] at hle
    omega
  rcases exists_fiber_card_mul_ge hd (fun h : Fin L ↦ (⟨alphaCount h h, hℓ_lt h⟩ : Fin d)) with
    ⟨⟨ℓ, hℓ_d⟩, hL_le⟩
  let H_finset : Finset (Fin L) :=
    Finset.univ.filter fun h : Fin L ↦ (⟨alphaCount h h, hℓ_lt h⟩ : Fin d) = ⟨ℓ, hℓ_d⟩
  have hH_ell : ∀ h ∈ H_finset, alphaCount h h = ℓ := by
    intro h hh
    have h1 := (Finset.mem_filter.mp hh).2
    exact congrArg Fin.val h1
  -- Inner-product identity along the diagonal block (h, h) and off-diagonal block (h, t).
  have hdiag_sum : ∀ h : Fin L,
      w ⬝ᵥ v (i_u h) = (alphaCount h h) • α + (d - 1 - alphaCount h h) • β := by
    intro h
    rw [← hA_sum h, subsetSum_dotProduct,
      ← Finset.sum_erase_add _ _ (hi_mem h), hMVF.dotProduct_self, add_zero]
    have hmem_erase : ∀ j ∈ (A h).erase (i_u h),
        u j ⬝ᵥ v (i_u h) = α ∨ u j ⬝ᵥ v (i_u h) = β := by
      intro j hj
      have hj_ne : j ≠ i_u h := Finset.ne_of_mem_erase hj
      have hm := hMVF.dotProduct_mem_of_ne hj_ne
      simpa using hm
    have hfilter_eq : (((A h).erase (i_u h)).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α) =
        ((A h).filter fun j ↦ u j ⬝ᵥ v (i_u h) = α) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨_, hjA⟩, hjα⟩ ↦ ⟨hjA, hjα⟩, fun ⟨hjA, hjα⟩ ↦ ⟨⟨?_, hjA⟩, hjα⟩⟩
      intro hjeq
      subst hjeq
      rw [hMVF.dotProduct_self] at hjα
      exact hα_ne_zero hjα.symm
    rw [sum_eq_count_alpha_add_sub_beta ((A h).erase (i_u h))
      (fun j ↦ u j ⬝ᵥ v (i_u h)) α β hmem_erase,
      hfilter_eq, Finset.card_erase_of_mem (hi_mem h), hA_card h]
  have hoff_sum : ∀ {h t : Fin L}, t ≠ h →
      w ⬝ᵥ v (i_u h) = (alphaCount h t) • α + (d - alphaCount h t) • β := by
    intro h t hth
    rw [← hA_sum t, subsetSum_dotProduct]
    have hmem_At : ∀ j ∈ A t, u j ⬝ᵥ v (i_u h) = α ∨ u j ⬝ᵥ v (i_u h) = β := by
      intro j hj
      have hj_ne : j ≠ i_u h := fun hjeq ↦ hi_notMem h t hth (hjeq ▸ hj)
      have hm := hMVF.dotProduct_mem_of_ne hj_ne
      simpa using hm
    rw [sum_eq_count_alpha_add_sub_beta (A t) (fun j ↦ u j ⬝ᵥ v (i_u h)) α β hmem_At,
      hA_card t]
  -- Crucially, for h, t ∈ H_finset with h ≠ t, alphaCount h t ≠ ℓ (`main.tex` lines 108–109).
  have hcount_ne_ell : ∀ {h t : Fin L}, h ∈ H_finset → t ≠ h → alphaCount h t ≠ ℓ := by
    intro h t hh hth heq
    have h1 := hdiag_sum h
    have h2 := hoff_sum hth
    rw [hH_ell h hh] at h1
    rw [heq] at h2
    have h3 : ℓ • α + (d - ℓ) • β = ℓ • α + (d - 1 - ℓ) • β := h2.symm.trans h1
    have h4 : (d - ℓ) • β = (d - 1 - ℓ) • β := add_left_cancel h3
    have hsub_eq : d - ℓ = (d - 1 - ℓ) + 1 := by omega
    rw [hsub_eq, add_nsmul, one_nsmul] at h4
    have hβ0 : β = 0 := add_left_cancel (h4.trans (add_zero ((d - 1 - ℓ) • β)).symm)
    exact hβ_ne hβ0
  -- Step 3: Designing the polynomial method matrix (`main.tex` lines 114–142).
  let H := {h : Fin L // h ∈ H_finset}
  let g : Finset (Fin d) → ZMod q := fun S ↦ if S.card = ℓ then 0 else 1
  let f : MvPolynomial (Fin d) (ZMod q) := MvPolynomial.multilinearInterpolant g
  have hf_multi : IsMultilinear f := MvPolynomial.mem_restrictDegree_one_multilinearInterpolant g
  -- Orderings A_t = {j_{t, 1}, ..., j_{t, d}} via `(A t).equivFin.symm : Fin d ≃ A t`.
  let enumAt (t : Fin L) : Fin d ≃ {j : Fin K // j ∈ A t} :=
    ((A t).equivFin.trans (Equiv.cast (congrArg Fin (hA_card t)))).symm
  let j_idx (t : H) (r : Fin d) : Fin K := (enumAt t.1 r).1
  let B : Fin d → Matrix H H (ZMod q) := fun r ↦
    PiMat.submatrix (fun h : H ↦ i_u h.1) (fun t : H ↦ j_idx t r)
  have hB_rank : ∀ r : Fin d, (B r).rank ≤ n := fun r ↦
    (PiMat.rank_submatrix_le _ _).trans hPi_rank
  let P : Matrix H H (ZMod q) := Matrix.evalMatrix f B
  have hP_upper : P.rank ≤ (n + 1) ^ d :=
    rank_evalMatrix_multilinear_le B hB_rank hf_multi
  -- Verify P_{h, t} = if h = t then 0 else 1 (`P = J - I`).
  have hP_entries : ∀ h t : H, P h t = if h = t then 0 else 1 := by
    intro h t
    dsimp only [P]
    rw [Matrix.evalMatrix_apply]
    let S_ht : Finset (Fin d) :=
      Finset.univ.filter fun r : Fin d ↦ u (j_idx t r) ⬝ᵥ v (i_u h.1) = α
    have hvec_eq : (fun r : Fin d ↦ B r h t) = MvPolynomial.boolCubeVec S_ht := by
      ext r
      dsimp only [B]
      rw [Matrix.submatrix_apply, hPi_apply, MvPolynomial.boolCubeVec_apply]
      simp [S_ht]
    have hcard_S : S_ht.card = alphaCount h.1 t.1 := by
      dsimp [S_ht, alphaCount]
      refine Finset.card_bij (fun (r : Fin d) _ ↦ j_idx t r) ?_ ?_ ?_
      · intro r hr
        have hrα : u (j_idx t r) ⬝ᵥ v (i_u h.1) = α := (Finset.mem_filter.mp hr).2
        exact Finset.mem_filter.mpr ⟨(enumAt t.1 r).2, hrα⟩
      · intro r₁ _ r₂ _ heq
        exact (enumAt t.1).injective (Subtype.ext heq)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjA, hjα⟩
        refine ⟨(enumAt t.1).symm ⟨j, hjA⟩, ?_, ?_⟩
        · simp [j_idx, hjα]
        · simp [j_idx]
    rw [hvec_eq]
    dsimp only [f]
    rw [MvPolynomial.eval_multilinearInterpolant]
    dsimp [g]
    rw [hcard_S]
    by_cases hht : h = t
    · subst hht
      simp [hH_ell h.1 h.2]
    · have hval_ne : t.1 ≠ h.1 := fun heq ↦ hht (Subtype.ext heq.symm)
      have hne_ell : alphaCount h.1 t.1 ≠ ℓ := hcount_ne_ell h.2 hval_ne
      simp [hht, hne_ell]
  have hP_lower : Fintype.card H - 1 ≤ P.rank :=
    card_sub_one_le_rank_vecMulVec_sub_one hP_entries
  have hH_card_le : H_finset.card ≤ (n + 1) ^ d + 1 := by
    have h1 : Fintype.card H - 1 ≤ (n + 1) ^ d := hP_lower.trans hP_upper
    rw [Fintype.card_coe] at h1
    omega
  calc L ≤ d * H_finset.card := hL_le
    _ ≤ d * ((n + 1) ^ d + 1) := Nat.mul_le_mul_left d hH_card_le

/-- **Lemma 11 (`lem:equal-sum-moonflower`, `main.tex` lines 16–25)**: Let
$(\mathcal{U}, \mathcal{V})$ be a typical $3$-restricted MVF modulo $m = p^a q^b$. For every
$w \in \mathbb{Z}_m^n$ and every $d \ge 1$, if $A_1, \dots, A_L \in C_w^{(d)}$ is a moonflower,
then $L \le d((n + 1)^d + 1)$. -/
theorem equal_sum_moonflower_bound {K n m : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hTyp : IsTypicalThreeRestrictedMVF u v)
    (w : Fin n → ZMod m) {d L : ℕ} (hd : 1 ≤ d)
    (A : Fin L → Finset (Fin K))
    (hA_mem : ∀ h : Fin L, A h ∈ collisionClass u d w)
    (hA_mf : IsMoonflower A) :
    L ≤ d * ((n + 1) ^ d + 1) := by
  have : NeZero m := hTyp.neZero_m
  rw [isTypicalThreeRestrictedMVF_iff] at hTyp
  rcases hTyp with ⟨p, q, a, b, α, β, _, hq, _, _, hb, hm, hMVF, hα_dvd, hα_ndvd, hβ_dvd, hβ_ndvd⟩
  have hdvd : q ^ b ∣ m := ⟨p ^ a, hm.trans (mul_comm _ _)⟩
  have hα_low : q ^ (b - 1) ∣ α.val :=
    (dvd_mul_left (q ^ (b - 1)) (p ^ a)).trans hα_dvd
  have hβ_div : q ^ b ∣ β.val :=
    (dvd_mul_left (q ^ b) (p ^ (a - 1))).trans hβ_dvd
  have hβ_ne : β ≠ 0 := by
    intro h0
    apply hβ_ndvd
    rw [h0, ZMod.val_zero]
    exact dvd_zero _
  exact equal_sum_moonflower_bound_of_primePow_dvd hMVF hβ_ne
    hq hb hdvd hα_low hα_ndvd hβ_div w hd A hA_mem hA_mf

end Papers.arxiv_2608_27859

/- ===== inlined: Papers/arxiv_2608_27859/CollisionRecurrence.lean ===== -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2608_27859/README.md.
-/


/-!
# Collision-Class Recurrence and Sumset Partition Bounds

This module formalizes the collision-class recurrence and sumset partition bounds in Section 3
(`main.tex` lines 155–196) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`):

- **Maximum collision class size $F_d$ (`main.tex` line 157)**:
  `maxCollisionClassCard u d = max_{w ∈ ℤ_m^n} |C_w^{(d)}|`.
- **Base case $F_1 \le 1$ (`main.tex` line 181)**: `maxCollisionClassCard_one_le` and
  `maxCollisionClassCard_one_eq_one`.
- **Maximal moonflower greedy intersection recurrence (`main.tex` lines 160–180)**:
  $F_s \le s M_s F_{s-1} \le 2 s^2 (n + 1)^s F_{s-1}$
  (`maxCollisionClassCard_le_mul_of_moonflower_bound` and
  `maxCollisionClassCard_le_two_sq_pow_mul`).
- **Explicit product and polynomial bound (`main.tex` lines 183–186)**:
  $F_s \le \prod_{d=2}^s 2 d^2 (n + 1)^d \le n^{3 s^2}$ for $s \ge 2$ and $n \ge 4$
  (`maxCollisionClassCard_le_prod` and `maxCollisionClassCard_le_pow`).
- **Partition binomial bound (`main.tex` lines 187–196)**:
  $\binom{K}{s} \le m^n F_s \le m^n n^{3 s^2}$ (`choose_le_pow_mul_maxCollisionClassCard` and
  `choose_le_pow_mul_pow_three_sq`).
-/

namespace Papers.arxiv_2608_27859


/-! ## Part 1: Maximum Collision Class Size $F_d$ and Recurrence (`main.tex` lines 155–186) -/

/-- Maximum collision-class cardinality $F_d := \max_{w \in \mathbb{Z}_m^n} |C_w^{(d)}|$
(`main.tex` line 157). -/
def maxCollisionClassCard {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n → ZMod m)).sup fun w ↦ (collisionClass u d w).card

theorem maxCollisionClassCard_def {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) :
    maxCollisionClassCard u d =
      (Finset.univ : Finset (Fin n → ZMod m)).sup fun w ↦ (collisionClass u d w).card := by
  rfl

theorem card_collisionClass_le_maxCollisionClassCard {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d : ℕ) (w : Fin n → ZMod m) :
    (collisionClass u d w).card ≤ maxCollisionClassCard u d :=
  Finset.le_sup (f := fun w ↦ (collisionClass u d w).card) (Finset.mem_univ w)

theorem maxCollisionClassCard_le_iff {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (d B : ℕ) :
    maxCollisionClassCard u d ≤ B ↔
      ∀ w : Fin n → ZMod m, (collisionClass u d w).card ≤ B := by
  unfold maxCollisionClassCard
  simp

/-- Since the vectors $u_i$ in a matching vector family are distinct, every $1$-sum collision class
has size at most $1$, so $F_1 \le 1$ (`main.tex` line 181). -/
theorem maxCollisionClassCard_one_le {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hinj : Function.Injective u) :
    maxCollisionClassCard u 1 ≤ 1 := by
  rw [maxCollisionClassCard_le_iff]
  intro w
  refine Finset.card_le_one.mpr fun A₁ hA₁ A₂ hA₂ ↦ ?_
  rcases mem_collisionClass_iff.mp hA₁ with ⟨hc₁, hs₁⟩
  rcases mem_collisionClass_iff.mp hA₂ with ⟨hc₂, hs₂⟩
  rcases Finset.card_eq_one.mp hc₁ with ⟨i₁, rfl⟩
  rcases Finset.card_eq_one.mp hc₂ with ⟨i₂, rfl⟩
  rw [subsetSum_singleton] at hs₁ hs₂
  have hi : i₁ = i₂ := hinj (hs₁.trans hs₂.symm)
  rw [hi]

/-- When $K \ge 1$ and $u$ is injective, $F_1 = 1$ (`main.tex` line 181). -/
theorem maxCollisionClassCard_one_eq_one {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hK : 1 ≤ K) (hinj : Function.Injective u) :
    maxCollisionClassCard u 1 = 1 := by
  refine le_antisymm (maxCollisionClassCard_one_le hinj) ?_
  let i₀ : Fin K := ⟨0, hK⟩
  have hmem : ({i₀} : Finset (Fin K)) ∈ collisionClass u 1 (u i₀) := by
    rw [mem_collisionClass_iff]
    exact ⟨Finset.card_singleton i₀, subsetSum_singleton u i₀⟩
  have hpos : 1 ≤ (collisionClass u 1 (u i₀)).card :=
    Finset.card_pos.mpr ⟨{i₀}, hmem⟩
  exact hpos.trans (card_collisionClass_le_maxCollisionClassCard u 1 (u i₀))

/-- Removing a fixed element $i \in T$ maps $\{T \in C_w^{(s)} : i \in T\}$ injectively into
$C_{w - u_i}^{(s-1)}$, so $|\{T \in C_w^{(s)} : i \in T\}| \le |C_{w - u_i}^{(s-1)}| \le F_{s-1}$
(`main.tex` lines 168–172). -/
theorem card_filter_mem_collisionClass_le {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s : ℕ} (w : Fin n → ZMod m) (i : Fin K) :
    ((collisionClass u s w).filter fun T ↦ i ∈ T).card ≤
      maxCollisionClassCard u (s - 1) := by
  classical
  have hle : ((collisionClass u s w).filter fun T ↦ i ∈ T).card ≤
      (collisionClass u (s - 1) (w - u i)).card := by
    refine Finset.card_le_card_of_injOn (fun T ↦ T.erase i) ?_ ?_
    · intro T hT
      rw [Finset.mem_coe, Finset.mem_filter, mem_collisionClass_iff] at hT
      rcases hT with ⟨⟨hcard, hsum⟩, hiT⟩
      rw [Finset.mem_coe, mem_collisionClass_iff]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_erase_of_mem hiT, hcard]
      · have hadd := subsetSum_erase_add u hiT
        rw [hsum] at hadd
        exact eq_sub_of_add_eq hadd
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp at heq
      rw [Finset.mem_coe, Finset.mem_filter] at hT₁ hT₂
      rw [← Finset.insert_erase hT₁.2, heq, Finset.insert_erase hT₂.2]
  exact hle.trans (card_collisionClass_le_maxCollisionClassCard u (s - 1) (w - u i))

/-- **Maximal moonflower greedy intersection step (`main.tex` lines 160–172)**: Fix $s \ge 1$ and
$w \in \mathbb{Z}_m^n$. If every moonflower in $C_w^{(s)}$ has size at most $M_s$, then choosing a
largest moonflower $\mathcal{F} \subseteq C_w^{(s)}$ and setting $W = \bigcup_{S \in \mathcal{F}} S$
forces every $T \in C_w^{(s)}$ to intersect $W$, yielding
$$|C_w^{(s)}| \le s \cdot M_s \cdot F_{s-1}.$$ -/
theorem card_collisionClass_le_mul_of_moonflower_bound {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s M_s : ℕ} (hs : 1 ≤ s) (w : Fin n → ZMod m)
    (hmf_bound : ∀ (L : ℕ) (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u s w) → IsMoonflower A → L ≤ M_s) :
    (collisionClass u s w).card ≤ s * M_s * maxCollisionClassCard u (s - 1) := by
  classical
  let mfFamily : Finset (Finset (Finset (Fin K))) :=
    (collisionClass u s w).powerset.filter IsMoonflowerFamily
  have hempty_mem : ∅ ∈ mfFamily := by
    simp [mfFamily, Finset.isMoonflowerFamily_empty]
  rcases Finset.exists_max_image mfFamily Finset.card ⟨∅, hempty_mem⟩ with
    ⟨ℱ, hℱ_mem, hℱ_max⟩
  have hℱ_sub : ℱ ⊆ collisionClass u s w :=
    Finset.mem_powerset.mp (Finset.mem_filter.mp hℱ_mem).1
  have hℱ_mf : IsMoonflowerFamily ℱ := (Finset.mem_filter.mp hℱ_mem).2
  rcases hℱ_mf.exists_fin_indexing with ⟨A, _, hA_mem, hA_mf⟩
  have hℱ_card_le : ℱ.card ≤ M_s :=
    hmf_bound ℱ.card A (fun h ↦ hℱ_sub (hA_mem h)) hA_mf
  let W : Finset (Fin K) := ℱ.biUnion id
  have hW_card : W.card ≤ s * M_s := by
    calc W.card ≤ ∑ S ∈ ℱ, S.card := Finset.card_biUnion_le
      _ = ∑ _S ∈ ℱ, s := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        exact (mem_collisionClass_iff.mp (hℱ_sub hS)).1
      _ = ℱ.card * s := by simp [Finset.sum_const]
      _ = s * ℱ.card := mul_comm _ _
      _ ≤ s * M_s := Nat.mul_le_mul_left s hℱ_card_le
  -- Every T ∈ C_w^{(s)} intersects W; otherwise ℱ ∪ {T} would be a larger moonflower.
  have hcov : collisionClass u s w ⊆
      W.biUnion (fun i ↦ (collisionClass u s w).filter fun T ↦ i ∈ T) := by
    intro T hT
    rw [Finset.mem_biUnion]
    by_contra hnot
    push Not at hnot
    have hdisj : Disjoint T W := by
      refine Finset.disjoint_left.mpr fun i hiT hiW ↦ ?_
      exact hnot i hiW (Finset.mem_filter.mpr ⟨hT, hiT⟩)
    have hT_card : T.card = s := (mem_collisionClass_iff.mp hT).1
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases hℱ_mf.insert_of_disjoint_biUnion hT_ne hdisj with ⟨hT_notMem, hins_mf⟩
    have hins_sub : insert T ℱ ⊆ collisionClass u s w :=
      Finset.insert_subset_iff.mpr ⟨hT, hℱ_sub⟩
    have hins_mem : insert T ℱ ∈ mfFamily :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hins_sub, hins_mf⟩
    have hle := hℱ_max (insert T ℱ) hins_mem
    rw [Finset.card_insert_of_notMem hT_notMem] at hle
    omega
  calc (collisionClass u s w).card
      ≤ (W.biUnion (fun i ↦ (collisionClass u s w).filter fun T ↦ i ∈ T)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ i ∈ W, ((collisionClass u s w).filter fun T ↦ i ∈ T).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ W, maxCollisionClassCard u (s - 1) :=
        Finset.sum_le_sum fun i _ ↦ card_filter_mem_collisionClass_le u w i
    _ = W.card * maxCollisionClassCard u (s - 1) := by simp [Finset.sum_const]
    _ ≤ (s * M_s) * maxCollisionClassCard u (s - 1) :=
        Nat.mul_le_mul_right _ hW_card

/-- **Recurrence $F_s \le s M_s F_{s-1}$ (`main.tex` line 175)**: If every moonflower in every
$s$-sum collision class $C_w^{(s)}$ has size at most $M_s$, then $F_s \le s M_s F_{s-1}$. -/
theorem maxCollisionClassCard_le_mul_of_moonflower_bound {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s M_s : ℕ} (hs : 1 ≤ s)
    (hmf_bound : ∀ (w : Fin n → ZMod m) (L : ℕ) (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u s w) → IsMoonflower A → L ≤ M_s) :
    maxCollisionClassCard u s ≤ s * M_s * maxCollisionClassCard u (s - 1) := by
  rw [maxCollisionClassCard_le_iff]
  intro w
  exact card_collisionClass_le_mul_of_moonflower_bound u hs w (hmf_bound w)

/-- **Recurrence $F_s \le 2 s^2 (n + 1)^s F_{s-1}$ (`main.tex` line 179)**: Under the equal-sum
moonflower bound $L \le s((n + 1)^s + 1)$, we have $M_s \le 2 s (n + 1)^s$ and hence
$F_s \le 2 s^2 (n + 1)^s F_{s-1}$. -/
theorem maxCollisionClassCard_le_two_sq_pow_mul {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) {s : ℕ} (hs : 1 ≤ s)
    (hmf_bound : ∀ (w : Fin n → ZMod m) (L : ℕ) (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u s w) → IsMoonflower A →
        L ≤ s * ((n + 1) ^ s + 1)) :
    maxCollisionClassCard u s ≤
      (2 * s ^ 2 * (n + 1) ^ s) * maxCollisionClassCard u (s - 1) := by
  have h1 := maxCollisionClassCard_le_mul_of_moonflower_bound u hs hmf_bound
  have hpow_pos : 1 ≤ (n + 1) ^ s := Nat.one_le_pow s (n + 1) (by omega)
  have hfactor : s * (s * ((n + 1) ^ s + 1)) ≤ 2 * s ^ 2 * (n + 1) ^ s := by
    calc s * (s * ((n + 1) ^ s + 1))
        = s ^ 2 * ((n + 1) ^ s + 1) := by ring
      _ ≤ s ^ 2 * ((n + 1) ^ s + (n + 1) ^ s) :=
        Nat.mul_le_mul_left (s ^ 2) (Nat.add_le_add_left hpow_pos _)
      _ = 2 * s ^ 2 * (n + 1) ^ s := by ring
  exact h1.trans (Nat.mul_le_mul_right _ hfactor)

/-! ## Part 2: Product Bound $F_s \le \prod_{d=2}^s 2 d^2 (n + 1)^d \le n^{3 s^2}$ -/

/-- **Product bound $F_s \le \prod_{d=2}^s 2 d^2 (n + 1)^d$ (`main.tex` line 183)**: If $u$ is
injective and satisfies the equal-sum moonflower bound for every $1 \le d \le s$, then
$$F_s \le \prod_{d \in [2, s]} 2 d^2 (n + 1)^d.$$ -/
theorem maxCollisionClassCard_le_prod {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hinj : Function.Injective u)
    (hmf_bound : ∀ {d : ℕ}, 1 ≤ d → ∀ (w : Fin n → ZMod m) (L : ℕ)
      (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u d w) → IsMoonflower A →
        L ≤ d * ((n + 1) ^ d + 1)) :
    ∀ {s : ℕ}, 1 ≤ s →
      maxCollisionClassCard u s ≤
        ∏ d ∈ Finset.Icc 2 s, (2 * d ^ 2 * (n + 1) ^ d) := by
  intro s hs
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      simpa using maxCollisionClassCard_one_le hinj
    · have hk1 : 1 ≤ k := by omega
      have hstep := maxCollisionClassCard_le_two_sq_pow_mul u (by omega : 1 ≤ k + 1)
        (hmf_bound (by omega))
      simp only [Nat.add_sub_cancel] at hstep
      have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotMem : k + 1 ∉ Finset.Icc 2 k := by
        simp [Finset.mem_Icc]
      rw [hIcc, Finset.prod_insert hnotMem]
      exact hstep.trans (Nat.mul_le_mul_left _ (ih hk1))

/-- For every $d \ge 2$ and $n \ge 4$, $2 d^2 (n + 1)^d \le n^{6 d - 3}$. -/
private theorem two_mul_sq_mul_add_one_pow_le {n d : ℕ} (hn : 4 ≤ n) (hd : 2 ≤ d) :
    2 * d ^ 2 * (n + 1) ^ d ≤ n ^ (6 * d - 3) := by
  have h2_le_n : 2 ≤ n := by omega
  have hd_le_pow : d ≤ n ^ d := le_of_lt (Nat.lt_pow_self (by omega : 1 < n))
  have hd2_le : d ^ 2 ≤ n ^ (2 * d) := by
    calc d ^ 2 = d * d := sq d
      _ ≤ n ^ d * n ^ d := Nat.mul_le_mul hd_le_pow hd_le_pow
      _ = n ^ (2 * d) := by rw [← pow_add, two_mul]
  have hn1_le : n + 1 ≤ n ^ 2 := by
    calc n + 1 ≤ 4 * n := by omega
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n ^ 2 := (sq n).symm
  have hpow_le : (n + 1) ^ d ≤ n ^ (2 * d) := by
    calc (n + 1) ^ d ≤ (n ^ 2) ^ d := Nat.pow_le_pow_left hn1_le d
      _ = n ^ (2 * d) := (pow_mul n 2 d).symm
  have hprod_le : 2 * d ^ 2 * (n + 1) ^ d ≤ n ^ (4 * d + 1) := by
    calc 2 * d ^ 2 * (n + 1) ^ d
        ≤ n * n ^ (2 * d) * n ^ (2 * d) :=
          Nat.mul_le_mul (Nat.mul_le_mul h2_le_n hd2_le) hpow_le
      _ = n ^ 1 * n ^ (2 * d) * n ^ (2 * d) := by rw [pow_one]
      _ = n ^ (4 * d + 1) := by
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  exact hprod_le.trans (Nat.pow_le_pow_right (by omega : 0 < n) (by omega))

/-- **Collision-class polynomial bound $F_s \le n^{3 s^2}$ (`main.tex` lines 159, 183–186)**:
For $s \ge 1$ and $n \ge 4$, if $u$ is injective and satisfies the equal-sum moonflower bound,
then $F_s \le n^{3 s^2}$. -/
theorem maxCollisionClassCard_le_pow {K n m : ℕ} [NeZero m]
    {u : Fin K → Fin n → ZMod m} (hinj : Function.Injective u)
    (hmf_bound : ∀ {d : ℕ}, 1 ≤ d → ∀ (w : Fin n → ZMod m) (L : ℕ)
      (A : Fin L → Finset (Fin K)),
      (∀ h : Fin L, A h ∈ collisionClass u d w) → IsMoonflower A →
        L ≤ d * ((n + 1) ^ d + 1))
    {s : ℕ} (hs : 1 ≤ s) (hn : 4 ≤ n) :
    maxCollisionClassCard u s ≤ n ^ (3 * s ^ 2) := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      calc maxCollisionClassCard u 1 ≤ 1 := maxCollisionClassCard_one_le hinj
        _ ≤ n ^ (3 * 1 ^ 2) := Nat.one_le_pow _ n (by omega)
    · have hk1 : 1 ≤ k := by omega
      have hstep := maxCollisionClassCard_le_two_sq_pow_mul u (by omega : 1 ≤ k + 1)
        (hmf_bound (by omega))
      simp only [Nat.add_sub_cancel] at hstep
      have hfac := two_mul_sq_mul_add_one_pow_le hn (by omega : 2 ≤ k + 1)
      have hexp : (6 * (k + 1) - 3) + 3 * k ^ 2 = 3 * (k + 1) ^ 2 := by
        have : 6 * (k + 1) ≥ 3 := by omega
        zify [this]
        ring
      calc maxCollisionClassCard u (k + 1)
          ≤ (2 * (k + 1) ^ 2 * (n + 1) ^ (k + 1)) * maxCollisionClassCard u k := hstep
        _ ≤ n ^ (6 * (k + 1) - 3) * n ^ (3 * k ^ 2) := Nat.mul_le_mul hfac (ih hk1)
        _ = n ^ ((6 * (k + 1) - 3) + 3 * k ^ 2) := (pow_add n _ _).symm
        _ = n ^ (3 * (k + 1) ^ 2) := by rw [hexp]

/-- **Partition binomial inequality (`main.tex` lines 187–195)**:
$$\binom{K}{s} = \sum_{w \in \mathbb{Z}_m^n} |C_w^{(s)}| \le m^n F_s.$$ -/
theorem choose_le_pow_mul_maxCollisionClassCard {K n m : ℕ} [NeZero m]
    (u : Fin K → Fin n → ZMod m) (s : ℕ) :
    K.choose s ≤ m ^ n * maxCollisionClassCard u s := by
  rw [← sum_card_collisionClass_eq_choose u s]
  calc (∑ w : Fin n → ZMod m, (collisionClass u s w).card)
      ≤ ∑ _w : Fin n → ZMod m, maxCollisionClassCard u s :=
        Finset.sum_le_sum fun w _ ↦ card_collisionClass_le_maxCollisionClassCard u s w
    _ = m ^ n * maxCollisionClassCard u s := by
      simp [Finset.sum_const, Fintype.card_pi, ZMod.card]

/-- **Binomial upper bound $\binom{K}{s} \le m^n n^{3 s^2}$ (`main.tex` lines 189–196)** for any
typical $3$-restricted MVF when $s \ge 1$ and $n \ge 4$. -/
theorem choose_le_pow_mul_pow_three_sq {K n m : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hTyp : IsTypicalThreeRestrictedMVF u v)
    {s : ℕ} (hs : 1 ≤ s) (hn : 4 ≤ n) :
    K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) := by
  have : NeZero m := hTyp.neZero_m
  have hinj : Function.Injective u := hTyp.injective_left
  calc K.choose s ≤ m ^ n * maxCollisionClassCard u s :=
        choose_le_pow_mul_maxCollisionClassCard u s
    _ ≤ m ^ n * n ^ (3 * s ^ 2) :=
        Nat.mul_le_mul_left (m ^ n)
          (maxCollisionClassCard_le_pow hinj
            (fun hd w L A hA hmf ↦ equal_sum_moonflower_bound hTyp w hd A hA hmf) hs hn)

end Papers.arxiv_2608_27859

/- ===== inlined: Papers/arxiv_2608_27859/MainResults.lean ===== -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sidhant Saraogi, "Improved Subexponential
   Upper Bounds for $3$-Restricted Matching Vector Families", arXiv:2608.27859 (v1),
   https://arxiv.org/abs/2608.27859. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2608_27859/README.md.
-/



/-!
# Main Asymptotic Bounds: Theorem 3 and Corollary 4

This module completes the formalization of the main results (Theorem 3, `thm:mvf-upper`, and
Corollary 4, `cor:mvc-lower`) of Sidhant Saraogi, *"Improved Subexponential Upper Bounds for
$3$-Restricted Matching Vector Families"* (`arXiv:2608.27859v1`), building on the collision-class
recurrence and unified power bound $K^s \le m^n n^{4 s^2}$ in `CollisionRecurrence`:

- **Logarithmic upper bound (`main.tex` lines 199–215)**:
  $\log K \le 21 \sqrt{n \log m \log n}$ for every $3$-restricted MVF $(u, v)$ in $\mathbb{Z}_m^n$
  with $m \ge 2$ and $n \ge 4$ (`log_card_le_of_isRestrictedMVF_three`).
- **Theorem 3 (`thm:mvf-upper`, `intro.tex` lines 79–92, `main.tex` lines 147–216)**:
  $\mathrm{MV}(m, n, 3) \le 2^{C \sqrt{n \log m \log n}}$ for every $n \ge 2$ and
  $2 \le m \le \sqrt{n}$ (`mvf_three_restricted_upper_bound`), and the constant-$m$ specialization
  $\mathrm{MV}(m, n, 3) \le 2^{C_m \sqrt{n \log n}}$ (`mvf_three_restricted_upper_bound_const`).
- **Corollary 4 (`cor:mvc-lower`, `intro.tex` lines 96–105)**:
  Every $3$-query matching vector code obtained from a $3$-restricted MVF in $\mathbb{Z}_m^n$ with
  $2 \le m \le \sqrt{n}$, message length $K \ge 3$ (so $\log \log K > 0$), and codeword length
  $N = m^n$ satisfies $N \ge \exp(c (\log K)^2 / \log \log K)$ (`three_query_mvc_lower_bound` and
  `exists_threeQueryMVCode_lower_bound`).
- **Non-vacuity and boundary witnesses**: `exists_nondegenerate_typicalThreeRestrictedMVF`
  ($m = 6, n = 36, K = 3$, jointly satisfying $2 \le m \le \sqrt{n}$, $3 \le K$,
  `IsTypicalThreeRestrictedMVF`, `ThreeQueryMVCode`, and `IsLocallyDecodableCode`) and
  `exists_not_isTypicalThreeRestrictedMVF_primePow` ($m = 4$ obstruction).
-/

namespace Papers.arxiv_2608_27859


/-! ## Power Bound $K^s \le m^n n^{4 s^2}$ and Main Asymptotic Results -/

/-- Elementary binomial lower bound $K^s \le s^s \binom{K}{s}$ for all $s \le K$
(`main.tex` line 209: $\binom{K}{s} \ge (K / s)^s$). -/
theorem pow_le_pow_self_mul_choose : ∀ (s K : ℕ), s ≤ K → K ^ s ≤ s ^ s * K.choose s
  | 0, K, _ => by simp
  | s + 1, K, hsK => by
    rcases eq_zero_or_pos s with rfl | hs_pos
    · simp
    · have hK_pos : 1 ≤ K := by omega
      have hK_eq : K - 1 + 1 = K := Nat.sub_add_cancel hK_pos
      have hs_le : s ≤ K - 1 := by omega
      have hcross : s * K ≤ (s + 1) * (K - 1) := by
        have : s * K + (K - (s + 1)) = (s + 1) * (K - 1) := by
          zify [hK_pos, hsK]
          ring
        omega
      have hpow_cross : s ^ s * K ^ s ≤ (s + 1) ^ s * (K - 1) ^ s := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left hcross s
      have ih := pow_le_pow_self_mul_choose s (K - 1) hs_le
      have hchoose_id : K * (K - 1).choose s = (s + 1) * K.choose (s + 1) := by
        have h1 := Nat.add_one_mul_choose_eq (K - 1) s
        rwa [hK_eq, mul_comm (K.choose (s + 1)) (s + 1)] at h1
      have hmul : s ^ s * K ^ (s + 1) ≤ s ^ s * ((s + 1) ^ (s + 1) * K.choose (s + 1)) := by
        calc s ^ s * K ^ (s + 1)
            = (s ^ s * K ^ s) * K := by rw [pow_succ, mul_assoc]
          _ ≤ ((s + 1) ^ s * (K - 1) ^ s) * K := Nat.mul_le_mul_right K hpow_cross
          _ = (s + 1) ^ s * ((K - 1) ^ s * K) := by ring
          _ ≤ (s + 1) ^ s * ((s ^ s * (K - 1).choose s) * K) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right K ih)
          _ = s ^ s * (s + 1) ^ s * (K * (K - 1).choose s) := by ring
          _ = s ^ s * (s + 1) ^ s * ((s + 1) * K.choose (s + 1)) := by rw [hchoose_id]
          _ = s ^ s * ((s + 1) ^ (s + 1) * K.choose (s + 1)) := by rw [pow_succ]; ring
      exact Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos hs_pos)

/-- For every $K, s$ and $M \ge 1$, if $\binom{K}{s} \le M$, then $K^s \le s^s M$. -/
private theorem pow_le_pow_self_mul_of_choose_le {K s M : ℕ} (hM : 1 ≤ M)
    (hch : K.choose s ≤ M) :
    K ^ s ≤ s ^ s * M := by
  by_cases hsK : s ≤ K
  · exact (pow_le_pow_self_mul_choose s K hsK).trans (Nat.mul_le_mul_left (s ^ s) hch)
  · have hKs : K ≤ s := by omega
    calc K ^ s ≤ s ^ s := Nat.pow_le_pow_left hKs s
      _ = s ^ s * 1 := (mul_one _).symm
      _ ≤ s ^ s * M := Nat.mul_le_mul_left (s ^ s) hM

/-- Iterated modular reduction: when $d \mid m'$ and $m' \mid m$, reducing modulo $m'$ and then
modulo $d$ equals reducing directly modulo $d$. -/
private theorem reduceFamilyMod_trans {K n m m' d : ℕ}
    (hd : d ∣ m') (hm' : m' ∣ m) (u : Fin K → Fin n → ZMod m) :
    reduceFamilyMod d (reduceFamilyMod m' u) = reduceFamilyMod d u := by
  ext i k
  simp only [InformationTheory.reduceFamilyMod_apply,
    ← ZMod.castHom_apply (h := hd) (R := ZMod d),
    ← ZMod.castHom_apply (h := hm') (R := ZMod m'),
    ← ZMod.castHom_apply (h := hd.trans hm') (R := ZMod d)]
  exact RingHom.congr_fun (Subsingleton.elim
    ((ZMod.castHom hd (ZMod d)).comp (ZMod.castHom hm' (ZMod m')))
    (ZMod.castHom (hd.trans hm') (ZMod d))) (u i k)

/-- Reducing a family modulo $m$ itself is the identity. -/
private theorem reduceFamilyMod_self {K n m : ℕ}
    (u : Fin K → Fin n → ZMod m) :
    reduceFamilyMod m u = u := by
  ext i k
  simp [InformationTheory.reduceFamilyMod_apply]

/-- **Unified power bound $K^s \le m^n n^{4 s^2}$ for any $3$-restricted MVF (`main.tex` lines
148–196)**: For every $3$-restricted MVF $(u, v)$ in $\mathbb{Z}_m^n$ with $m \ge 2$, $n \ge 4$,
and $s \ge 2$, we have $K^s \le m^n n^{4 s^2}$.
The proof follows lines 148–153 of `main.tex`: we pass to a divisor-minimal modulus $m' \mid m$
for which $(u, v) \bmod m'$ remains a $3$-restricted MVF, and branch on whether $m'$ is a prime
power (applying Lemma 7 `isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow` and Lemma 11
`equal_sum_moonflower_bound` when $m'$ is not a prime power, and the prime-power level dichotomy
`card_le_add_one_sq_of_same_primePow_level` / `equal_sum_moonflower_bound_of_primePow_dvd` when
$m'$ is a prime power). -/
theorem pow_card_le_of_isRestrictedMVF_three {K n m s : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hm : 2 ≤ m) (hn : 4 ≤ n) (hs : 2 ≤ s)
    (hMVF : IsRestrictedMVF 3 u v) :
    K ^ s ≤ m ^ n * n ^ (4 * s ^ 2) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have hss : s ^ s ≤ n ^ (s ^ 2) := by
    have hs_le_pow : s ≤ n ^ s := le_of_lt (Nat.lt_pow_self (by omega : 1 < n))
    calc s ^ s ≤ (n ^ s) ^ s := Nat.pow_le_pow_left hs_le_pow s
      _ = n ^ (s ^ 2) := by rw [← pow_mul, sq]
  have h_from_choose : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) →
      K ^ s ≤ m ^ n * n ^ (4 * s ^ 2) := by
    intro hch
    have hM_pos : 1 ≤ m ^ n * n ^ (3 * s ^ 2) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    calc K ^ s ≤ s ^ s * (m ^ n * n ^ (3 * s ^ 2)) :=
          pow_le_pow_self_mul_of_choose_le hM_pos hch
      _ ≤ n ^ (s ^ 2) * (m ^ n * n ^ (3 * s ^ 2)) :=
          Nat.mul_le_mul_right _ hss
      _ = m ^ n * (n ^ (s ^ 2) * n ^ (3 * s ^ 2)) := by ring
      _ = m ^ n * n ^ (4 * s ^ 2) := by
        rw [← pow_add]
        congr 2
        ring
  by_cases hK : K ≤ 1
  · calc K ^ s ≤ 1 ^ s := Nat.pow_le_pow_left hK s
      _ = 1 := one_pow s
      _ ≤ m ^ n * n ^ (4 * s ^ 2) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  · have hK2 : 2 ≤ K := by omega
    -- Choose a minimal divisor m' ∣ m modulo which (u, v) remains a 3-restricted MVF.
    let P (m' : ℕ) : Prop :=
      m' ∣ m ∧ IsRestrictedMVF 3 (reduceFamilyMod m' u) (reduceFamilyMod m' v)
    have hPm : P m := ⟨dvd_rfl, by simpa [reduceFamilyMod_self] using hMVF⟩
    let m' := Nat.find ⟨m, hPm⟩
    have hm'_spec : P m' := Nat.find_spec ⟨m, hPm⟩
    rcases hm'_spec with ⟨hm'_dvd, hm'_mvf⟩
    have hm'_le : m' ≤ m := Nat.find_min' ⟨m, hPm⟩ hPm
    have hm'_pos : 0 < m' := Nat.pos_of_dvd_of_pos hm'_dvd (by omega)
    have : NeZero m' := ⟨ne_of_gt hm'_pos⟩
    let u' := reduceFamilyMod m' u
    let v' := reduceFamilyMod m' v
    have hm'2 : 2 ≤ m' := by
      rcases (InformationTheory.isRestrictedMVF_iff 3 u' v').mp hm'_mvf with ⟨S', _, hS'⟩
      have hne1 : m' ≠ 1 := hS'.modulus_ne_one hK2
      omega
    have hm'_min : ∀ d : ℕ, d ∣ m' → d < m' →
        ¬ IsRestrictedMVF 3 (reduceFamilyMod d u') (reduceFamilyMod d v') := by
      intro d hd_dvd hd_lt h3d
      rw [reduceFamilyMod_trans hd_dvd hm'_dvd u,
        reduceFamilyMod_trans hd_dvd hm'_dvd v] at h3d
      exact Nat.find_min ⟨m, hPm⟩ hd_lt ⟨hd_dvd.trans hm'_dvd, h3d⟩
    -- Branch on whether the minimal modulus m' is a prime power (`main.tex` lines 150–153).
    by_cases hpp : IsPrimePow m'
    · rcases hpp with ⟨q, k, hq_prime, hk, hm'_eq_symm⟩
      have hq : q.Prime := Nat.prime_iff.mpr hq_prime
      have hm'_eq : m' = q ^ k := hm'_eq_symm.symm
      rcases (InformationTheory.isRestrictedMVF_iff 3 u' v').mp hm'_mvf with
        ⟨S', hS'_card, hS'_mvf⟩
      -- Every nonempty S' of size ≤ 2 is a subset of {α, β} for some α, β ∈ ℤ_{m'} \ {0}.
      have h01 : (⟨0, by omega⟩ : Fin K) ≠ ⟨1, by omega⟩ := ne_of_beq_false rfl
      let α₀ : ZMod m' := u' ⟨0, by omega⟩ ⬝ᵥ v' ⟨1, by omega⟩
      have hα₀_mem : α₀ ∈ S' := hS'_mvf.dotProduct_mem_of_ne h01
      have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ hS'_mvf.zero_notMem (h0 ▸ hα₀_mem)
      have hex_pair : ∃ α β : ZMod m', α ≠ 0 ∧ β ≠ 0 ∧
          IsSMatchingVectorFamily ({α, β} : Finset (ZMod m')) u' v' := by
        by_cases hSc1 : (S'.erase α₀).Nonempty
        · rcases hSc1 with ⟨β₀, hβ₀_mem⟩
          have hβ₀_S : β₀ ∈ S' := Finset.mem_of_mem_erase hβ₀_mem
          have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ hS'_mvf.zero_notMem (h0 ▸ hβ₀_S)
          have hsub : S' ⊆ {α₀, β₀} := by
            intro x hx
            by_cases hxα : x = α₀
            · simp [hxα]
            · have hx_er : x ∈ S'.erase α₀ := Finset.mem_erase.mpr ⟨hxα, hx⟩
              have hcard_er : (S'.erase α₀).card ≤ 1 := by
                have := Finset.card_erase_of_mem hα₀_mem
                omega
              have h_eq : x = β₀ :=
                Finset.card_le_one.mp hcard_er x hx_er β₀ hβ₀_mem
              simp [h_eq]
          refine ⟨α₀, β₀, hα₀_ne, hβ₀_ne, ?_⟩
          refine hS'_mvf.mono hsub ?_
          simp [Ne.symm hα₀_ne, Ne.symm hβ₀_ne]
        · rw [Finset.not_nonempty_iff_eq_empty] at hSc1
          have hsub : S' ⊆ {α₀, α₀} := by
            intro x hx
            by_cases hxα : x = α₀
            · simp [hxα]
            · exfalso
              have : x ∈ (∅ : Finset (ZMod m')) := hSc1 ▸ Finset.mem_erase.mpr ⟨hxα, hx⟩
              exact Finset.notMem_empty x this
          refine ⟨α₀, α₀, hα₀_ne, hα₀_ne, ?_⟩
          refine hS'_mvf.mono hsub ?_
          simp [Ne.symm hα₀_ne]
      rcases hex_pair with ⟨α, β, hα_ne, hβ_ne, hpair_mvf⟩
      have hqk_pos : 0 < q ^ k := Nat.pow_pos hq.pos
      have : NeZero (q ^ k) := ⟨ne_of_gt hqk_pos⟩
      have hα_val_pos : 0 < α.val :=
        Nat.pos_of_ne_zero fun h0 ↦ hα_ne ((ZMod.val_eq_zero α).mp h0)
      have hβ_val_pos : 0 < β.val :=
        Nat.pos_of_ne_zero fun h0 ↦ hβ_ne ((ZMod.val_eq_zero β).mp h0)
      have hnot_α : ¬ (q ^ k ∣ α.val) :=
        Nat.not_dvd_of_pos_of_lt hα_val_pos (hm'_eq ▸ ZMod.val_lt α)
      have hnot_β : ¬ (q ^ k ∣ β.val) :=
        Nat.not_dvd_of_pos_of_lt hβ_val_pos (hm'_eq ▸ ZMod.val_lt β)
      have hex_α : ∃ e : ℕ, ¬ (q ^ e ∣ α.val) := ⟨k, hnot_α⟩
      have hex_β : ∃ e : ℕ, ¬ (q ^ e ∣ β.val) := ⟨k, hnot_β⟩
      let eα := Nat.find hex_α
      let eβ := Nat.find hex_β
      have heα_spec : ¬ (q ^ eα ∣ α.val) := Nat.find_spec hex_α
      have heβ_spec : ¬ (q ^ eβ ∣ β.val) := Nat.find_spec hex_β
      have heα_le : eα ≤ k := Nat.find_min' hex_α hnot_α
      have heβ_le : eβ ≤ k := Nat.find_min' hex_β hnot_β
      have heα_pos : 1 ≤ eα := by
        by_contra h0
        have he0 : eα = 0 := by omega
        exact heα_spec (he0.symm ▸ (pow_zero q).symm ▸ one_dvd _)
      have heβ_pos : 1 ≤ eβ := by
        by_contra h0
        have he0 : eβ = 0 := by omega
        exact heβ_spec (he0.symm ▸ (pow_zero q).symm ▸ one_dvd _)
      have heα_low : q ^ (eα - 1) ∣ α.val :=
        not_not.mp (Nat.find_min hex_α (by omega : eα - 1 < eα))
      have heβ_low : q ^ (eβ - 1) ∣ β.val :=
        not_not.mp (Nat.find_min hex_β (by omega : eβ - 1 < eβ))
      rcases lt_trichotomy eα eβ with hlt | heq | hgt
      · -- eα < eβ: q^{eα} separates α and β, so Lemma 11 applies modulo m'.
        have hdvd_m' : q ^ eα ∣ m' :=
          hm'_eq ▸ Nat.pow_dvd_pow q heα_le
        have hβ_div : q ^ eα ∣ β.val :=
          (Nat.pow_dvd_pow q (by omega : eα ≤ eβ - 1)).trans heβ_low
        have hF_le : maxCollisionClassCard u' s ≤ n ^ (3 * s ^ 2) :=
          maxCollisionClassCard_le_pow hpair_mvf.injective_left
            (fun hd w L A hA hmf ↦ equal_sum_moonflower_bound_of_primePow_dvd
              hpair_mvf hβ_ne hq heα_pos hdvd_m' heα_low heα_spec hβ_div w hd A hA hmf)
            (by omega) hn
        have hch : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) := by
          calc K.choose s ≤ m' ^ n * maxCollisionClassCard u' s :=
                choose_le_pow_mul_maxCollisionClassCard u' s
            _ ≤ m ^ n * n ^ (3 * s ^ 2) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hm'_le n) hF_le
        exact h_from_choose hch
      · -- eα = eβ: both α and β lie at the same prime-power level, so K ≤ (n + 1)^2.
        have hdvd_m' : q ^ eα ∣ m' :=
          hm'_eq ▸ Nat.pow_dvd_pow q heα_le
        have hK_le : K ≤ (n + 1) ^ 2 :=
          card_le_add_one_sq_of_same_primePow_level hpair_mvf hq heα_pos hdvd_m'
            heα_low heα_spec (heq ▸ heβ_low) (heq ▸ heβ_spec)
        have hn1_le : n + 1 ≤ n ^ 2 := by
          calc n + 1 ≤ 4 * n := by omega
            _ ≤ n * n := Nat.mul_le_mul_right n hn
            _ = n ^ 2 := (sq n).symm
        have hK_le_n4 : K ≤ n ^ 4 := by
          calc K ≤ (n + 1) ^ 2 := hK_le
            _ ≤ (n ^ 2) ^ 2 := Nat.pow_le_pow_left hn1_le 2
            _ = n ^ 4 := by ring
        calc K ^ s ≤ (n ^ 4) ^ s := Nat.pow_le_pow_left hK_le_n4 s
          _ = n ^ (4 * s) := (pow_mul n 4 s).symm
          _ ≤ n ^ (4 * s ^ 2) :=
            Nat.pow_le_pow_right (by omega : 0 < n) (by nlinarith)
          _ = 1 * n ^ (4 * s ^ 2) := (one_mul _).symm
          _ ≤ m ^ n * n ^ (4 * s ^ 2) :=
            Nat.mul_le_mul_right _ (Nat.one_le_pow n m (by omega))
      · -- eβ < eα: symmetric to eα < eβ by swapping α and β.
        have hdvd_m' : q ^ eβ ∣ m' :=
          hm'_eq ▸ Nat.pow_dvd_pow q heβ_le
        have hα_div : q ^ eβ ∣ α.val :=
          (Nat.pow_dvd_pow q (by omega : eβ ≤ eα - 1)).trans heα_low
        have hpair_swap : IsSMatchingVectorFamily ({β, α} : Finset (ZMod m')) u' v' := by
          simpa [Finset.pair_comm] using hpair_mvf
        have hF_le : maxCollisionClassCard u' s ≤ n ^ (3 * s ^ 2) :=
          maxCollisionClassCard_le_pow hpair_swap.injective_left
            (fun hd w L A hA hmf ↦ equal_sum_moonflower_bound_of_primePow_dvd
              hpair_swap hα_ne hq heβ_pos hdvd_m' heβ_low heβ_spec hα_div w hd A hA hmf)
            (by omega) hn
        have hch : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) := by
          calc K.choose s ≤ m' ^ n * maxCollisionClassCard u' s :=
                choose_le_pow_mul_maxCollisionClassCard u' s
            _ ≤ m ^ n * n ^ (3 * s ^ 2) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left hm'_le n) hF_le
        exact h_from_choose hch
    · -- m' is not a prime power: apply Lemma 7 (`lem:residues`).
      have hTyp : IsTypicalThreeRestrictedMVF u' v' :=
        isTypicalThreeRestrictedMVF_of_minimal_not_isPrimePow hm'2 hm'_mvf hm'_min hpp
      have hch' : K.choose s ≤ m' ^ n * n ^ (3 * s ^ 2) :=
        choose_le_pow_mul_pow_three_sq hTyp (by omega) hn
      have hch : K.choose s ≤ m ^ n * n ^ (3 * s ^ 2) :=
        hch'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm'_le n))
      exact h_from_choose hch

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 := Real.add_one_le_exp (-Real.log 2)
  rw [Real.exp_neg, Real.exp_log (by positivity)] at h1
  linarith

private theorem log_ratio_ge (k : ℕ) (hk : 1 ≤ k) :
    (1 / ((k : ℝ) + 1)) ≤ Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have h1 := Real.add_one_le_exp (-Real.log (((k : ℝ) + 1) / (k : ℝ)))
  rw [Real.exp_neg, Real.exp_log (div_pos hk1_pos hk_pos), inv_div] at h1
  have h2 : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
    field_simp
    ring
  linarith

private theorem thirteen_twelfths_le_log_four : (13 / 12 : ℝ) ≤ Real.log 4 := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have h3 := log_ratio_ge 2 (by omega)
  have h4 := log_ratio_ge 3 (by omega)
  norm_num at h3 h4
  have hsum : Real.log 2 + Real.log (3 / 2) + Real.log (4 / 3) = Real.log 4 := by
    rw [← Real.log_mul (by positivity) (by positivity),
      ← Real.log_mul (by positivity) (by positivity)]
    norm_num
  linarith

private theorem one_thirteenth_le_log_log_four :
    (1 / 13 : ℝ) ≤ Real.log (Real.log 4) := by
  have h4 : (13 / 12 : ℝ) ≤ Real.log 4 := thirteen_twelfths_le_log_four
  have h12 := log_ratio_ge 12 (by omega)
  norm_num at h12
  have hmono : Real.log (13 / 12) ≤ Real.log (Real.log 4) :=
    Real.log_le_log (by positivity) h4
  linarith

private theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.log_exp 1]
  exact Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num))

private theorem log_log_pos_of_three_le {K : ℕ} (hK : 3 ≤ K) :
    0 < Real.log (Real.log K) := by
  have hK3 : (3 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have h1 : (1 : ℝ) < Real.log K := one_lt_log_three.trans_le (Real.log_le_log (by positivity) hK3)
  exact Real.log_pos h1

/-- Concrete logarithmic upper bound $\log K \le 21 \sqrt{n \log m \log n}$ for any
$3$-restricted MVF $(u, v)$ in $\mathbb{Z}_m^n$ with $m \ge 2$ and $n \ge 4$
(`main.tex` lines 199–215). -/
theorem log_card_le_of_isRestrictedMVF_three {K n m : ℕ}
    {u v : Fin K → Fin n → ZMod m} (hm : 2 ≤ m) (hn : 4 ≤ n)
    (hMVF : IsRestrictedMVF 3 u v) :
    Real.log K ≤ 21 * Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := one_half_le_log_two
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr (by omega)
  have hlogm_ge : (1 / 2 : ℝ) ≤ Real.log m :=
    hlog2.trans (Real.log_le_log (by positivity) hm_real)
  have hlogn_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    hlog2.trans (Real.log_le_log (by positivity) hn_real)
  have hlogn_pos : 0 < Real.log n := by linarith
  have hlogm_pos : 0 < Real.log m := by linarith
  have hlogn_le_n : Real.log n ≤ n := Real.log_le_self (by positivity)
  let t : ℝ := Real.sqrt ((n : ℝ) * Real.log m / Real.log n)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = (n : ℝ) * Real.log m / Real.log n :=
    Real.sq_sqrt (by positivity)
  have ht_mul_logn : t ^ 2 * Real.log n = (n : ℝ) * Real.log m :=
    by rw [ht_sq, div_mul_cancel₀ _ (ne_of_gt hlogn_pos)]
  have ht_ge_half : (1 / 2 : ℝ) ≤ t := by
    have h1 : (1 / 2 : ℝ) ^ 2 ≤ (n : ℝ) * Real.log m / Real.log n := by
      rw [le_div_iff₀ hlogn_pos]
      have : (1 / 2 : ℝ) ^ 2 * Real.log n ≤ 1 * (n : ℝ) * (1 / 2) := by nlinarith
      nlinarith
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  let s : ℕ := max 2 ⌈t⌉₊
  have hs2 : 2 ≤ s := le_max_left 2 ⌈t⌉₊
  have hs_pos : (0 : ℝ) < s := by positivity
  have ht_le_s : t ≤ s :=
    (Nat.le_ceil t).trans (by exact_mod_cast le_max_right 2 ⌈t⌉₊)
  have hs_le_5t : (s : ℝ) ≤ 5 * t := by
    have hceil : (⌈t⌉₊ : ℝ) ≤ t + 1 := le_of_lt (Nat.ceil_lt_add_one (by positivity))
    have hmax : (s : ℝ) = max (2 : ℝ) (⌈t⌉₊ : ℝ) := by simp [s]
    rw [hmax]
    refine max_le (by linarith) (by linarith)
  by_cases hK0 : K = 0
  · subst hK0
    simp only [Nat.cast_zero, Real.log_zero]
    positivity
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
    have hpow_nat : K ^ s ≤ m ^ n * n ^ (4 * s ^ 2) :=
      pow_card_le_of_isRestrictedMVF_three hm hn hs2 hMVF
    have hpow_real : ((K : ℝ) ^ s) ≤ (m : ℝ) ^ n * (n : ℝ) ^ (4 * s ^ 2) := by
      exact_mod_cast hpow_nat
    have hlog_ineq : (s : ℝ) * Real.log K ≤
        (n : ℝ) * Real.log m + 4 * (s : ℝ) ^ 2 * Real.log n := by
      have h1 := Real.log_le_log (by positivity) hpow_real
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow] at h1
      push_cast at h1
      linarith
    have hterm1 : (n : ℝ) * Real.log m ≤ (s : ℝ) * (t * Real.log n) := by
      calc (n : ℝ) * Real.log m = t ^ 2 * Real.log n := ht_mul_logn.symm
        _ = t * (t * Real.log n) := by ring
        _ ≤ (s : ℝ) * (t * Real.log n) :=
          mul_le_mul_of_nonneg_right ht_le_s (mul_nonneg ht_nonneg (le_of_lt hlogn_pos))
    have hterm2 : 4 * (s : ℝ) ^ 2 * Real.log n ≤ 20 * (s : ℝ) * (t * Real.log n) := by
      calc 4 * (s : ℝ) ^ 2 * Real.log n
          = (4 * (s : ℝ) * Real.log n) * (s : ℝ) := by ring
        _ ≤ (4 * (s : ℝ) * Real.log n) * (5 * t) :=
          mul_le_mul_of_nonneg_left hs_le_5t (by positivity)
        _ = 20 * (s : ℝ) * (t * Real.log n) := by ring
    have hcomb : (s : ℝ) * Real.log K ≤ (s : ℝ) * (21 * (t * Real.log n)) := by
      linarith
    have hlogK_le : Real.log K ≤ 21 * (t * Real.log n) :=
      le_of_mul_le_mul_left hcomb hs_pos
    have ht_logn_eq : t * Real.log n = Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
      have hnonneg : 0 ≤ t * Real.log n := mul_nonneg ht_nonneg (le_of_lt hlogn_pos)
      rw [← Real.sqrt_sq hnonneg]
      congr 1
      calc (t * Real.log n) ^ 2 = (t ^ 2 * Real.log n) * Real.log n := by ring
        _ = (n : ℝ) * Real.log m * Real.log n := by rw [ht_mul_logn]
    linarith

/-- **Theorem 3 (`thm:mvf-upper`, `intro.tex` lines 79–85)**: For every $n \ge 2$ and every
integer $m$ satisfying $2 \le m \le \sqrt{n}$,
$$\mathrm{MV}(m, n, 3) \le 2^{O(\sqrt{n \log m \log n})}.$$ -/
theorem mvf_three_restricted_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ), 2 ≤ n → 2 ≤ m → (m : ℝ) ≤ Real.sqrt n →
      (maxRestrictedMVFSize m n 3 : ℝ) ≤
        (2 : ℝ) ^ (C * Real.sqrt ((n : ℝ) * Real.log m * Real.log n)) := by
  refine ⟨21 / Real.log 2, by positivity, ?_⟩
  intro m n _ hm hmsqrt
  have hn4 : 4 ≤ n := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have h1 : (2 : ℝ) ≤ Real.sqrt n := hm_real.trans hmsqrt
    have h2 : (2 : ℝ) ^ 2 ≤ (Real.sqrt n) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    exact Nat.ofNat_le_cast.mp (by linarith : (4 : ℝ) ≤ (n : ℝ))
  have hK_bound : maxRestrictedMVFSize m n 3 ≤
      ⌊(2 : ℝ) ^ ((21 / Real.log 2) *
        Real.sqrt ((n : ℝ) * Real.log m * Real.log n))⌋₊ := by
    refine InformationTheory.maxRestrictedMVFSize_le_of_forall fun K u v hMVF ↦ ?_
    refine Nat.le_floor ?_
    by_cases hK0 : K = 0
    · subst hK0
      simp only [Nat.cast_zero]
      positivity
    · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK0)
      have hlog := log_card_le_of_isRestrictedMVF_three hm hn4 hMVF
      have hlog2_pos : 0 < Real.log 2 := by
        have := one_half_le_log_two
        linarith
      rw [← Real.exp_log hK_pos, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2)]
      refine Real.exp_le_exp.mpr ?_
      have : Real.log 2 * ((21 / Real.log 2) *
          Real.sqrt ((n : ℝ) * Real.log m * Real.log n)) =
          21 * Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hlog2_pos)]
      linarith
  exact (Nat.cast_le.mpr hK_bound).trans (Nat.floor_le (by positivity))

/-- **Theorem 3, constant-$m$ specialization (`thm:mvf-upper`, `intro.tex` lines 86–91)**:
For every constant integer $m \ge 2$, there exists $C_m > 0$ such that for all $n \ge 2$ with
$m \le \sqrt{n}$,
$$\mathrm{MV}(m, n, 3) \le 2^{C_m \sqrt{n \log n}}.$$ -/
theorem mvf_three_restricted_upper_bound_const (m : ℕ) (hm : 2 ≤ m) :
    ∃ C_m : ℝ, 0 < C_m ∧ ∀ (n : ℕ), 2 ≤ n → (m : ℝ) ≤ Real.sqrt n →
      (maxRestrictedMVFSize m n 3 : ℝ) ≤
        (2 : ℝ) ^ (C_m * Real.sqrt ((n : ℝ) * Real.log n)) := by
  rcases mvf_three_restricted_upper_bound with ⟨C, hC_pos, hC⟩
  have hlogm_pos : 0 < Real.log m := by
    have hm_real : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
    have h1 := one_half_le_log_two.trans (Real.log_le_log (by positivity) hm_real)
    linarith
  refine ⟨C * Real.sqrt (Real.log m), by positivity, ?_⟩
  intro n hn hmsqrt
  have h1 := hC m n hn hm hmsqrt
  have hsqrt_eq : C * Real.sqrt (Real.log m) * Real.sqrt ((n : ℝ) * Real.log n) =
      C * Real.sqrt ((n : ℝ) * Real.log m * Real.log n) := by
    rw [mul_assoc, ← Real.sqrt_mul (le_of_lt hlogm_pos)]
    congr 2
    ring
  rwa [hsqrt_eq]

end Papers.arxiv_2608_27859

/- ===== bridges + solution ===== -/
theorem platform_iff_dm {m n K : ℕ} {U V : Fin K → Fin n → ZMod m} :
    (MatchVec3.IsMVFamily U V ∧ MatchVec3.IsRestricted 3 U V) ↔
    InformationTheory.IsRestrictedMVF 3 U V := by
  constructor
  · rintro ⟨hFam, hcard⟩
    -- S = image \ {0}
    set T := Finset.univ.image (fun p : Fin K × Fin K => U p.1 ⬝ᵥ V p.2) with hT
    refine (InformationTheory.isRestrictedMVF_iff 3 U V).mpr ⟨T.erase 0, ?_, ?_, ?_, ?_⟩
    · have hcard' : T.card ≤ 3 := hcard
      by_cases hK : K = 0
      · subst hK
        simp [T]
      · have h0mem : (0 : ZMod m) ∈ T := by
          refine Finset.mem_image.mpr ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, Finset.mem_univ _, ?_⟩
          simp [hFam.1 ⟨0, by omega⟩]
        have herase := Finset.card_erase_of_mem h0mem
        omega
    · -- 0 ∉ erase
      exact Finset.notMem_erase 0 T
    · intro i
      exact hFam.1 i
    · intro i j hij
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · exact hFam.2 i j hij
      · refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  · intro h
    rcases (InformationTheory.isRestrictedMVF_iff 3 U V).mp h with ⟨S, hScard, hS⟩
    refine ⟨⟨fun i => hS.2.1 i, fun i j hij => hS.dotProduct_ne_zero_of_ne hij⟩, ?_⟩
    -- image ⊆ insert 0 S, card ≤ |S|+1 ≤ 3
    have hsub : Finset.univ.image (fun p : Fin K × Fin K => U p.1 ⬝ᵥ V p.2) ⊆ insert 0 S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨⟨i, j⟩, _, rfl⟩
      by_cases hij : i = j
      · subst hij
        simp [hS.2.1 i]
      · simp [hS.dotProduct_mem_of_ne hij]
    calc (Finset.univ.image fun p : Fin K × Fin K => U p.1 ⬝ᵥ V p.2).card
        ≤ (insert 0 S).card := Finset.card_le_card hsub
      _ ≤ S.card + 1 := Finset.card_insert_le 0 S
      _ ≤ 3 := hScard

theorem MV_eq (m n : ℕ) : MatchVec3.MV m n 3 = Papers.arxiv_2608_27859.maxRestrictedMVFSize m n 3 := by
  unfold MatchVec3.MV Papers.arxiv_2608_27859.maxRestrictedMVFSize
  congr 1
  ext K
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨U, V, h⟩
    exact ⟨U, V, platform_iff_dm.mp h⟩
  · rintro ⟨U, V, h⟩
    exact ⟨U, V, platform_iff_dm.mpr h⟩

theorem small_bound (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : 2 ≤ n) (hsmall : n < m ^ 2) :
    (MatchVec3.MV m n 3 : ℝ) ≤ (m : ℝ) ^ (m ^ 2) := by
  have hmpos : NeZero m := ⟨by omega⟩
  have h1 : MatchVec3.MV m n 3 ≤ m ^ n := by
    rw [MV_eq]
    exact InformationTheory.maxRestrictedMVFSize_le_pow m n 3
  have h2 : m ^ n ≤ m ^ (m ^ 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : (MatchVec3.MV m n 3 : ℝ) ≤ ((m ^ (m ^ 2) : ℕ) : ℝ) := by exact_mod_cast h1.trans h2
  simpa using h3

theorem matchvec3_proof : ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (MatchVec3.MV m n 3 : ℝ) ≤ Real.exp (C * Real.sqrt ((n : ℝ) * Real.log n)) := by
  intro m hm
  rcases Papers.arxiv_2608_27859.mvf_three_restricted_upper_bound_const m hm with ⟨C₀, hC₀pos, hC₀⟩
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hmreal : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogm : (0 : ℝ) < Real.log m := by
    have h1 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
    exact lt_of_lt_of_le h1 (Real.log_le_log (by norm_num) hmreal)
  have hsqrt2 : (0 : ℝ) < Real.sqrt ((2 : ℝ) * Real.log 2) := by
    apply Real.sqrt_pos.mpr
    exact mul_pos (by norm_num) hlog2
  refine ⟨max (C₀ * Real.log 2) (((m : ℝ) ^ 2 * Real.log m) / Real.sqrt (2 * Real.log 2) + 1), ?_, ?_⟩
  · refine lt_of_lt_of_le (mul_pos hC₀pos hlog2) (le_max_left _ _)
  · intro n hn
    have hC1 : C₀ * Real.log 2 ≤ max (C₀ * Real.log 2) (((m : ℝ) ^ 2 * Real.log m) / Real.sqrt (2 * Real.log 2) + 1) := le_max_left _ _
    have hC2 : ((m : ℝ) ^ 2 * Real.log m) / Real.sqrt (2 * Real.log 2) + 1 ≤ max (C₀ * Real.log 2) (((m : ℝ) ^ 2 * Real.log m) / Real.sqrt (2 * Real.log 2) + 1) := le_max_right _ _
    set C := max (C₀ * Real.log 2) (((m : ℝ) ^ 2 * Real.log m) / Real.sqrt (2 * Real.log 2) + 1) with hCdef
    have hC1' : C₀ * Real.log 2 ≤ C := hC1
    have hC2' : ((m : ℝ) ^ 2 * Real.log m) / Real.sqrt (2 * Real.log 2) + 1 ≤ C := hC2
    have hnreal : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlogn_pos : (0 : ℝ) < Real.log n :=
      lt_of_lt_of_le (Real.log_pos (show (1 : ℝ) < 2 by norm_num)) (Real.log_le_log (by norm_num) hnreal)
    have hsqrt_mono : Real.sqrt (2 * Real.log 2) ≤ Real.sqrt ((n : ℝ) * Real.log n) := by
      apply Real.sqrt_le_sqrt
      have hlog2le : Real.log 2 ≤ Real.log n :=
        Real.log_le_log (by norm_num) hnreal
      exact mul_le_mul hnreal hlog2le (le_of_lt hlog2) (by positivity)
    have hMV := MV_eq m n
    by_cases hbig : (m : ℝ) ≤ Real.sqrt n
    · -- large n: use candidate bound, base 2 -> e
      rw [hMV]
      have hbound := hC₀ n hn hbig
      have h2pow : (2 : ℝ) ^ (C₀ * Real.sqrt ((n : ℝ) * Real.log n)) =
          Real.exp (C₀ * Real.log 2 * Real.sqrt ((n : ℝ) * Real.log n)) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
        congr 1
        ring
      refine hbound.trans ?_
      rw [h2pow]
      apply Real.exp_le_exp.mpr
      have hsqrt_nonneg : (0:ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log n) := Real.sqrt_nonneg _
      exact mul_le_mul_of_nonneg_right hC1' hsqrt_nonneg
    · -- small n: n < m^2, absorb
      push_neg at hbig
      have hnsq : n < m ^ 2 := by
        by_contra hcon
        push_neg at hcon
        have h1 : (m : ℝ) ≤ Real.sqrt n := by
          rw [Real.le_sqrt (by positivity) (by positivity)]
          have h2 : ((m : ℝ)) ^ 2 ≤ (n : ℝ) := by
            have : m ^ 2 ≤ n := hcon
            have hcast : ((m ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
            simpa using hcast
          exact h2
        exact absurd h1 (not_le.mpr hbig)
      have hsmall := small_bound m hm n hn hnsq
      calc (MatchVec3.MV m n 3 : ℝ)
          ≤ (m : ℝ) ^ (m ^ 2) := hsmall
        _ = Real.exp (((m : ℝ) ^ 2) * Real.log m) := by
            have hmpos' : (0:ℝ) < (m : ℝ) := by positivity
            have h1 : ((m : ℝ) ^ 2) * Real.log (m : ℝ) = Real.log ((m : ℝ) ^ (m ^ 2)) := by
              rw [Real.log_pow]
              push_cast
              ring
            rw [h1, Real.exp_log (by positivity)]
        _ ≤ Real.exp (C * Real.sqrt ((n : ℝ) * Real.log n)) := by
            apply Real.exp_le_exp.mpr
            have hCge : ((m : ℝ) ^ 2 * Real.log m) / Real.sqrt (2 * Real.log 2) ≤ C :=
              le_trans (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) hC2'
            have hstep : (m : ℝ) ^ 2 * Real.log m ≤ C * Real.sqrt (2 * Real.log 2) := by
              have hpos : (0:ℝ) < Real.sqrt (2 * Real.log 2) := hsqrt2
              rw [div_le_iff₀ hpos] at hCge
              linarith [hCge]
            exact hstep.trans (mul_le_mul_of_nonneg_left hsqrt_mono ((mul_pos hC₀pos hlog2).le.trans hC1'))

theorem solution : ∀ m : ℕ, 2 ≤ m → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    (MatchVec3.MV m n 3 : ℝ) ≤ Real.exp (C * Real.sqrt (↑n * Real.log ↑n)) :=
  matchvec3_proof

