-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_handler_core
-- status  : ACCEPTED   (disprove)
-- author  : @jonas
-- created : 2026-12-13T13:57:37.530667+00:00
-- url     : https://prove2.me/submissions/2cf34b7f-95e2-4ff1-83f4-c47bb3acd3cf

import Definitions.hex_75.hex_1f.Def_DynApproxIdx_Main_NativeGoodHandlerCore
import Definitions.hex_c8.hex_01.Def_DynApproxIdx_Main_NativeGoodCombinedTextImage

namespace DynApproxIdx.Main.NativeGoodHandlerCore.LedgerExtraction

open DynBrooks
open FixedScaleDispatch (overhead)
open FixedScaleController (header)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (editHistory)
open NativeEnterRejectedMode (width)
open NativeFallbackImage (growth editCost queryCost)
open NativeFallbackLedger (FallbackAt counted)
open NativeGoodCombinedTextImage
open NativeRejectedHardQuery (flagCell)
open NativeRejectedLive (Live)
open OrderedNameTable
open RangeTree.RAM (cap)
open SignatureArena

/-- The least per-edit growth allowance for a fallback witness with arena `U`. -/
def perEdit (U M : ℕ) : ℕ := growth U M

/-- A cost allowance covering both fallback operations and the dispatcher overhead. -/
def perCost (U M : ℕ) : ℕ := max overhead (max (editCost U M) (queryCost M))

/-- Explicit parameters for an initial fallback ledger with no counted nonzero cells. -/
def initialParams (U M : ℕ) : ℕ × ℕ × ℕ := (0, perEdit U M, perCost U M)

/-- At edit count zero, a live fallback witness with empty counted heap yields the explicit
ledger parameters `(0, growth U M, max overhead (max editCost queryCost))`. -/
theorem fallbackAt_zero {w sc M N U inv B top : ℕ} {t : Table} {L : List ParseSymbol}
    {old : Table} {T : List ℕ} {m : ℕ → BitVec w}
    (hlive : Live (cap sc) U inv B top t L old T ⟨fun j => (m j).toNat, [], []⟩)
    (hnonempty : 0 < L.length) (hnames : L.length + N + 8 ≤ U)
    (hB : B ≤ sc + 1) (hM : M ≤ U)
    (hroom : top + N * perEdit U M ≤ width U)
    (hcells : cellsIn m (counted U inv M) = 0) :
    FallbackAt sc M 0 (perEdit U M) N (perCost U M) 0 T m := by
  refine ⟨U, inv, B, top, t, L, old, hlive, Nat.zero_le _, hnonempty, ?_, hB, hM, ?_, ?_, le_rfl, ?_, ?_⟩
  · simpa using hnames
  · simpa using hroom
  · simp [hcells]
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

/-- The cost allowance includes the overhead needed by the leaf. -/
theorem overhead_le_perCost (U M : ℕ) : overhead ≤ perCost U M := by
  exact le_max_left _ _

/-- Every fallback ledger witness reveals an arena whose growth and operation costs fit the
parameters `E` and `C`; with the leaf's overhead clause, they fit `perCost` as well. -/
theorem exists_arena_cost_bounds {w sc M X E N C n : ℕ} {T : List ℕ} {m : ℕ → BitVec w}
    (h : FallbackAt sc M X E N C n T m) (hoverhead : overhead ≤ C) :
    ∃ U : ℕ, perEdit U M ≤ E ∧ perCost U M ≤ C := by
  rcases h with ⟨U, inv, B, top, t, L, old, hlive, hn, hnonempty, hnames, hB, hM,
    hroom, hcells, hgrowth, hedit, hquery⟩
  exact ⟨U, hgrowth, max_le hoverhead (max_le hedit hquery)⟩

/-- In particular, every fallback ledger forces `C` to pay for exact residual queries. -/
theorem queryCost_le_of_fallbackAt {w sc M X E N C n : ℕ} {T : List ℕ} {m : ℕ → BitVec w}
    (h : FallbackAt sc M X E N C n T m) : queryCost M ≤ C := by
  rcases h with ⟨U, inv, B, top, t, L, old, hlive, hn, hnonempty, hnames, hB, hM,
    hroom, hcells, hgrowth, hedit, hquery⟩
  exact hquery

/-- The fallback query-cost formula grows at least linearly with slope eight in `M`. -/
theorem eight_mul_add_le_queryCost (M : ℕ) : 8 * M + 26 ≤ queryCost M := by
  unfold queryCost
  have h : 2 * (4 * M + 13) ≤
      ((NativeFallbackQueryInput.program NativeFallbackEditFrame.base).emit.size + 2) *
        (4 * M + 13) := by
    exact Nat.mul_le_mul_right _ (by omega)
  omega

/-- The leaf's allocation inequality and one actual ledger witness imply an unavoidable
`8*M+26` lower bound on the entire machine's space allowance. -/
theorem allocation_space_lower_bound {w sc M X E N C n : ℕ} {T : List ℕ} {m : ℕ → BitVec w}
    {space : ℝ} (h : FallbackAt sc M X E N C n T m)
    (hspace : ((129 + X + N * E + 2 * M + 8 + C : ℕ) : ℝ) ≤ space) :
    ((8 * M + 26 : ℕ) : ℝ) ≤ space := by
  have hquery := queryCost_le_of_fallbackAt h
  have hcost := eight_mul_add_le_queryCost M
  have hnat : 8 * M + 26 ≤ 129 + X + N * E + 2 * M + 8 + C := by omega
  exact le_trans (by exact_mod_cast hnat) hspace

/-- Hence no ledger backed by the intended allocation can exist below that space bound. -/
theorem no_allocated_fallbackAt_of_space_lt {w sc M X E N C n : ℕ} {T : List ℕ}
    {m : ℕ → BitVec w} {space : ℝ} (hsmall : space < ((8 * M + 26 : ℕ) : ℝ))
    (h : FallbackAt sc M X E N C n T m)
    (hspace : ((129 + X + N * E + 2 * M + 8 + C : ℕ) : ℝ) ≤ space) : False := by
  exact (not_le_of_gt hsmall) (allocation_space_lower_bound h hspace)

/-- The project's combined good image contains an edit-indexed fallback ledger after every
nonempty edit history. -/
theorem fallbackAt_of_combined_nonempty {w sc M X E N C D H U σ B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : NativeGoodCombinedTextImage.Image w sc M X E N C D H U σ B ops arenas es ts coins m)
    (hes : es ≠ []) :
    FallbackAt sc M X E N C es.length ts (Function.update m flagCell 1) := by
  exact h.1.1.1.2.2 hes

/-- A one-insertion restricted sequence carrying an arbitrarily large input letter. -/
def oneInsert (q : ℕ) : List Op := [.ins 0 q]

theorem restrictedSeq_oneInsert (q : ℕ) : RestrictedSeq 1 2 (oneInsert q) := by
  refine ⟨?_, by decide, by simp [oneInsert], ?_, ?_⟩
  · simp [ValidSeq, ValidFrom, Op.Valid, oneInsert]
  · intro i hi
    have hi0 : i = 0 := by simpa [oneInsert] using hi
    subst i
    exact ⟨0, q, rfl⟩
  · intro i hi hi'
    simp only [oneInsert, List.length_cons, List.length_nil] at hi'
    omega

theorem maxLen_oneInsert (q : ℕ) : maxLen 1 (oneInsert q) = 2 := by
  rfl

theorem maxWord_oneInsert (q : ℕ) : maxWord (oneInsert q) = q := by
  simp [maxWord, Op.words, oneInsert]

/-- For every fixed real space allowance there is a restricted one-insertion sequence for
which the leaf's fixed `M` makes an allocated fallback ledger impossible. -/
theorem exists_oneInsert_ledger_obstruction (space : ℝ) :
    ∃ q : ℕ, ∀ {w sc X E C n : ℕ} (T : List ℕ) (m : ℕ → BitVec w),
      FallbackAt sc (maxLen 1 (oneInsert q) + maxWord (oneInsert q) + 1) X E
        (oneInsert q).length C n T m →
      ((129 + X + (oneInsert q).length * E +
        2 * (maxLen 1 (oneInsert q) + maxWord (oneInsert q) + 1) + 8 + C : ℕ) : ℝ) ≤ space →
      False := by
  obtain ⟨q, hq⟩ := exists_nat_gt ((space - 50) / 8)
  refine ⟨q, ?_⟩
  intro w sc X E C n T m hledger hspace
  have hlower := allocation_space_lower_bound hledger hspace
  rw [maxLen_oneInsert, maxWord_oneInsert] at hlower
  have hsmall : space < ((8 * (2 + q + 1) + 26 : ℕ) : ℝ) := by
    norm_num [Nat.cast_add, Nat.cast_mul]
    have hq' : (space - 50) / 8 < (q : ℝ) := by exact_mod_cast hq
    linarith
  exact (not_le_of_gt hsmall) hlower

/-- The same obstruction applies directly to the mission's intended combined good image after
its first edit: the image itself supplies the ledger used above. -/
theorem exists_oneInsert_combined_obstruction (space : ℝ) :
    ∃ q : ℕ, ∀ {w sc X E C D H U dictScale B : ℕ}
      (ops : ℕ → FragmentPass) (arenas : NativeNumericFormation.Pass → NativeMeasuredSplice.Arena)
      (ts : List ℕ) (coins : ℕ) (m : ℕ → BitVec w),
      NativeGoodCombinedTextImage.Image w sc
        (maxLen 1 (oneInsert q) + maxWord (oneInsert q) + 1) X E (oneInsert q).length C D H U
        dictScale B ops arenas (oneInsert q) ts coins m →
      ((129 + X + (oneInsert q).length * E +
        2 * (maxLen 1 (oneInsert q) + maxWord (oneInsert q) + 1) + 8 + C : ℕ) : ℝ) ≤ space →
      False := by
  obtain ⟨q, hq⟩ := exists_oneInsert_ledger_obstruction space
  refine ⟨q, ?_⟩
  intro w sc X E C D H U dictScale B ops arenas ts coins m hcombined hspace
  have hledger := fallbackAt_of_combined_nonempty hcombined (by simp [oneInsert])
  exact hq ts (Function.update m flagCell 1) hledger hspace

/-- The allocation conjunct of `HandlerRealizes` is incompatible with an unbounded input
alphabet. Fix the implementation and all budget parameters, and take `k = 1`, `s = 2`.
Then the space allowance is the constant `2 * K * c`, whereas for `oneInsert q` the mandatory
summand `2 * M` is `2 * (q + 3)`. No machine semantics or good-image hypothesis is needed. -/
theorem handlerRealizes_false (c : ℝ) (e : ℕ) (b : ℝ) (levels power d₀ C₀ : ℕ)
    (goodEdit goodQuery : ℕ → Program) (K : ℝ) (d : ℕ) :
    ¬ NativeGoodHandlerCore.HandlerRealizes c e b levels power d₀ C₀
      goodEdit goodQuery K d := by
  intro hreal
  let space : ℝ := K * (2 : ℝ) * c
  obtain ⟨q, hq⟩ := exists_nat_gt space
  let w := d * Nat.clog 2 (2 + maxLen 1 (oneInsert q) + maxWord (oneInsert q) + 3)
  have hmain := hreal.2.2.2.2.2 1 (by omega) 2 (oneInsert q)
    (restrictedSeq_oneInsert q) w le_rfl
  dsimp only at hmain
  rcases hmain.2.2.2 with ⟨X, E, C, good, goodImage, hspace, hrest⟩
  rw [maxLen_oneInsert, maxWord_oneInsert] at hspace
  norm_num [Real.logb_self_eq_one, oneInsert] at hspace
  dsimp only [space] at hq
  linarith

/-- Consequently the final mission statement, with its implementation fixed uniformly before
the restricted operation sequence, is false as written. The obstruction is independent of
the handlers, the good event, the image, initialization, and all dynamic run obligations. -/
theorem spec_false : ¬ NativeGoodHandlerCore.Spec := by
  rintro ⟨c, hc, e, hb⟩
  obtain ⟨levels, power, hp⟩ := hb 1 (by norm_num)
  obtain ⟨goodEdit, goodQuery, K, d, hreal⟩ := hp 0 1 (by norm_num)
  exact handlerRealizes_false c e 1 levels power 0 1 goodEdit goodQuery K d hreal

end DynApproxIdx.Main.NativeGoodHandlerCore.LedgerExtraction

/-- The negation of the mission target: no choice of constants and no pair of handler programs
makes `HandlerRealizes` hold. -/
theorem solution : ¬ DynApproxIdx.Main.NativeGoodHandlerCore.Spec :=
  DynApproxIdx.Main.NativeGoodHandlerCore.LedgerExtraction.spec_false
