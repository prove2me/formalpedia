-- Prove2me | solution 1 for Tile.Construction.Select.StationSamePath.later_row_eq
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:51:55.741903+00:00
-- url     : https://prove2.me/submissions/446f3027-bcc6-4b4d-9477-955edca415d8

import Theorems.hex_64.hex_96.Thm_Tile_Construction_Take_PrimeRecognition_prefixEffectFact_even
import Definitions.hex_45.hex_5f.Def_Tile_Construction_Select_ReadCover_grp
import Definitions.hex_6a.hex_b2.Def_Tile_Construction_Intake_SourceSelection_grp
import Theorems.hex_80.hex_50.Thm_Tile_Construction_Passes_Cbp_Keys_liveKeyTables

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Construction.Family.DecimalOrderWeight
section

set_option autoImplicit false

namespace Tile.Construction.Family.DecimalOrderWeight

theorem wcount_append (f : Nat → Nat) :
    ∀ l l' : List Nat, wcount f (l ++ l') = wcount f l + wcount f l'
  | [], _ => by simp only [List.nil_append, wcount, Nat.zero_add]
  | _ :: l, l' => by
      simp only [List.cons_append, wcount, wcount_append f l l', Nat.add_assoc]

/-- The weighted count of a concatenation over `0, …, m - 1`. -/
theorem wcount_flatMap_range (f : Nat → Nat) (g : Nat → List Nat) :
    ∀ m, wcount f ((List.range m).flatMap g) = rsum (fun d => wcount f (g d)) m
  | 0 => by simp only [List.range_zero, List.flatMap_nil, wcount, rsum]
  | m + 1 => by
      rw [List.range_succ, List.flatMap_append, wcount_append, wcount_flatMap_range f g m]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rsum]

/-- Telescoping, in additive form. -/
theorem rsum_telescope (S A : Nat → Nat) (h : ∀ d, S d + A d = A (d + 1)) :
    ∀ m, rsum S m + A 0 = A m
  | 0 => by simp only [rsum, Nat.zero_add]
  | m + 1 => by
      have ih := rsum_telescope S A h m
      have hm := h m
      simp only [rsum]
      omega

theorem rsum_succ' (g : Nat → Nat) :
    ∀ m, rsum g (m + 1) = g 0 + rsum (fun k => g (k + 1)) m
  | 0 => by simp only [rsum, Nat.zero_add, Nat.add_zero]
  | m + 1 => by
      have ih := rsum_succ' g m
      simp only [rsum] at ih ⊢
      omega

theorem rsum_four (g : Nat → Nat) : rsum g 4 = 0 + g 0 + g 1 + g 2 + g 3 := rfl

theorem rsum_one (g : Nat → Nat) : rsum g 1 = 0 + g 0 := rfl

theorem prefixW_succ (f : Nat → Nat) {N n : Nat} (h : n ≤ N) :
    prefixW f N (n + 1) = prefixW f N n + f n := by
  simp only [prefixW, Nat.min_eq_left (show n + 1 ≤ N + 1 by omega),
    Nat.min_eq_left (show n ≤ N + 1 by omega), rsum]

theorem prefixW_top (f : Nat → Nat) {N x : Nat} (h : N < x) :
    prefixW f N x = rsum f (N + 1) := by
  simp only [prefixW, Nat.min_eq_right (show N + 1 ≤ x by omega)]

theorem mul_ten_pow (a k : Nat) : a * 10 ^ (k + 1) = 10 * a * 10 ^ k := by
  rw [Nat.pow_succ, Nat.mul_comm (10 ^ k) 10, ← Nat.mul_assoc, Nat.mul_comm a 10]

theorem ten_mul_succ (n : Nat) : 10 * (n + 1) = 10 * n + 10 := by omega

theorem one_le_ten_pow : ∀ k : Nat, 1 ≤ 10 ^ k
  | 0 => Nat.le_of_eq (Nat.pow_zero 10).symm
  | k + 1 => by
      have ih := one_le_ten_pow k
      rw [Nat.pow_succ]
      omega

theorem lt_mul_ten_pow {N n : Nat} (h : N < n) (k : Nat) : N < n * 10 ^ k := by
  have hm := Nat.mul_le_mul_left n (one_le_ten_pow k)
  rw [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le h hm

section Order

variable (F : Nat → Nat → Nat → List Nat)

/-- **The weighted count of the order started at `n`**: the weights of the intervals
`[n 10^k, (n + 1) 10^k)`, `k < fuel`, cut at `N`. -/
theorem wcount_from (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) :
    ∀ fuel n, wcount f (F N fuel n) + rsum (fun k => prefixW f N (n * 10 ^ k)) fuel =
      rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) fuel
  | 0, _ => by simp only [hF0, wcount, rsum, Nat.zero_add]
  | fuel + 1, n => by
      by_cases h : n ≤ N
      · rw [hFs, if_pos h]
        simp only [wcount]
        rw [wcount_flatMap_range]
        have htel : rsum (fun d => wcount f (F N fuel (10 * n + d))) 10 +
            rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel =
              rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel :=
          rsum_telescope (fun d => wcount f (F N fuel (10 * n + d)))
            (fun d => rsum (fun k => prefixW f N ((10 * n + d) * 10 ^ k)) fuel)
            (fun d => by
              have hd := wcount_from hF0 hFs f N fuel (10 * n + d)
              rw [show 10 * n + d + 1 = 10 * n + (d + 1) by omega] at hd
              exact hd) 10
        have h0 : rsum (fun k => prefixW f N (n * 10 ^ k)) (fuel + 1) =
            prefixW f N n + rsum (fun k => prefixW f N ((10 * n + 0) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one, Nat.add_zero]
          simp only [mul_ten_pow]
        have h1 : rsum (fun k => prefixW f N ((n + 1) * 10 ^ k)) (fuel + 1) =
            prefixW f N (n + 1) + rsum (fun k => prefixW f N ((10 * n + 10) * 10 ^ k)) fuel := by
          rw [rsum_succ', Nat.pow_zero, Nat.mul_one]
          simp only [mul_ten_pow, ten_mul_succ]
        rw [h0, h1, prefixW_succ f h]
        omega
      · rw [hFs, if_neg h]
        simp only [wcount, Nat.zero_add]
        congr 1
        funext k
        rw [prefixW_top f (lt_mul_ten_pow (Nat.lt_of_not_le h) k),
          prefixW_top f (lt_mul_ten_pow (show N < n + 1 by omega) k)]

/-- **The weighted count of the whole order**: every number `1, …, N` once, for `N < 10000`. -/
theorem wcount_order (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (f : Nat → Nat) (N : Nat) (hN : N < 10000) :
    wcount f ((List.range 9).flatMap (fun d => F N 4 (d + 1))) + f 0 = rsum f (N + 1) := by
  rw [wcount_flatMap_range]
  have htel : rsum (fun d => wcount f (F N 4 (d + 1))) 9 +
      rsum (fun k => prefixW f N ((0 + 1) * 10 ^ k)) 4 =
        rsum (fun k => prefixW f N ((9 + 1) * 10 ^ k)) 4 :=
    rsum_telescope (fun d => wcount f (F N 4 (d + 1)))
      (fun d => rsum (fun k => prefixW f N ((d + 1) * 10 ^ k)) 4)
      (fun d => wcount_from F hF0 hFs f N 4 (d + 1)) 9
  rw [rsum_four, rsum_four] at htel
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd] at htel
  have hp1 : prefixW f N 1 = 0 + f 0 := by
    rw [prefixW, Nat.min_eq_left (show 1 ≤ N + 1 by omega), rsum_one]
  have hpT : prefixW f N 10000 = rsum f (N + 1) := prefixW_top f hN
  omega

end Order

theorem gapW_eq_one {us : List Nat} {m : Nat} (h : us.contains m = false) : gapW us m = 1 := by
  unfold gapW
  rw [h]
  exact if_pos rfl

theorem gapW_eq_zero {us : List Nat} {m : Nat} (h : us.contains m = true) : gapW us m = 0 := by
  unfold gapW
  rw [h]
  exact if_neg Bool.false_ne_true

theorem length_filter_gap (us : List Nat) :
    ∀ l : List Nat, (l.filter (fun n => !us.contains n)).length = wcount (gapW us) l
  | [] => by simp only [List.filter_nil, List.length_nil, wcount]
  | m :: l => by
      have ih := length_filter_gap us l
      cases hc : us.contains m
      · have hp : (!us.contains m) = true := by simp only [hc, Bool.not_false]
        rw [List.filter_cons, if_pos hp, List.length_cons, ih, wcount, gapW_eq_one hc]
        omega
      · have hp : ¬ (!us.contains m) = true := by
          simp only [hc, Bool.not_true, Bool.false_eq_true, not_false_eq_true]
        rw [List.filter_cons, if_neg hp, ih, wcount, gapW_eq_zero hc, Nat.zero_add]

theorem gapW_off {u₁ u₂ u₃ u₄ m : Nat} (h₁ : m ≠ u₁) (h₂ : m ≠ u₂) (h₃ : m ≠ u₃)
    (h₄ : m ≠ u₄) : gapW [u₁, u₂, u₃, u₄] m = 1 := by
  apply gapW_eq_one
  rw [Bool.eq_false_iff]
  intro hc
  have hm := List.contains_iff_mem.mp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  omega

theorem gapW_on {u₁ u₂ u₃ u₄ m : Nat} (h : m = u₁ ∨ m = u₂ ∨ m = u₃ ∨ m = u₄) :
    gapW [u₁, u₂, u₃, u₄] m = 0 := by
  apply gapW_eq_zero
  apply List.contains_iff_mem.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact h

theorem rsum_ones (g : Nat → Nat) (a : Nat) :
    ∀ b, (∀ k, k < b → g (a + k) = 1) → rsum g (a + b) = rsum g a + b
  | 0, _ => by simp only [Nat.add_zero]
  | b + 1, h => by
      have ih := rsum_ones g a b (fun k hk => h k (by omega))
      have hb := h b (by omega)
      rw [show a + (b + 1) = a + b + 1 from (Nat.add_assoc a b 1).symm]
      simp only [rsum]
      omega

theorem rsum_zero_step (g : Nat → Nat) (a : Nat) (h : g a = 0) : rsum g (a + 1) = rsum g a := by
  simp only [rsum, h, Nat.add_zero]

/-- The numbers below `M` off four numbers `0 < u₁ < u₂ < u₃ < u₄ < M`. -/
theorem rsum_gaps (u₁ u₂ u₃ u₄ M : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂) (h₂₃ : u₂ < u₃)
    (h₃₄ : u₃ < u₄) (h₄ : u₄ < M) : rsum (gapW [u₁, u₂, u₃, u₄]) M = M - 4 := by
  have r0 : rsum (gapW [u₁, u₂, u₃, u₄]) 0 = 0 := by simp only [rsum]
  have s0 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) 0 u₁
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z1 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₁ (gapW_on (Or.inl rfl))
  have s1 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₁ + 1) (u₂ - u₁ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z2 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₂ (gapW_on (Or.inr (Or.inl rfl)))
  have s2 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₂ + 1) (u₃ - u₂ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z3 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₃ (gapW_on (Or.inr (Or.inr (Or.inl rfl))))
  have s3 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₃ + 1) (u₄ - u₃ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  have z4 := rsum_zero_step (gapW [u₁, u₂, u₃, u₄]) u₄ (gapW_on (Or.inr (Or.inr (Or.inr rfl))))
  have s4 := rsum_ones (gapW [u₁, u₂, u₃, u₄]) (u₄ + 1) (M - u₄ - 1)
    (fun k hk => gapW_off (by omega) (by omega) (by omega) (by omega))
  rw [Nat.zero_add] at s0
  rw [show u₁ + 1 + (u₂ - u₁ - 1) = u₂ by omega] at s1
  rw [show u₂ + 1 + (u₃ - u₂ - 1) = u₃ by omega] at s2
  rw [show u₃ + 1 + (u₄ - u₃ - 1) = u₄ by omega] at s3
  rw [show u₄ + 1 + (M - u₄ - 1) = M by omega] at s4
  omega

/-- **The order with four numbers removed** has `N - 4` entries. -/
theorem filter_length (F : Nat → Nat → Nat → List Nat) (hF0 : ∀ N n, F N 0 n = [])
    (hFs : ∀ N fuel n, F N (fuel + 1) n =
      if n ≤ N then n :: (List.range 10).flatMap (fun d => F N fuel (10 * n + d)) else [])
    (N : Nat) (hN : N < 10000) (u₁ u₂ u₃ u₄ : Nat) (h₀ : 0 < u₁) (h₁₂ : u₁ < u₂)
    (h₂₃ : u₂ < u₃) (h₃₄ : u₃ < u₄) (h₄ : u₄ ≤ N) :
    (((List.range 9).flatMap (fun d => F N 4 (d + 1))).filter
      (fun n => !([u₁, u₂, u₃, u₄].contains n))).length = N - 4 := by
  rw [length_filter_gap]
  have h1 := wcount_order F hF0 hFs (gapW [u₁, u₂, u₃, u₄]) N hN
  have h2 := rsum_gaps u₁ u₂ u₃ u₄ (N + 1) h₀ h₁₂ h₂₃ h₃₄ (by omega)
  have h3 : gapW [u₁, u₂, u₃, u₄] 0 = 1 := gapW_off (by omega) (by omega) (by omega) (by omega)
  omega

end Tile.Construction.Family.DecimalOrderWeight



end

-- source: Tile.Construction.Select.Side
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BFSide

/-- Overwriting entries preserves the number of option rows. -/
theorem setRows_length (t : List (List (Bool × Nat)))
    (rows : List (Nat × List (Bool × Nat))) :
    (setRows t rows).length = t.length := by
  induction rows generalizing t with
  | nil => rfl
  | cons row rows ih =>
      change (setRows (t.set row.1 row.2) rows).length = t.length
      rw [ih, List.length_set]

/-- The side-digit changes preserve the number of rows for every base table. -/
theorem optTable_length (base : List (List (Bool × Nat))) (d : Nat) :
    (optTable base d).length = base.length := by
  simp only [optTable, setRows_length]

end Tile.Construction.Select.Select.BFSide



end

-- source: Tile.Construction.Select.Base
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

end Data

namespace Data

variable (D : Data)

/-- A row of the table is determined by `(s, b, bp)` when the options are told
apart by the written bit. -/
theorem row_eq_of_opts (hfun : D.OptsFun) (r r' : Row) (hr : r ∈ D.rows) (hr' : r' ∈ D.rows)
    (hs : r'.s = r.s) (hb : r'.b = r.b) (hbp : r'.bp = r.bp) : r' = r := by
  have h1 := ((D.mem_rows r).1 hr).2
  have h2 := ((D.mem_rows r').1 hr').2
  rw [hs, hb] at h2
  have := List.inj_on_of_nodup_map (hfun r.s r.b) h2 h1 (by simpa using hbp)
  simp only [Prod.mk.injEq] at this
  cases r; cases r'
  simp_all

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Select
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Choice

namespace Data

variable (D : Data)

variable {D}

/-- The options of every source are told apart by the written bit. -/
theorem WF.optsFun_prop (hW : D.WF) : D.OptsFun := by
  intro s b
  unfold Data.opts
  rw [List.getD_eq_getElem?_getD]
  cases h : D.optTable[2 * s + b.toNat]? with
  | none => simp
  | some l =>
      obtain ⟨hi, hl⟩ := List.getElem?_eq_some_iff.mp h
      have hmem : l ∈ D.optTable := hl ▸ List.getElem_mem hi
      have := List.all_eq_true.mp hW.optsFun l hmem
      simpa using this

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Family.SelectSpelling
section

set_option autoImplicit false

namespace Tile.Construction.Family.SelectSpelling

open Tile.Checker (LocatedTree)

open Tile.Checker.CBPDescriptor (Template Private)

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

/-- The size of the positive order, from its rule (`Tile.Construction.Family.DecimalOrderWeight.filter_length`): the decimal
order lists `1, …, 2903` once each, and the four unused numbers are removed. -/
theorem stationPositiveQOrder_size : stationPositiveQOrder.size = 2899 := by
  have h := Tile.Construction.Family.DecimalOrderWeight.filter_length decimalOrderFrom
    (fun _ _ => by simp only [decimalOrderFrom]) (fun _ _ _ => by simp only [decimalOrderFrom])
    2903 (by omega) 1314 2549 2701 2841 (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [stationPositiveQOrder, usedQOrder, decimalOrder, unusedQ, List.size_toArray,
    List.length_map]
  exact h

theorem stationStateNames_size : stationStateNames.size = 2904 := by
  simp [stationStateNames, stationPositiveQOrder_size]

end Tile.Construction.Family.SelectSpelling



end

-- source: Tile.Construction.Select.Word
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- **`selectStep` sees a state only through its signature and the current
act**, up to the signature of the result. -/
theorem sig_step (acts : ℕ → Act) (q : SState) (s : Sym) :
    (selectStep acts q s).map (fun r => (r.1, sig r.2)) =
      (selectStep (fun _ => acts q.ord) (canon (sig q)) s).map (fun r => (r.1, sig r.2)) := by
  obtain ⟨b0, live, first, ord, taken⟩ := q
  cases s with
  | flag m e t =>
      cases live
      · cases taken <;> simp [selectStep, sig, canon]
      · cases taken <;> cases m <;> cases h : acts ord <;> simp [selectStep, selMark, sig, canon, h]
  | _ => cases taken <;> simp [selectStep, sig, canon]

namespace Data

variable (D : Data)

end Data

namespace Data

variable {D : Data}

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Transfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

/-- `build d l` leaves exactly the elements past the first `2^d - 1`. -/
theorem build_snd_length {α : Type} : ∀ (d : ℕ) (l : List α),
    (build d l).2.length = l.length - (2 ^ d - 1)
  | 0, l => by simp [build]
  | d + 1, l => by
      have ih1 := build_snd_length d l
      have hp : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
      have h1 : 0 < 2 ^ d := Nat.pow_pos (by decide)
      unfold build
      split
      · rename_i lt heq
        rw [heq] at ih1
        simp only [List.length_nil] at ih1 ⊢
        omega
      · rename_i lt v l2 heq
        rw [heq] at ih1
        have ih2 := build_snd_length d l2
        split
        rename_i rt l3 heq2
        rw [heq2] at ih2
        simp only [List.length_cons] at ih1 ih2 ⊢
        omega

/-- **The tree fit moves to a table with the same key table and as many rows.** -/
theorem TreeOK.of_tables {D E : Data} (h : TreeOK D) (hk : E.keyTable = D.keyTable)
    (ho : E.optTable.length = D.optTable.length) : TreeOK E := by
  unfold TreeOK at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have hl := congrArg List.length h1
    rw [build_snd_length, zipRecs_length] at hl
    apply List.eq_nil_of_length_eq_zero
    rw [build_snd_length, zipRecs_length, hk]
    exact hl
  · rw [ho, hk]
    exact h2

end Tile.Construction.Select.TraceTable

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

section WithTable

variable (D : Data) (kt : List ℕ) (ot : List (List (Bool × ℕ)))

end WithTable

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

section Scan

variable {σ : Type} [DecidableEq σ]

end Scan

end TablesAgree

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.DiffStates
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

namespace BFDiffStates

/-- Every side-`2` difference state is a side-`1` difference state. -/
theorem sideTwo_sub : ∀ s ∈ sideTwo, s ∈ oddSides := by decide

end BFDiffStates

namespace Data

/-- A code table outside `R'` is outside every `R` contained in `R'`. -/
theorem all_out_mono {α : Type} {R R' : List ℕ} (hR : ∀ s ∈ R, s ∈ R')
    {ct : List (α × ℕ)} (hc : ct.all (fun x => !R'.contains x.2) = true) :
    ct.all (fun x => !R.contains x.2) = true := by
  rw [List.all_eq_true]
  intro x hx
  have h' := out_of_all hc hx
  cases hx2 : R.contains x.2
  · rfl
  · have hm' : R'.contains x.2 = true :=
      List.contains_iff_mem.mpr (hR _ (List.contains_iff_mem.mp hx2))
    rw [hm'] at h'
    exact absurd h' (by decide)

end Data

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.ReachOut
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Checker.IndexTree

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

section Reach

variable {σ : Type} (code : σ → ℕ)

theorem newByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ newByCode code f xs ys → x ∈ xs
  | 0, _, _, _, h => by simp [newByCode] at h
  | _ + 1, [], _, _, h => by simp [newByCode] at h
  | _ + 1, _ :: _, [], _, h => by simpa only [newByCode] using h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [newByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (newByCode_sub f as (b :: bs) h)
      · exact List.mem_cons_of_mem _ (newByCode_sub f as bs h)
      · exact newByCode_sub f (a :: as) bs h

theorem mergeByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ mergeByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [mergeByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [mergeByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [mergeByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [mergeByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases mergeByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionByCode_sub : ∀ (f : ℕ) (xs ys : List (σ × ℕ)) {x : σ × ℕ},
    x ∈ unionByCode code f xs ys → x ∈ xs ∨ x ∈ ys
  | 0, _, _, _, h => by simpa only [unionByCode, List.mem_append] using h
  | _ + 1, [], _, _, h => by
      simp only [unionByCode] at h
      exact Or.inr h
  | _ + 1, _ :: _, [], _, h => by
      simp only [unionByCode] at h
      exact Or.inl h
  | f + 1, a :: as, b :: bs, x, h => by
      simp only [unionByCode] at h
      split_ifs at h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as (b :: bs) h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f as bs h with h | h
          · exact Or.inl (List.mem_cons_of_mem _ h)
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (List.mem_cons.mpr (Or.inl h))
        · rcases unionByCode_sub f (a :: as) bs h with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)

theorem unionPass_sub : ∀ (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ (unionPass code runs).flatten → x ∈ runs.flatten
  | [], _, h => by simp [unionPass] at h
  | [_], _, h => by simpa only [unionPass] using h
  | xs :: ys :: rest, x, h => by
      simp only [unionPass, List.flatten_cons, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases unionByCode_sub code _ xs ys h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (unionPass_sub rest h))

theorem unionRuns_sub : ∀ (n : ℕ) (runs : List (List (σ × ℕ))) {x : σ × ℕ},
    x ∈ unionRuns code n runs → x ∈ runs.flatten
  | 0, _, _, h => by simpa only [unionRuns] using h
  | _ + 1, [], _, h => by simp [unionRuns] at h
  | _ + 1, [_], _, h => by simpa only [unionRuns, List.flatten_cons, List.flatten_nil,
      List.append_nil] using h
  | n + 1, xs :: ys :: rest, _, h => by
      simp only [unionRuns] at h
      exact unionPass_sub code _ (unionRuns_sub n _ h)

theorem sortByCode_sub (l : List (σ × ℕ)) {x : σ × ℕ} (h : x ∈ sortByCode code l) :
    x ∈ l := by
  have h' := unionRuns_sub code _ _ h
  simp only [List.mem_flatten, List.mem_map] at h'
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ := h'
  rw [List.mem_singleton] at hx
  rw [hx]
  exact hy

/-- **Every pair the search returns satisfies an invariant** that holds on its first layer and
passes to successors. -/
theorem reachCodes_all (P : σ × ℕ → Prop) (succ : σ × ℕ → List (σ × ℕ))
    (hP : ∀ x, P x → ∀ y ∈ succ x, P y) :
    ∀ (f : ℕ) (seen frontier : List (σ × ℕ)), (∀ x ∈ seen, P x) →
      (∀ x ∈ frontier, P x) → ∀ x ∈ reachCodes code succ f seen frontier, P x
  | 0, seen, _, hs, _, x, hx => by
      simp only [reachCodes] at hx
      exact hs x hx
  | f + 1, seen, frontier, hs, hf, x, hx => by
      have hnew : ∀ y ∈ newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen,
          P y := by
        intro y hy
        have hy' := sortByCode_sub code _ (newByCode_sub code _ _ _ hy)
        obtain ⟨z, hz, hyz⟩ := List.mem_flatMap.mp hy'
        exact hP z (hf z hz) y hyz
      have hseen : ∀ y ∈ mergeByCode code listFuel seen
          (newByCode code listFuel (sortByCode code (frontier.flatMap succ)) seen), P y := by
        intro y hy
        rcases mergeByCode_sub code _ _ _ hy with hy | hy
        · exact hs y hy
        · exact hnew y hy
      simp only [reachCodes] at hx
      split_ifs at hx
      · exact hs x hx
      · exact reachCodes_all P succ hP f _ _ hseen hnew x hx
      · exact hseen x hx

end Reach

section Out

variable {R : List ℕ} {D E : Data}

theorem map_some_inv {α β : Type} {f : α → β} :
    ∀ {o : Option α} {y : β}, o.map f = some y → ∃ r, f r = y
  | some r, _, h => ⟨r, Option.some.inj h⟩
  | none, _, h => by simp at h

/-- A table run from a state outside a closed `R` ends outside `R`. -/
theorem tableScan_out (h : Data.TablesAgree R D E) : ∀ (w : List (Bool × Bool)) (s : ℕ),
    R.contains s = false → R.contains (D.tableScan s w).1 = false
  | [], _, hs => hs
  | σ :: w, _, hs => tableScan_out h w _ (h.pick_target hs σ.1 σ.2)

theorem treeScan_out (h : Data.TablesAgree R D E) (hT : TreeOK D) (w : List (Bool × Bool))
    (s : ℕ) (hs : R.contains s = false) : R.contains (tableScanT (recTree D) s w).1 = false := by
  rw [Data.tableScanT_eq D hT]
  exact tableScan_out h w s hs

/-- **The SELECT code table stays outside `R`** when its header state does. -/
theorem selReach_out (alpha : List Sym) (h : Data.TablesAgree R D E) (hT : TreeOK D)
    (K : KeyCode (Ph × (Bool × Bool × Bool × Bool))) {start : ℕ}
    (hs : R.contains start = false) :
    ∀ x ∈ selReach alpha D K start, R.contains x.2 = false := by
  have h0 : ∀ x ∈ [((ph0, (false, false, false, false)), (D.pick start true false).2)],
      R.contains x.2 = false := by
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact h.pick_target hs true false
  refine reachCodes_all K.code (fun x => R.contains x.2 = false) _ ?_ reachFuel _ _ h0 h0
  intro x hx y hy
  simp only [selSucc, List.mem_flatMap, List.mem_filterMap] at hy
  obtain ⟨s, -, a, -, hy⟩ := hy
  split at hy
  · cases hy
  · obtain ⟨r, rfl⟩ := map_some_inv hy
    exact treeScan_out h hT _ _ hx

end Out

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.Certificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by decide +kernel

end Tile.Construction.Select.Select.BF



end

-- source: Tile.Construction.Select.BF1eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF1e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 1).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF1e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF2eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 2).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF2e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.BF3eCertificate
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.Geometry Tile.Construction.Select.Select Tile.Construction.Select.Select.Data

/-- All BF tables have the same key table. -/
theorem keyTable_eq : BF3e.keyTable = BF.keyTable := id rfl

theorem data_optLen : data.optTable.length = 2 * data.n := by
  change (BFSide.optTable BF.optTable 3).length = 2 * 2904
  rw [BFSide.optTable_length]
  exact BF.data_optLen

/-- The record tree of the BF3e table lists its states (`Tile.Construction.Select.Fast`):
the `BF` fit, with the same key table and as many rows. -/
theorem treeOK : Tile.Construction.Select.TraceTable.TreeOK data := by
  have hE := data_optLen
  have hB := BF.data_optLen
  rw [show data.n = 2904 from rfl] at hE
  rw [show BF.data.n = 2904 from rfl] at hB
  exact Tile.Construction.Select.TraceTable.TreeOK.of_tables BF.treeOK keyTable_eq (hE.trans hB.symm)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF1e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF1e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF1e.keyALIGN, BF1e.keyFUP, BF1e.keyPACE, BF1e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.SelectTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

namespace Data

variable (D : Data)

variable {D}

end Data

theorem flagSyms_sel (L : Bool) : ∀ (i : ℕ) (ms : List Mark),
    ∀ x ∈ flagSyms L none none i ms, x ∈ selAlphabetF
  | _, [] => by simp [flagSyms]
  | i, m :: ms => by
      intro x hx
      simp only [flagSyms, List.mem_cons] at hx
      rcases hx with rfl | hx
      · cases m <;> simp [selAlphabetF, alphabet]
      · exact flagSyms_sel L (i + 1) ms x hx

/-- Every symbol of the carried word SELECT reads (only `LIVE` marked) is in
the SELECT alphabet. -/
theorem rowF_sel (c : Content) (lv : ℕ × Fin 4) : ∀ x ∈ rowF c (selInMarks lv), x ∈
    selAlphabetF := by
  have hseg : ∀ r, ∀ x ∈ segsOf c (some lv) none none r, x ∈ selAlphabetF := by
    intro r x hx
    simp only [segsOf, segSyms, List.mem_append, List.mem_cons] at hx
    rcases hx with (((h | h) | (h | h)) | (h | h)) | (h | h)
    all_goals first
      | (subst h; cases decide (some lv = some (r, _)) <;> simp [selAlphabetF, alphabet])
      | exact flagSyms_sel _ 0 _ x h
  have hcb : ∀ (i : ℕ) (cs : List (List (Bool × Bool))), ∀ x ∈ cbSyms none i cs, x ∈
      selAlphabetF := by
    intro i cs
    induction cs generalizing i with
    | nil => simp [cbSyms]
    | cons c cs ih =>
        intro x hx
        have hd : decide ((none : Option ℕ) = some i) = false := by simp
        simp only [cbSyms, hd, List.mem_cons, List.mem_append, List.mem_map] at hx
        rcases hx with rfl | ⟨y, _, rfl⟩ | hx
        · simp [selAlphabetF, auxAlphabet]
        · cases y.1 <;> cases y.2 <;> simp [selAlphabetF, auxAlphabet]
        · exact ih (i + 1) x hx
  have hrec : ∀ (k r : ℕ), ∀ x ∈ recsFrom c (selInMarks lv) r k, x ∈ selAlphabetF := by
    intro k
    induction k with
    | zero => intro r x hx; simp [recsFrom] at hx
    | succ k ih =>
        intro r x hx
        simp only [recsFrom, recSyms, List.mem_append, List.mem_cons] at hx
        rcases hx with (rfl | hx) | hx
        · simp [selInMarks, selAlphabetF, alphabet]
        · exact hseg r x hx
        · exact ih (r + 1) x hx
  have hD : ∀ y, Sym.D y ∈ selAlphabetF := by intro y; cases y <;> simp [selAlphabetF, alphabet]
  intro x hx
  simp only [rowF, preSyms, selInMarks, List.mem_append, List.mem_cons, List.mem_map,
    List.not_mem_nil, or_false, or_assoc] at hx
  rcases hx with h | h | h | h | h | h | h | h | h
  all_goals first
    | exact hcb 0 _ x h
    | exact hrec _ _ x h
    | (obtain ⟨y, _, rfl⟩ := h; cases y <;> simp [selAlphabetF, auxAlphabet])
    | (subst h; first
        | exact hD _
        | simp [selAlphabetF, alphabet, auxAlphabet])

section SelectFast

open Tile.Checker.IndexTree

open Tile.Construction.Select.TraceTable (Rec recTree TreeOK keyT keyT_eq)

namespace Data

variable (D : Data) (hT : TreeOK D)

include hT

end Data

end SelectFast

namespace BFSelectTable

variable (T : BFSelectTable)

end BFSelectTable

end Tile.Construction.Select.Select



end

-- source: Tile.Construction.Select.BF3eInstance
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

/-- **The BF3e machine table agrees with the `BF` table outside `diffStates`.** -/
theorem tables_agree : Data.TablesAgree diffStates BF.data data :=
  Data.TablesAgree.of_check (by decide) (by decide +kernel)
    BF3e.keyTable_eq.symm
    (show [BF.keyALIGN, BF.keyFUP, BF.keyPACE, BF.keyBterm] =
      [BF3e.keyALIGN, BF3e.keyFUP, BF3e.keyPACE, BF3e.keyBterm] from rfl)

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF1eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF1e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- The SELECT codes lie outside `diffStates`: the search starts at `selStart`, outside
`diffStates`, and no table step enters `diffStates` from outside (`selReach_out`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  have h := selReach_out _ tables_agree BF.treeOK _ (by decide) y hy
  simpa using h

end Tile.Construction.Select.Select.BF1e



end

-- source: Tile.Construction.Select.BF3eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF3e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check: same codes, same states). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  BF1e.sel_out

end Tile.Construction.Select.Select.BF3e



end

-- source: Tile.Construction.Select.BF2eSelect
section

set_option autoImplicit false

namespace Tile.Construction.Select.Select.BF2e

open Tile.ATAM Tile.Geometry Tile.Construction.Passes.Choice

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- No SELECT code lies in `diffStates` (the side-`1` check, `diffStates ⊆ BF1e.diffStates`). -/
theorem sel_out : selCodeS.all (fun x => !diffStates.contains x.2) = true :=
  Data.all_out_mono (R' := BFDiffStates.oddSides) BFDiffStates.sideTwo_sub BF1e.sel_out

end Tile.Construction.Select.Select.BF2e



end

-- source: Tile.Construction.Select.TraceTable
section

set_option autoImplicit false

namespace Tile.Construction.Select.TraceTable

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord (Sym)

open Tile.Checker.IndexTree

/-- The tree fits of the even tables are the certificate modules' `treeOK` (side `0` a kernel
walk, sides `1`-`3` by `TreeOK.of_tables`, `Tile.Construction.Select.Transfer`). -/
theorem treeOK_BF : TreeOK BF.data := BF.treeOK

theorem treeOK_BF1e : TreeOK BF1e.data := BF1e.treeOK

theorem treeOK_BF2e : TreeOK BF2e.data := BF2e.treeOK

theorem treeOK_BF3e : TreeOK BF3e.data := BF3e.treeOK

end Tile.Construction.Select.TraceTable



end

-- source: Tile.Construction.Passes.Cbp.RawBase
section

set_option autoImplicit false

namespace Tile.Construction.Platform.StaticContracts.InstalledCbp

end Tile.Construction.Platform.StaticContracts.InstalledCbp

namespace Tile.Construction.Select.PrefixEffect

theorem semTakeB_spec (s t : Tile.Construction.Native.CommonSelectSourceDecoder.StateName) :
    semTakeB s t = true ↔ Tile.Construction.Take.Prime.SemTake s t := by
  cases s <;> cases t <;> simp [semTakeB,Tile.Construction.Take.Prime.SemTake]

theorem namedTakeB_spec (s t : Nat) (b bp : Bool)
    (a z : Tile.Construction.Native.CommonSelectSourceDecoder.StateName)
    (hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a)
    (ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z) :
    namedTakeB s b bp t = true ↔ b = false ∧ bp = true ∧
        Tile.Construction.Take.Prime.SemTake a z := by
  simp only [namedTakeB,hs,ht,Bool.and_eq_true,Bool.not_eq_true',semTakeB_spec]
  tauto

end Tile.Construction.Select.PrefixEffect

namespace Tile.Construction.Passes.Cbp.Keys

open Tile.Construction.Passes.Out.OutgoingSource (cbpData)

end Tile.Construction.Passes.Cbp.Keys



end

-- source: Tile.Construction.Select.PrefixNames
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixNames

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Family.SelectSpelling

/-- This structural array identity never inspects the positive order. -/
theorem nameFromPositive_eq (positive : Array Nat) (s : Nat) :
    nameFromPositive positive s =
      (#[StateName.al,StateName.out,StateName.pa,StateName.sel,StateName.q 0] ++
        positive.map (fun k => StateName.q (k+1)))[s]? := by
  simp only [nameFromPositive,Array.getElem?_append,Array.getElem?_map] <;> rfl

/-- Every index, including an invalid one, agrees with the original name
array. Only the append/map definition is exposed at specialization. -/
theorem fastName_eq (s : Nat) : fastName s = stationStateNames[s]? := by
  simpa only [fastName,stationStateNames] using nameFromPositive_eq stationPositiveQOrder s

theorem fastNamedTakeB_eq (s : Nat) (b bp : Bool) (t : Nat) :
    fastNamedTakeB s b bp t = Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t := by
  -- The two generated Option matchers are compared only after their
  -- scrutinees have become constructors. Comparing them at concrete
  -- mapped-array getters would force unnecessary kernel reduction.
  cases hs : fastName s <;> cases ht : fastName t
  all_goals
    have hs' := (fastName_eq s).symm.trans hs
    have ht' := (fastName_eq t).symm.trans ht
    simp only [fastNamedTakeB,takeFromNames,Tile.Construction.Select.PrefixEffect.namedTakeB,hs,ht,
        hs',ht']

end Tile.Construction.Select.PrefixNames



end

-- source: Tile.Construction.Seed.Input
section

set_option autoImplicit false

namespace Tile.Construction.Seed.Input

open Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.CarriedWordSelection (codeContent)

open Tile.Construction.Select.SiteIndex (bits bits_cons bits_append bits_nil)

open Tile.Construction.Select.Select (enc encF)

open Tile.Construction.Prefix.ReaderWord (bitSym sepSym pairsIn fieldsIn)

open Tile.Construction.Prefix.ReaderTriggerWord

open Tile.Construction.Prefix.ReaderChainJoin (DeliveredInput)

open Tile.Construction.Model.ServiceInstallLayout (Payload PayloadWords)

open Tile.Construction.Model.PayloadScale

open Tile.Construction.Seed.MacroSeedWord

open Tile.Construction.Encoding.SideEncoder (Mark)

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Tile3 Edge)

open Tile.Construction.Model.ServiceInstallLayout (slice incoming)

open Tile.Construction.Select.Payload (Encodes rowWord)

open Tile.Construction.Select.Select (Framed)

theorem seed_framed (n : ℕ) :
    Framed (codeContent code hcode (false, false) (seedCB n) (seedProbe n)) := by
  have hw := widths_pos n
  refine ⟨by simp [codeContent, seedCB, seedCounters_length], ?_, ?_⟩
  · intro x hx
    simp only [codeContent, seedCB, List.mem_map] at hx
    obtain ⟨v, -, rfl⟩ := hx
    intro h
    have h' := congrArg List.length h
    simp at h'
    omega
  · intro h
    have h' := congrArg List.length h
    simp [codeContent, seedProbe] at h'
    omega

section Data

open Tile.Construction.Model.ServiceInstallLayout (sideStep opp destination receivingSide incoming_destination)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

variable {SL TT : Type} [DecidableEq SL] {S : System 3 SL} {n : ℕ}

variable {code hcode}

end Data

end Tile.Construction.Seed.Input



end

-- source: Tile.Construction.Select.WordTrace
section

set_option autoImplicit false

namespace Tile.Construction.Select.WordTrace

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.Select (Row Data encF selAlphabetF SelCode lookupCode Ph phStep phBad ph0 PhRun BFSelectTable rowF render_eq_rowF render_phRun rowF_sel Framed)

open Tile.Construction.Seed.MacroSeedLane (sideIdx)

/-- A prefix of a concatenation is a prefix of the first part, or extends it. -/
theorem prefix_append_cases {l l₁ l₂ : List Bool} (h : l <+: l₁ ++ l₂) :
    (∃ k, k ≤ l₁.length ∧ l = l₁.take k) ∨ ∃ l', l = l₁ ++ l' ∧ l' <+: l₂ := by
  by_cases hle : l.length ≤ l₁.length
  · left
    refine ⟨l.length, hle, ?_⟩
    have h1 : l <+: l₁ := List.prefix_of_prefix_length_le h (List.prefix_append l₁ l₂) hle
    exact List.prefix_iff_eq_take.mp h1
  · right
    have h1 : l₁ <+: l :=
      List.prefix_of_prefix_length_le (List.prefix_append l₁ l₂) h (by omega)
    obtain ⟨l', rfl⟩ := h1
    refine ⟨l', rfl, ?_⟩
    obtain ⟨r, hr⟩ := h
    rw [List.append_assoc] at hr
    exact ⟨r, List.append_cancel_left hr⟩

variable {T : BFSelectTable}

section Native

variable (code : CanonicalTargetCode 2) (hcode : code.Valid) (d : Fin 4)
  (EvenBlock : Position 3 → Prop) (wd : Position 3 → List Bool)

/-- The even table of side `d`. -/
theorem tab_data (i : Fin 4) :
    (Tile.Construction.Labels.SelExhaustion.tab i).base.data =
        Tile.Construction.Family.Select.evenData i := by
  fin_cases i <;> rfl

end Native

end Tile.Construction.Select.WordTrace



end

-- source: Tile.Construction.Select.PrefixEffect
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

theorem EffectPath.output {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    OutputPath D s input out t := by
  induction h with
  | nil s => exact .nil s
  | cons s b bs out events t r hr hs hb hk h ih => exact .cons s b bs out t r hr hs hb hk ih

theorem effectPath_of_outputPath {D : Data} (edge : Nat → Bool → Bool → Nat → Bool)
    {s t : Nat} {input out : List Bool} (h : OutputPath D s input out t) :
    ∃ events, EffectPath D edge s input out events t := by
  induction h with
  | nil s => exact ⟨[],.nil s⟩
  | cons s b bs out t r hr hs hb hk h ih =>
    obtain ⟨events,he⟩ := ih
    exact ⟨edge s b r.bp r.t :: events,.cons s b bs out events t r hr hs hb hk he⟩

theorem EffectPath.append {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s u t : Nat} {i₁ i₂ o₁ o₂ e₁ e₂ : List Bool}
    (h₁ : EffectPath D edge s i₁ o₁ e₁ u) (h₂ : EffectPath D edge u i₂ o₂ e₂ t) :
    EffectPath D edge s (i₁ ++ i₂) (o₁ ++ o₂) (e₁ ++ e₂) t := by
  induction h₁ with
  | nil => exact h₂
  | cons s b bs out events u r hr hs hb hk h ih =>
    exact .cons s b (bs ++ i₂) (out ++ o₂) (events ++ e₂) t r hr hs hb hk (ih h₂)

theorem EffectPath.lengths {D : Data} {edge : Nat → Bool → Bool → Nat → Bool}
    {s t : Nat} {input out events : List Bool} (h : EffectPath D edge s input out events t) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    exact ⟨congrArg Nat.succ ih.1,congrArg Nat.succ ih.2⟩

theorem activeT_spec (D : Data) (hTree : Tile.Construction.Select.TraceTable.TreeOK D) (s : Nat) :
    activeT D (Tile.Construction.Select.TraceTable.recTree D) s = true ↔
      s < D.n ∧ 4 ≤ D.keyOf s := by
  simp only [activeT,Bool.and_eq_true,decide_eq_true_eq,
    Tile.Construction.Select.TraceTable.keyT_eq D hTree]

end Tile.Construction.Select.PrefixEffect



end

-- source: Tile.Construction.Select.PrefixLocal
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Select.PrefixEffect

theorem local_sound {opts : Nat → Bool → List (Bool × Nat)} {active : Nat → Bool}
    {ps : Plans} {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {n : Node}
    (h : localB opts active ps edge last b n = true) :
    active n.1 = true ∧
      (∀ o ∈ opts n.1 b, nonempty (next ps edge last n b o) = true) ∧
      (∀ a, enabled n a = true → ∃ o ∈ opts n.1 b, bitMatches ps edge last n.1 b o a = true) := by
  have hh : (active n.1 = true ∧
      (opts n.1 b).all (fun o => nonempty (next ps edge last n b o)) = true) ∧
      [false,true].all (fun a => !enabled n a ||
        (opts n.1 b).any (fun o => bitMatches ps edge last n.1 b o a)) = true := by
    simpa only [localB,Bool.and_eq_true] using h
  refine ⟨hh.1.1,fun o ho => List.all_eq_true.mp hh.1.2 o ho,?_⟩
  intro a ha
  have h := List.all_eq_true.mp hh.2 a (by cases a <;> simp)
  simp only [ha,Bool.not_true,Bool.false_or] at h
  exact List.any_eq_true.mp h

theorem next_mem {opts : Nat → Bool → List (Bool × Nat)} {ps : Plans}
    {edge : Nat → Bool → Bool → Nat → Bool} {last b : Bool} {nodes : List Node}
    {n : Node} (hn : n ∈ nodes) {o : Bool × Nat} (ho : o ∈ opts n.1 b) :
    next ps edge last n b o ∈ nextLevel opts ps edge last b nodes := by
  rw [nextLevel,List.mem_eraseDups]
  exact List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨o,ho,rfl⟩⟩

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF.data
    Tile.Construction.Select.Select.BF.selCodeS Tile.Construction.Select.Select.BF.selStart =
        true := by
  have he : namedTakeB = Tile.Construction.Select.PrefixNames.fastNamedTakeB := by
    funext s b bp t
    exact (Tile.Construction.Select.PrefixNames.fastNamedTakeB_eq s b bp t).symm
  unfold prefixLocalCheck
  rw [he]
  decide +kernel

end Tile.Construction.Select.PrefixEffectBF



end

-- source: Tile.Construction.Select.PrefixLocalTransfer
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixLocal

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.TraceTable (recTree optsT TreeOK optsT_eq keyT_eq)

/-- **A run from states outside `R` reads the table only outside `R`.** -/
theorem runCheck_congr {R : List ℕ} {opts opts' : ℕ → Bool → List (Bool × ℕ)}
    {active active' : ℕ → Bool}
    (hopts : ∀ s, R.contains s = false → ∀ b, opts s b = opts' s b)
    (hact : ∀ s, R.contains s = false → active s = active' s)
    (htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ opts s b, R.contains o.2 = false)
    (edge : ℕ → Bool → Bool → ℕ → Bool) :
    ∀ (input : List Bool) (ps : Plans) (nodes : List Node),
      (∀ n ∈ nodes, R.contains n.1 = false) →
      runCheck opts active edge ps input nodes = runCheck opts' active' edge ps input nodes
  | [], ps, nodes, _ => by simp only [runCheck]
  | b :: bs, ps, nodes, hn => by
      have hloc : nodes.all (localB opts active ps edge bs.isEmpty b) =
          nodes.all (localB opts' active' ps edge bs.isEmpty b) :=
        Data.all_congr_mem fun n hn' => by
          unfold localB
          rw [hact n.1 (hn n hn'), hopts n.1 (hn n hn') b]
      have hnext : nextLevel opts ps edge bs.isEmpty b nodes =
          nextLevel opts' ps edge bs.isEmpty b nodes := by
        unfold nextLevel
        congr 1
        apply List.flatMap_congr
        intro n hn'
        simp only [hopts n.1 (hn n hn') b]
      have hgood : ∀ n' ∈ nextLevel opts ps edge bs.isEmpty b nodes, R.contains n'.1 = false := by
        intro n' hn'
        rw [nextLevel, List.mem_eraseDups, List.mem_flatMap] at hn'
        obtain ⟨n, hn1, hn2⟩ := hn'
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hn2
        exact htgt n.1 (hn n hn1) b o ho
      simp only [runCheck]
      rw [hloc, ← hnext, runCheck_congr hopts hact htgt edge bs (tails ps) _ hgood]

/-- **The local check moves to a table that agrees outside `R`**, when the SELECT codes
and start lie outside `R`. -/
theorem prefixLocalCheck_transfer {R : List ℕ} {D E : Data} (h : Data.TablesAgree R D E)
    (hn : D.n = E.n) (hD : TreeOK D) (hE : TreeOK E) {ct : SelCode} {start : ℕ}
    (hc : ct.all (fun x => !R.contains x.2) = true) (hs : R.contains start = false) :
    prefixLocalCheck D ct start = prefixLocalCheck E ct start := by
  have hopts : ∀ s, R.contains s = false → ∀ b,
      optsT (recTree D) s b = optsT (recTree E) s b := by
    intro s hs' b
    rw [optsT_eq D hD, optsT_eq E hE]
    exact h.opts s hs' b
  have hact : ∀ s, R.contains s = false →
      activeT D (recTree D) s = activeT E (recTree E) s := by
    intro s _
    unfold activeT
    rw [keyT_eq D hD, keyT_eq E hE, hn, h.keyOf_eq]
  have htgt : ∀ s, R.contains s = false → ∀ b, ∀ o ∈ optsT (recTree D) s b,
      R.contains o.2 = false := by
    intro s hs' b o ho
    rw [optsT_eq D hD] at ho
    exact h.targets s hs' b o ho
  have hcp : ∀ s, R.contains s = false → ∀ (ps : Plans) (input : List Bool),
      checkPlans (optsT (recTree D)) (activeT D (recTree D)) namedTakeB ps s input =
        checkPlans (optsT (recTree E)) (activeT E (recTree E)) namedTakeB ps s input := by
    intro s hs' ps input
    exact runCheck_congr hopts hact htgt namedTakeB input ps [initial ps s] fun n hn' => by
      rw [List.mem_singleton] at hn'
      subst hn'
      exact hs'
  have hx : ∀ x ∈ ct, R.contains x.2 = false := fun x hx' => Data.out_of_all hc hx'
  unfold prefixLocalCheck
  dsimp only
  rw [hcp start hs]
  -- `congrArg₂` instead of `congr 1`: the conjuncts are closed by rewriting, not by a
  -- definitional-unfolding `rfl` attempt on the two different tables.
  refine congrArg₂ (· && ·) (congrArg₂ (· && ·) rfl ?_) ?_
  · exact Data.all_congr_mem fun x hx' => Data.all_congr_mem fun s _ => by
      rw [hcp x.2 (hx x hx')]
  · exact Data.all_congr_mem fun x hx' => by rw [hcp x.2 (hx x hx')]

end Tile.Construction.Select.PrefixLocal



end

-- source: Tile.Construction.Select.PrefixEffectBF2e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF2e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF2e.data
    Tile.Construction.Select.Select.BF2e.selCodeS Tile.Construction.Select.Select.BF2e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF2e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF2e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF2e
    (start := Tile.Construction.Select.Select.BF2e.selStart)
        Tile.Construction.Select.Select.BF2e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF2e



end

-- source: Tile.Construction.Select.PrefixEffectBF1e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF1e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF1e.data
    Tile.Construction.Select.Select.BF1e.selCodeS Tile.Construction.Select.Select.BF1e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF1e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF1e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF1e
    (start := Tile.Construction.Select.Select.BF1e.selStart)
        Tile.Construction.Select.Select.BF1e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF1e



end

-- source: Tile.Construction.Select.PrefixEffectBF3e
section

set_option autoImplicit false

namespace Tile.Construction.Select.PrefixEffectBF3e

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

/-- All actual option prefixes and every legal semantic action preserve
output, named events and complete endpoints, including header and terminal E. -/
theorem check : prefixLocalCheck Tile.Construction.Select.Select.BF3e.data
    Tile.Construction.Select.Select.BF3e.selCodeS Tile.Construction.Select.Select.BF3e.selStart =
        true :=
  (prefixLocalCheck_transfer Tile.Construction.Select.Select.BF3e.tables_agree
    ((show Tile.Construction.Select.Select.BF.data.n = 2904 from rfl).trans
      (show Tile.Construction.Select.Select.BF3e.data.n = 2904 from rfl).symm)
    Tile.Construction.Select.TraceTable.treeOK_BF Tile.Construction.Select.TraceTable.treeOK_BF3e
    (start := Tile.Construction.Select.Select.BF3e.selStart)
        Tile.Construction.Select.Select.BF3e.sel_out
    (by decide)).symm.trans Tile.Construction.Select.PrefixEffectBF.check

end Tile.Construction.Select.PrefixEffectBF3e



end

-- source: Tile.Construction.Take.PrimeRecognition
section

set_option autoImplicit false

namespace Tile.Construction.Take.PrimeRecognition

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Native.SelectClassifier

open Tile.Construction.Select.PrefixEffect

/-- A true edge annotation exposes the actual two entries of the shared
source-name array together with both bit fields. -/
theorem namedTake_names (s t : Nat) (b bp : Bool) (h : namedTakeB s b bp t = true) :
    ∃ a z : StateName, Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some a ∧
      Tile.Construction.Family.SelectSpelling.stationStateNames[t]? = some z ∧
      b = false ∧ bp = true ∧ Tile.Construction.Take.Prime.SemTake a z := by
  cases hs : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? with
  | none => simp [namedTakeB,hs] at h
  | some a =>
    cases ht : Tile.Construction.Family.SelectSpelling.stationStateNames[t]? with
    | none => simp [namedTakeB,hs,ht] at h
    | some z => exact ⟨a,z,rfl,rfl,(namedTakeB_spec s t b bp a z hs ht).mp h⟩

/-- Split an actual history by input while preserving both output vectors
and the same actual intermediate table state. -/
theorem effectPath_split {D : Data} {edge : Nat → Bool → Bool → Nat → Bool} :
    ∀ (i₁ i₂ : List Bool) (s t : Nat) (out events : List Bool),
      EffectPath D edge s (i₁ ++ i₂) out events t →
      ∃ u o₁ o₂ e₁ e₂, out = o₁ ++ o₂ ∧ events = e₁ ++ e₂ ∧
        EffectPath D edge s i₁ o₁ e₁ u ∧ EffectPath D edge u i₂ o₂ e₂ t := by
  intro i₁
  induction i₁ with
  | nil =>
    intro i₂ s t out events h
    exact ⟨s,[],out,[],events,rfl,rfl,.nil s,h⟩
  | cons b bs ih =>
    intro i₂ s t out events h
    cases h with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ := ih i₂ r.t t out events hrest
      exact ⟨u,r.bp :: o₁,o₂,edge s b r.bp r.t :: e₁,e₂,
        congrArg (List.cons r.bp) ho,congrArg (List.cons (edge s b r.bp r.t)) he,
        .cons s b bs o₁ e₁ u r hr hs hb hk h₁,h₂⟩

/-- The representative-state check lifts back to the actual semantic state,
retaining its ordinal and its successor signature. -/
theorem step_of_canon (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) (canon (sig q)) s =
        some (s',q')) :
    ∃ r, Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',r) ∧
        sig r = sig q' := by
  have hh := sig_step (fun _ => a) q s
  rw [h] at hh
  simp only [Option.map_some] at hh
  obtain ⟨⟨z,r⟩,hr,he⟩ := Option.map_eq_some_iff.mp hh
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl,hsig⟩ := he
  exact ⟨r,hr,hsig⟩

/-- SELECT changes marks inside a symbol and preserves its physical width.
The counter-pair constructor keeps its actual twelve-bit encoding. -/
theorem step_encoding_length (q : Tile.Construction.Passes.Out.CarriedWord.SState)
    (s s' : Tile.Construction.Passes.Out.CarriedWord.Sym)
    (a : Tile.Construction.Encoding.SelectionAutomaton.Act)
        (q' : Tile.Construction.Passes.Out.CarriedWord.SState)
    (h : Tile.Construction.Passes.Out.CarriedWord.selectStep (fun _ => a) q s = some (s',q')) :
    (encF s').length = (encF s).length := by
  cases s with
  | flag m em tb =>
    by_cases hl : q.live = true
    · simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hl,↓reduceIte] at h
      obtain ⟨r,_,he⟩ := Option.map_eq_some_iff.mp h
      have hs := congrArg Prod.fst he
      dsimp only at hs
      rw [← hs]
      rfl
    · have hf : q.live = false := Bool.eq_false_iff.mpr hl
      simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,hf,Bool.false_eq_true,
          ↓reduceIte,
        Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,_⟩ := h
      rfl
  | _ =>
    simp only [Tile.Construction.Passes.Out.CarriedWord.selectStep,Option.some.injEq,Prod.mk.injEq]
        at h
    obtain ⟨rfl,_⟩ := h
    rfl

/-- An arbitrary actual body/E prefix determines a legal sequence of
semantic symbol steps and a final cut, retaining both complete histories. -/
theorem body_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Tile.Construction.Passes.Out.CarriedWord.Sym) (p : Ph)
        (q : Tile.Construction.Passes.Out.CarriedWord.SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body →
      body.foldl phStep p = phFin → lookupCode ct (p,sig q) = some c →
      ∀ (input out events : List Bool) (t : Nat),
        input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF →
        EffectPath D namedTakeB c input out events t →
        SemanticPrefix q (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) input out
            events := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hfin hc input out events t hpre hpath
    have hp : p = phFin := hfin
    subst p
    have hpre' : input <+: encF Tile.Construction.Passes.Out.CarriedWord.Sym.E := by simpa only [List.nil_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil] using hpre
    have hi := List.prefix_iff_eq_take.mp hpre'
    have hk := hpre'.length_le
    have hpath' :
        EffectPath D namedTakeB c ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take
        input.length)
        out events t := by rw [← hi]; exact hpath
    obtain ⟨ho,he⟩ := hFact.terminal_reverse ((phFin,sig q),c)
      (mem_of_lookupCode hc) rfl input.length hk t out events hpath'
    rw [hi,ho,he]
    exact .terminal q input.length hk
  | cons s body ih =>
    intro p q c halpha hph hfin hc input out events t hpre hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    have hpre' : input <+: encF s ++
        (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap encF := by
      simpa only [List.cons_append,List.flatMap_cons] using hpre
    rcases Tile.Construction.Select.WordTrace.prefix_append_cases hpre' with
        ⟨k,hk,hi⟩ | ⟨rest,hi,hrest⟩
    · subst input
      obtain ⟨a,s',q',hstep,ho,he,_⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 k hk t out events hpath
      obtain ⟨qnext,hactual,_⟩ := step_of_canon q s a s' q' hstep
      rw [ho,he]
      exact .cut q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext k hk
          hactual
    · subst input
      obtain ⟨u,o₁,o₂,e₁,e₂,ho,he,h₁,h₂⟩ :=
        effectPath_split (encF s) rest c t out events hpath
      have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) o₁ e₁ u := by
        simpa only [List.take_length] using h₁
      obtain ⟨a,s',q',hstep,ho₁,he₁,hcode⟩ := hFact.reverse ((p,sig q),c)
        (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u o₁ e₁ h₁'
      obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q' hstep
      have hnext : lookupCode ct (phStep p s,sig qnext) = some u := by
        rw [hsig]
        exact hcode rfl
      have hout : o₁ = encF s' := by
        simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using ho₁
      have htail := ih (phStep p s) qnext u
        (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hfin hnext
        rest o₂ e₂ t hrest h₂
      rw [ho,he,hout,he₁]
      exact .next q s (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]) a s' qnext rest o₂
          e₂ hactual htail

/-- Header authenticity and the local body correspondence apply to every
actual H.sel history; no chosen pass schedule or completion is required. -/
theorem hsel_prefix_effect (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) (body : List Tile.Construction.Passes.Out.CarriedWord.Sym)
    (halpha : ∀ s ∈ body, s ∈ selAlphabetF) (hph : PhRun ph0 body)
    (hfin : body.foldl phStep ph0 = phFin) (input out events : List Bool) (t : Nat)
    (hpre : input <+: true :: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF)
    (hpath : EffectPath D namedTakeB start input out events t) :
    HselSemanticPrefix body input out events := by
  cases input with
  | nil => cases hpath; exact .empty
  | cons b input =>
    obtain ⟨suffix,hfull⟩ := hpre
    have hb : b = true := (List.cons.inj hfull).1
    have hinput : input <+: (body ++ [Tile.Construction.Passes.Out.CarriedWord.Sym.E]).flatMap
        encF :=
      ⟨suffix,(List.cons.inj hfull).2⟩
    subst b
    cases hpath with
    | cons _ _ _ out events _ r hr hs hb hk hrest =>
      have hhead : EffectPath D namedTakeB start [true] [r.bp]
          [namedTakeB start true r.bp r.t] r.t :=
        .cons start true [] [] [] r.t r hr hs hb hk (.nil r.t)
      obtain ⟨ho,he,hcode⟩ := hFact.header_reverse r.t [r.bp]
        [namedTakeB start true r.bp r.t] hhead
      have hw : r.bp = true := (List.cons.inj ho).1
      have hev : namedTakeB start true r.bp r.t = false := (List.cons.inj he).1
      have hbody := body_prefix_effect D ct start hFact body ph0 Data.q0 r.t
        halpha hph hfin hcode input out events t hinput hrest
      rw [hev,hw]
      exact .header input out events hbody

end Tile.Construction.Take.PrimeRecognition



end

-- source: Tile.Construction.Select.ExitTake
section

set_option autoImplicit false

namespace Tile.Construction.Select.ExitTake

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.PrefixLocal

open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split evenCode prefixEffectFact_even)

theorem run_active (D : Data) (opts : Nat → Bool → List (Bool × Nat)) (active : Nat → Bool)
    (edge : Nat → Bool → Bool → Nat → Bool)
    (hOpts : ∀ s b, D.opts s b = opts s b) :
    ∀ input ps nodes, runCheck opts active edge ps input nodes = true →
      ∀ n ∈ nodes, ∀ k, k < input.length → ∀ out events t,
        EffectPath D edge n.1 (input.take k) out events t → active t = true := by
  intro input
  induction input with
  | nil => intro ps nodes _ n _ k hk; simp at hk
  | cons b bs ih =>
    intro ps nodes h n hn k hk out events t hp
    have hh : nodes.all (guardB ps) = true ∧
        (nodes.all (localB opts active ps edge bs.isEmpty b) = true ∧
        runCheck opts active edge (tails ps) bs (nextLevel opts ps edge bs.isEmpty b nodes) =
            true) := by
      simpa only [runCheck,Bool.and_eq_true] using h
    have hl := local_sound (List.all_eq_true.mp hh.2.1 n hn)
    cases k with
    | zero =>
      cases hp
      exact hl.1
    | succ k =>
      simp only [List.take_succ_cons] at hp
      cases hp with
      | cons s rb rest out events t r hr hs hb hkey hp =>
        have ho : (r.bp,r.t) ∈ opts n.1 b := by
          rw [← hOpts]
          simpa only [hs,hb] using ((D.mem_rows r).mp hr).2
        exact ih (tails ps) _ hh.2.2 _ (next_mem hn ho) k
          (by simp only [List.length_cons] at hk; omega) _ _ _ hp

/-- **A proper `E` prefix from a final-phase code ends in a keyed state.** -/
theorem terminal_active (D : Data) (ct : SelCode) (start : Nat)
    (hTree : Tile.Construction.Select.TraceTable.TreeOK D)
    (hCheck : prefixLocalCheck D ct start = true) :
    ∀ x ∈ ct, x.1.1 = phFin → ∀ k, k <
        (encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).length → ∀ out events t,
      EffectPath D namedTakeB x.2 ((encF Tile.Construction.Passes.Out.CarriedWord.Sym.E).take k) out
          events t →
      4 ≤ D.keyOf t := by
  let opts := Tile.Construction.Select.TraceTable.optsT
      (Tile.Construction.Select.TraceTable.recTree D)
  let active := activeT D (Tile.Construction.Select.TraceTable.recTree D)
  have hOpts : ∀ s b, D.opts s b = opts s b :=
    fun s b => (Tile.Construction.Select.TraceTable.optsT_eq D hTree s b).symm
  have hActive : ∀ s, active s = true ↔ s < D.n ∧ 4 ≤ D.keyOf s := activeT_spec D hTree
  -- the terminal conjunct of the local check
  have hh := (Bool.and_eq_true_iff.mp hCheck).2
  intro x hx hp k hk out events t hpath
  have h := List.all_eq_true.mp hh x hx
  have hn : ¬ x.1.1 ≠ phFin := fun hne => hne hp
  simp only [hn,decide_false,Bool.false_or] at h
  have := run_active D opts active namedTakeB hOpts _ _ [initial (singletonPlans terminalPlan) x.2]
    h (initial (singletonPlans terminalPlan) x.2) (List.mem_singleton_self _) k hk out events t
        hpath
  exact ((hActive t).mp this).2

/-- The four installed even tables pass the local check. -/
theorem prefixLocalCheck_even (i : Fin 4) :
    prefixLocalCheck (Tile.Construction.Family.Select.evenData i) (evenCode i) 3 = true := by
  fin_cases i
  · exact Tile.Construction.Select.PrefixEffectBF.check
  · exact Tile.Construction.Select.PrefixEffectBF1e.check
  · exact Tile.Construction.Select.PrefixEffectBF2e.check
  · exact Tile.Construction.Select.PrefixEffectBF3e.check

theorem treeOK_even (i : Fin 4) :
    Tile.Construction.Select.TraceTable.TreeOK (Tile.Construction.Family.Select.evenData i) := by
  fin_cases i
  · exact Tile.Construction.Select.TraceTable.treeOK_BF
  · exact Tile.Construction.Select.TraceTable.treeOK_BF1e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF2e
  · exact Tile.Construction.Select.TraceTable.treeOK_BF3e

theorem evenData_wf (i : Fin 4) : (Tile.Construction.Family.Select.evenData i).WF := by
  rw [← Tile.Construction.Select.WordTrace.tab_data i]
  exact (Tile.Construction.Labels.SelExhaustion.tab i).base.wf

end Tile.Construction.Select.ExitTake



end

-- source: Tile.Construction.Invariant.StationTake
section

set_option autoImplicit false

namespace Tile.Construction.Invariant.StationTake

open Tile.Geometry Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Prefix.Source

open Tile.Construction.Tower.History

open Tile.Construction.Select.Select (Row)

/-- **A TAKE source state is not keyed.**  Its source name is a `SemTake` source, while
every installed state with key id `< 4` carries one of the four live key names. -/
theorem take_source_keyed (side : Fin 4) (odd : Bool) (s : Nat) (b bp : Bool) (t : Nat)
    (hn : Tile.Construction.Select.PrefixEffect.namedTakeB s b bp t = true) :
    4 ≤ (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s := by
  obtain ⟨a, z, hs, -, -, -, hsem⟩ := Tile.Construction.Take.PrimeRecognition.namedTake_names s t b
      bp hn
  have hlt : s < 2904 := by
    have := (Array.getElem?_eq_some_iff.mp hs).1
    rwa [Tile.Construction.Family.SelectSpelling.stationStateNames_size] at this
  obtain ⟨hnD, -, -, -, hkey, hname, -⟩ := Tile.Construction.Passes.Cbp.Keys.liveKeyTables side odd
  have hsD : s < (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).n := by
      rw [hnD]; exact hlt
  by_contra hcon
  have hk : ∃ key : Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey,
      (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = key.id := by
    have h4 : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s < 4 := by omega
    rcases (by omega : (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 0 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 1 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s = 2 ∨
        (Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd).keyOf s =
            3) with h | h | h | h
    · exact ⟨.align, h⟩
    · exact ⟨.fup, h⟩
    · exact ⟨.pace, h⟩
    · exact ⟨.bterm, h⟩
  obtain ⟨key, hkid⟩ := hk
  have hidx : s = key.index := ((hkey s hsD key).mp hkid)
  have hnm : Tile.Construction.Family.SelectSpelling.stationStateNames[s]? = some key.name := by
    rw [hidx]; exact (hname key).1
  rw [hs] at hnm
  have ha : a = key.name := Option.some.inj hnm
  subst ha
  cases key <;> simp [Tile.Construction.Take.Prime.SemTake,
                  Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKey.name] at hsem

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Invariant.StationTake



end

-- source: Tile.Construction.Select.Output
section

set_option autoImplicit false

namespace Tile.Construction.Select.Output

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect

open Tile.Construction.Select.ExitTake

open Tile.Construction.Take.PrimeRecognition (step_of_canon effectPath_split step_encoding_length prefixEffectFact_even)

open Tile.Construction.Encoding.SelectionAutomaton (Act)

open Tile.Construction.Passes.Out.CarriedWord (Sym SState selectStep scanO)

open Tile.Construction.Passes.Out.CarriedWord (flagSyms segSyms recSyms recsFrom render preSyms postSyms segsOf selInMarks)

/-- **SelectPathSemantic, body part.** An option path along whole body symbols is explained by
a legal semantic run (`ARun`) whose output symbols are exactly the bits written. -/
theorem select_body_split (D : Data) (ct : SelCode) (start : Nat)
    (hFact : PrefixEffectFact D ct start) :
    ∀ (body : List Sym) (p : Ph) (q : SState) (c : Nat),
      (∀ s ∈ body, s ∈ selAlphabetF) → PhRun p body → lookupCode ct (p,sig q) = some c →
      ∀ (rest out events : List Bool) (t : Nat),
        EffectPath D namedTakeB c (body.flatMap encF ++ rest) out events t →
        ∃ (body' : List Sym) (used : List (ℕ × Act)) (q' : SState) (u : Nat)
          (o₂ e₁ e₂ : List Bool),
          ARun q body body' q' used ∧ out = body'.flatMap encF ++ o₂ ∧ events = e₁ ++ e₂ ∧
          lookupCode ct (body.foldl phStep p,sig q') = some u ∧
          EffectPath D namedTakeB u rest o₂ e₂ t := by
  intro body
  induction body with
  | nil =>
    intro p q c _ _ hc rest out events t hpath
    exact ⟨[],[],q,c,out,[],events,.nil q,rfl,rfl,hc,by simpa using hpath⟩
  | cons s body ih =>
    intro p q c halpha hph hc rest out events t hpath
    have hs : s ∈ selAlphabetF := halpha s List.mem_cons_self
    rw [List.flatMap_cons,List.append_assoc] at hpath
    obtain ⟨u1,oa,ob,ea,eb,ho,he,h₁,h₂⟩ :=
      effectPath_split (encF s) (body.flatMap encF ++ rest) c t out events hpath
    have h₁' : EffectPath D namedTakeB c ((encF s).take (encF s).length) oa ea u1 := by
      simpa only [List.take_length] using h₁
    obtain ⟨a,s',q'',hstep,hoa,-,hcode⟩ := hFact.reverse ((p,sig q),c)
      (mem_of_lookupCode hc) s hs hph.1 (encF s).length le_rfl u1 oa ea h₁'
    obtain ⟨qnext,hactual,hsig⟩ := step_of_canon q s a s' q'' hstep
    have hnext : lookupCode ct (phStep p s,sig qnext) = some u1 := by
      rw [hsig]
      exact hcode rfl
    have hout : oa = encF s' := by
      simpa only [← step_encoding_length q s s' a qnext hactual,List.take_length] using hoa
    obtain ⟨body',used,q',u,o₂,e₁,e₂,hrun,ho',he',hcode',hpath'⟩ :=
      ih (phStep p s) qnext u1 (fun z hz => halpha z (List.mem_cons_of_mem s hz)) hph.2 hnext
        rest ob eb t h₂
    refine ⟨s' :: body',liveEntry q s a ++ used,q',u,o₂,ea ++ e₁,e₂,
      .cons q s s' qnext body body' q' used a hactual hrun,?_,
      by rw [he,he',List.append_assoc],by simpa only [List.foldl_cons] using hcode',hpath'⟩
    rw [ho,hout,ho',List.flatMap_cons,List.append_assoc]

variable (code : CanonicalTargetCode 2) (hcode : code.Valid)

end Tile.Construction.Select.Output



end

-- source: Tile.Construction.Return.Take
section

set_option autoImplicit false

namespace Tile.Construction.Return.Take

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem outputPath_unique {D : Tile.Construction.Select.Select.Data} (hW : D.WF) :
    ∀ {s : Nat} {input out : List Bool} {t : Nat}, OutputPath D s input out t →
      ∀ {out' : List Bool} {t' : Nat}, OutputPath D s input out' t' → out = out' → t = t' := by
  intro s input out t h
  induction h with
  | nil s => intro out' t' h' _; cases h'; rfl
  | cons s b bs out t r hr hs hb hk h ih =>
    intro out' t' h' hout
    cases h' with
    | cons _ _ _ out₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst heq
      exact ih h₂ (List.cons.inj hout).2

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem cbpData_even {side : Fin 4} {odd : Bool} (h : odd = false) :
    Tile.Construction.Passes.Out.OutgoingSource.cbpData side odd =
        Tile.Construction.Family.Select.evenData side := by
  rw [h]; rfl

end

end Tile.Construction.Return.Take



end

-- source: Tile.Construction.Select.NoTakeOutput
section

set_option autoImplicit false

namespace Tile.Construction.Select.NoTakeOutput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect Tile.Construction.Take.PrimeRecognition

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- With functional options, fixed input and output determine the annotated events
and the final control as well as the entire row sequence. -/
theorem effectPath_unique {D : Data} (hW : D.WF) (event : Nat → Bool → Bool → Nat → Bool) :
    ∀ {s : Nat} {input out events : List Bool} {t : Nat},
      EffectPath D event s input out events t →
      ∀ {out' events' : List Bool} {t' : Nat},
        EffectPath D event s input out' events' t' → out = out' → events = events' ∧ t = t' := by
  intro s input out events t h
  induction h with
  | nil s => intro out' events' t' h' hout; cases h'; exact ⟨rfl,rfl⟩
  | cons s b bs out events t r hr hs hb hk h ih =>
    intro out' events' t' h' hout
    cases h' with
    | cons _ _ _ out₂ events₂ _ r' hr' hs' hb' hk' h₂ =>
      have hbp : r'.bp = r.bp := ((List.cons.inj hout).1).symm
      have heq := Data.row_eq_of_opts _ hW.optsFun_prop r r' hr hr'
        (hs'.trans hs.symm) (hb'.trans hb.symm) hbp
      subst r'
      obtain ⟨hev,ht⟩ := ih h₂ (List.cons.inj hout).2
      exact ⟨congrArg (List.cons (event s b r.bp r.t)) hev,ht⟩

/-- Legal steps without a semantic TAKE have the same output and successor state. -/
theorem step_plain_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (ha : semanticTake (sig q) s a = false)
    (ha' : semanticTake (sig q) s a' = false) : u = u' ∧ r = r' := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake]
  all_goals simp_all [selectStep]

/-- The first four encoded output bits are independent of the chosen legal action. -/
theorem step_four_unique
    (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r')) :
    (encF u).take 4 = (encF u').take 4 := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;> cases a' <;>
      simp_all [selectStep, selMark, encF, enc] <;>
      rcases h with ⟨rfl,rfl⟩ <;> rcases h' with ⟨rfl,rfl⟩ <;> simp [encF,enc]
  all_goals simp_all [selectStep]

/-- Every symbol has at least five encoded bits. -/
theorem encF_five (s : Sym) : 5 ≤ (encF s).length := by
  cases s <;> simp [encF, enc]

/-- Semantic prefixes preserve the observed input length in both retained histories. -/
theorem semanticPrefix_lengths {q : SState} {word : List Sym}
    {input out events : List Bool} (h : SemanticPrefix q word input out events) :
    out.length = input.length ∧ events.length = input.length := by
  induction h with
  | cut q s rest a s' q' k hk step =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_take, List.length_map, List.length_range,
      expectedEvents, he, Nat.min_eq_left hk, and_self]
  | next q s rest a s' q' input out events step tail ih =>
    have he := step_encoding_length q s s' a q' step
    simp only [List.length_append, expectedEvents, List.length_map, List.length_range,
      he, ih.1, ih.2, and_self]
  | terminal q k hk =>
    simp only [List.length_take, List.length_replicate, Nat.min_eq_left hk, and_self]

/-- A step whose successor is still untaken cannot have emitted a semantic TAKE. -/
theorem step_plain_of_next_untaken
    (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (hr : r.taken.isSome = false) : semanticTake (sig q) s a = false := by
  cases s
  case flag m em tb =>
    rcases q with ⟨b0,live,first,ord,taken⟩
    cases live <;> cases taken <;> cases m <;> cases a <;>
      simp_all [selectStep, selMark, semanticTake, sig, isTake] <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp_all
  all_goals simp only [semanticTake, Bool.and_false]

end Tile.Construction.Select.NoTakeOutput



end

-- source: Tile.Construction.Select.PostTakeOutput
section

set_option autoImplicit false

namespace Tile.Construction.Select.PostTakeOutput

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord Tile.Construction.Select.Select

open Tile.Construction.Select.PrefixEffect Tile.Construction.Take.PrimeRecognition

open Tile.Construction.Select.ExitTake Tile.Construction.Select.Output

open Tile.Construction.Select.NoTakeOutput

open Tile.Construction.Encoding.SelectionAutomaton (Act)

/-- `taken` persists along SELECT steps. -/
theorem step_taken_mono (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r)) (hq : q.taken.isSome = true) :
    r.taken.isSome = true := by
  rcases q with ⟨b0,live,first,ord,taken⟩
  obtain ⟨k, rfl⟩ := Option.isSome_iff_exists.mp hq
  cases s
  case flag m em tb =>
    cases live <;> cases m <;> cases a <;>
      simp_all [selectStep, selMark] <;>
      rcases h with ⟨rfl,rfl⟩ <;> simp_all
  all_goals (simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ :=
              h; rfl)

/-- A taken state emits no semantic TAKE. -/
theorem semanticTake_of_taken (q : SState) (s : Sym) (a : Act) (hq : q.taken.isSome = true) :
    semanticTake (sig q) s a = false := by
  simp [semanticTake, sig, hq]

/-- A semantic TAKE makes the successor taken. -/
theorem take_next_taken (q : SState) (s : Sym) (a : Act) (u : Sym) (r : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (ht : semanticTake (sig q) s a = true) : r.taken.isSome = true := by
  by_contra hn
  have hf := step_plain_of_next_untaken q s a u r h (Bool.eq_false_iff.mpr hn)
  rw [hf] at ht
  exact Bool.false_ne_true ht

/-- A semantic TAKE uses the TAKE action. -/
theorem act_of_semanticTake (g : Bool × Bool × Bool × Bool) (s : Sym) (a : Act)
    (h : semanticTake g s a = true) : a = Act.take := by
  cases a with
  | take => rfl
  | skip =>
    exfalso
    cases s with
    | flag m e t => cases m <;> simp [semanticTake, isTake] at h
    | _ => simp [semanticTake] at h

/-- Legal steps with the same semantic TAKE flag have the same output and successor. -/
theorem step_same_take_unique (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (ht : semanticTake (sig q) s a = semanticTake (sig q) s a') : u = u' ∧ r = r' := by
  cases hst : semanticTake (sig q) s a with
  | false =>
    exact step_plain_unique q s a a' u u' r r' h h' hst (ht ▸ hst)
  | true =>
    have hst' : semanticTake (sig q) s a' = true := ht ▸ hst
    have ha := act_of_semanticTake _ s a hst
    have ha' := act_of_semanticTake _ s a' hst'
    subst ha; subst ha'
    rw [h] at h'
    have := Option.some.inj h'
    simp only [Prod.mk.injEq] at this
    exact this

theorem expected_get {g : Bool × Bool × Bool × Bool} {s : Sym} {a : Act} {k j : Nat} {x : Bool}
    (h : (expectedEvents g s a k)[j]? = some x) :
    x = (decide (j = 4) && semanticTake g s a) := by
  unfold expectedEvents at h
  obtain ⟨hlt, hx⟩ := List.getElem?_eq_some_iff.mp h
  simp only [List.getElem_map, List.getElem_range] at hx
  exact hx.symm

theorem expected_four {g : Bool × Bool × Bool × Bool} {s : Sym} {a : Act} {k : Nat}
    (hk : 4 < k) : (expectedEvents g s a k)[4]? = some (semanticTake g s a) := by
  have hlen : 4 < (expectedEvents g s a k).length := by
    simp only [expectedEvents, List.length_map, List.length_range]; exact hk
  rw [List.getElem?_eq_getElem hlen]
  congr 1
  have h := expected_get (List.getElem?_eq_getElem hlen)
  simpa using h

/-- A true expected event is the TAKE event at index four; later events are plain. -/
theorem expected_after_true {g : Bool × Bool × Bool × Bool} {s : Sym} {a : Act} {k : Nat}
    {e₁ e₂ : List Bool} (h : expectedEvents g s a k = e₁ ++ true :: e₂) :
    semanticTake g s a = true ∧ ∀ e ∈ e₂, e = false := by
  have h1 : (expectedEvents g s a k)[e₁.length]? = some true := by
    rw [h, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hx := expected_get h1
  have h4 : e₁.length = 4 ∧ semanticTake g s a = true := by
    have hx' := hx.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx'
    exact hx'
  refine ⟨h4.2, ?_⟩
  intro e he
  obtain ⟨i, hi, hm⟩ := List.getElem_of_mem he
  have h2 : (expectedEvents g s a k)[e₁.length + (i+1)]? = some e := by
    rw [h, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_cons_succ, List.getElem?_eq_getElem hi, hm]
  have hy := expected_get h2
  rw [h4.1, show decide (4 + (i+1) = 4) = false from decide_eq_false (by omega)] at hy
  simpa using hy

/-- After a taken state every event is plain. -/
theorem taken_events_false {q : SState} {word : List Sym} {input out events : List Bool}
    (h : SemanticPrefix q word input out events) :
    q.taken.isSome = true → ∀ e ∈ events, e = false := by
  induction h with
  | cut q s rest a u r k hk step =>
    intro hq e he
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp he
    simp [semanticTake_of_taken q s a hq]
  | next q s rest a u r input out events step tail ih =>
    intro hq e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨n, -, rfl⟩ := List.mem_map.mp he
      simp [semanticTake_of_taken q s a hq]
    · exact ih (step_taken_mono q s a u r step hq) e he
  | terminal q k hk =>
    intro _ e he
    exact List.eq_of_mem_replicate he

/-- **At most one semantic TAKE.** Every event after a true event is plain. -/
theorem after_true_false {q : SState} {word : List Sym} {input out events : List Bool}
    (h : SemanticPrefix q word input out events) :
    ∀ {e₁ e₂ : List Bool}, events = e₁ ++ true :: e₂ → ∀ e ∈ e₂, e = false := by
  induction h with
  | cut q s rest a u r k hk step =>
    intro e₁ e₂ he
    exact (expected_after_true he).2
  | next q s rest a u r input out events step tail ih =>
    intro e₁ e₂ he
    rcases List.append_eq_append_iff.mp he with ⟨a', -, h2⟩ | ⟨c', h1, h2⟩
    · exact ih h2
    · cases c' with
      | nil =>
        exact ih (e₁ := []) (by simpa using h2.symm)
      | cons y c'' =>
        simp only [List.cons_append, List.cons.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        obtain ⟨ht, hc⟩ := expected_after_true h1
        have hz := taken_events_false tail (take_next_taken q s a u r step ht)
        intro e he
        rcases List.mem_append.mp he with he | he
        · exact hc e he
        · exact hz e he
  | terminal q k hk =>
    intro e₁ e₂ he
    have hm : true ∈ List.replicate k false := by rw [he]; simp
    exact absurd (List.eq_of_mem_replicate hm) (by decide)

/-- Two cuts of one symbol with the same events emit identical output. -/
theorem events_step_output (q : SState) (s : Sym) (a a' : Act) (u u' : Sym) (r r' : SState)
    (k : Nat)
    (h : selectStep (fun _ => a) q s = some (u,r))
    (h' : selectStep (fun _ => a') q s = some (u',r'))
    (hev : expectedEvents (sig q) s a k = expectedEvents (sig q) s a' k) :
    (encF u).take k = (encF u').take k := by
  by_cases hk : k ≤ 4
  · have h4 := step_four_unique q s a a' u u' r r' h h'
    calc
      (encF u).take k = ((encF u).take 4).take k := by
        simp only [List.take_take, Nat.min_eq_left hk]
      _ = ((encF u').take 4).take k := congrArg (fun x : List Bool => x.take k) h4
      _ = (encF u').take k := by simp only [List.take_take, Nat.min_eq_left hk]
  · have h4 := congrArg (fun l : List Bool => l[4]?) hev
    rw [expected_four (by omega), expected_four (by omega)] at h4
    obtain ⟨heq, -⟩ := step_same_take_unique q s a a' u u' r r' h h' (Option.some.inj h4)
    rw [heq]

/-- **Equal events, equal output.** Semantic prefixes of one word with equal observed
lengths and equal event lists have equal output. -/
theorem semanticPrefix_events_output_unique_length
    {q : SState} {word : List Sym} {input₁ input₂ out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : SemanticPrefix q word input₁ out₁ ev₁)
    (h₂ : SemanticPrefix q word input₂ out₂ ev₂)
    (hlen : input₁.length = input₂.length) (hev : ev₁ = ev₂) :
    out₁ = out₂ := by
  induction h₁ generalizing input₂ out₂ ev₂ with
  | cut q s rest a u r k hk step =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      subst k'
      exact events_step_output q s a a' u u' r r' k step step' hev
    | next _ _ _ a' u' r' input out events step' tail =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have he0 : events = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).2.trans hi0)
      rw [he0, List.append_nil, ← hkfull] at hev
      have he := events_step_output q s a a' u u' r r' k step step' hev
      have hu' := step_encoding_length q s u' a' r' step'
      have hright : (encF u').take k = encF u' := by
        rw [hkfull, ← hu', List.take_length]
      rw [hright] at he
      simpa only [ho0, List.append_nil] using he
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u = Sym.E := by
        have hh := step
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u
      rw [he]
  | next q s rest a u r input out events step tail ih =>
    cases h₂ with
    | cut _ _ _ a' u' r' k hk step' =>
      have hkfull : k = (encF s).length := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have hi0 : input.length = 0 := by
        simp only [List.length_take, Nat.min_eq_left hk, List.length_append] at hlen
        omega
      have ho0 : out = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).1.trans hi0)
      have he0 : events = [] := List.length_eq_zero_iff.mp
        ((semanticPrefix_lengths tail).2.trans hi0)
      rw [he0, List.append_nil, hkfull] at hev
      have he := events_step_output q s a a' u u' r r' (encF s).length step step' hev
      have hu := step_encoding_length q s u a r step
      have hleft : (encF u).take (encF s).length = encF u := by
        rw [← hu, List.take_length]
      rw [hleft] at he
      rw [ho0, List.append_nil, he, hkfull]
    | next _ _ _ a' u' r' input' out' events' step' tail' =>
      have hsplit := List.append_inj hev (by simp only [expectedEvents, List.length_map,
        List.length_range])
      obtain ⟨hE, hev'⟩ := hsplit
      have h4 := congrArg (fun l : List Bool => l[4]?) hE
      have h5 := encF_five s
      rw [expected_four (by omega), expected_four (by omega)] at h4
      obtain ⟨hu, hr⟩ := step_same_take_unique q s a a' u u' r r' step step' (Option.some.inj h4)
      subst u'
      subst r'
      have htlen : input.length = input'.length := by
        simpa only [List.length_append, Nat.add_left_cancel_iff] using hlen
      rw [ih tail' htlen hev']
    | terminal _ k hk =>
      cases tail
  | terminal q k hk =>
    cases h₂ with
    | cut _ _ _ a' u' r' k' hk' step' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      have hu : u' = Sym.E := by
        have hh := step'
        simp only [selectStep, Option.some.injEq, Prod.mk.injEq] at hh
        exact hh.1.symm
      subst u'
      rw [he]
    | next _ _ _ _ _ _ _ _ _ _ tail' => cases tail'
    | terminal _ k' hk' =>
      have he : k = k' := by
        simpa only [List.length_take, Nat.min_eq_left hk, Nat.min_eq_left hk'] using hlen
      rw [he]

theorem hsel_events_output_unique
    {body : List Sym} {input out₁ out₂ ev₁ ev₂ : List Bool}
    (h₁ : HselSemanticPrefix body input out₁ ev₁)
    (h₂ : HselSemanticPrefix body input out₂ ev₂) (hev : ev₁ = ev₂) : out₁ = out₂ := by
  cases h₁ with
  | empty => cases h₂; rfl
  | header input₁ out₁' ev₁' tail₁ =>
    cases h₂ with
    | header input₂ out₂' ev₂' tail₂ =>
      congr 1
      exact semanticPrefix_events_output_unique_length tail₁ tail₂ rfl (List.cons.inj hev).2

theorem hsel_after_true {body : List Sym} {input out events : List Bool}
    (h : HselSemanticPrefix body input out events) {e₁ e₂ : List Bool}
    (he : events = e₁ ++ true :: e₂) : ∀ e ∈ e₂, e = false := by
  cases h with
  | empty => cases e₁ <;> simp at he
  | header input out' ev tail =>
    cases e₁ with
    | nil => simp at he
    | cons y e₁' =>
      simp only [List.cons_append, List.cons.injEq] at he
      exact after_true_false tail he.2

variable {code : CanonicalTargetCode 2} (hcode : code.Valid)

/-- Two option paths of the even SELECT table on one prefix of an encoded word with the
same event list have the same output and final control. -/
theorem even_events_output_unique
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {input out₁ out₂ ev₁ ev₂ : List Bool} {t₁ t₂ : Nat}
    (hpre : input <+: v)
    (h₁ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₁ ev₁ t₁)
    (h₂ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out₂ ev₂ t₂)
    (hev : ev₁ = ev₂) :
    out₁ = out₂ ∧ t₁ = t₂ := by
  obtain ⟨_, dig, cb, probe, hfr, hw, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  have hword : input <+: true :: (body ++ [Sym.E]).flatMap encF := by
    rw [← hv']; exact hpre
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hfact := prefixEffectFact_even side
  have hs₁ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₁ ev₁ t₁ hword h₁
  have hs₂ := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out₂ ev₂ t₂ hword h₂
  have hout := hsel_events_output_unique hs₁ hs₂ hev
  exact ⟨hout, Tile.Construction.Return.Take.outputPath_unique
    (Tile.Construction.Select.ExitTake.evenData_wf side) h₁.output h₂.output hout⟩

/-- On an option path of the even SELECT table, every event after a true event is plain. -/
theorem even_after_true
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {input out ev : List Bool} {t : Nat} (hpre : input <+: v)
    (h : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 input out ev t)
    {e₁ e₂ : List Bool} (he : ev = e₁ ++ true :: e₂) : ∀ e ∈ e₂, e = false := by
  obtain ⟨_, dig, cb, probe, hfr, hw, hv⟩ := hEnc
  let cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe
  let body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv, Tile.Construction.Select.Payload.rowWord, render_eq_rowF]
    rfl
  have hword : input <+: true :: (body ++ [Sym.E]).flatMap encF := by
    rw [← hv']; exact hpre
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hfact := prefixEffectFact_even side
  have hs := hsel_prefix_effect (Tile.Construction.Family.Select.evenData side) (evenCode side) 3
      hfact
    body halpha hph hfin input out ev t hword h
  exact hsel_after_true hs he

/-- **No fresh choice after the TAKE.** Two option paths of the even SELECT table on the
same prefix of an encoded word, both extending the same TAKE prefix `T` (whose events end
with the TAKE event), have the same output and final control. -/
theorem post_take_unique
    (side : Fin 4) (W : Nat) (v : List Bool) (p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W v p s)
    {k : Nat} {T E : List Bool} {tT : Nat}
    (hT : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take (k+1)) T
        (E ++ [true]) tT)
    {n : Nat} (hkn : k + 1 ≤ n) (hn : n ≤ v.length)
    {o₁ o₂ ev₁ ev₂ : List Bool} {t₁ t₂ : Nat}
    (h₁ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take n) o₁ ev₁
        t₁)
    (h₂ : EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take n) o₂ ev₂
        t₂)
    (hp₁ : T <+: o₁) (hp₂ : T <+: o₂) : o₁ = o₂ ∧ t₁ = t₂ := by
  have hW := Tile.Construction.Select.ExitTake.evenData_wf side
  have hsplit : v.take n = v.take (k+1) ++ (v.drop (k+1)).take (n - (k+1)) := by
    conv_lhs => rw [show n = (k+1) + (n - (k+1)) by omega, List.take_add]
  have hTlen : T.length = k + 1 := by
    rw [hT.lengths.1, List.length_take]; omega
  have key : ∀ {o ev : List Bool} {t : Nat},
      EffectPath (Tile.Construction.Family.Select.evenData side) namedTakeB 3 (v.take n) o ev t →
          T <+: o →
      ∃ g, ev = E ++ true :: g ∧ ∀ e ∈ g, e = false := by
    intro o ev t h hp
    have h' := h
    rw [hsplit] at h'
    obtain ⟨u, a₁, a₂, f₁, f₂, ho, he, P₁, P₂⟩ := effectPath_split _ _ _ _ _ _ h'
    have hlen₁ : a₁.length = k + 1 := by
      rw [P₁.lengths.1, List.length_take]; omega
    obtain ⟨tl, htl⟩ := hp
    rw [ho] at htl
    have ha : T = a₁ := (List.append_inj htl (hTlen.trans hlen₁.symm)).1
    have hf : f₁ = E ++ [true] :=
      (effectPath_unique hW namedTakeB P₁ hT ha.symm).1
    have hev : ev = E ++ true :: f₂ := by rw [he, hf]; simp
    exact ⟨f₂, hev, even_after_true hcode side W v p s hEnc (List.take_prefix n v) h hev⟩
  obtain ⟨g₁, he₁, hz₁⟩ := key h₁ hp₁
  obtain ⟨g₂, he₂, hz₂⟩ := key h₂ hp₂
  have hl₁ := h₁.lengths.2
  have hl₂ := h₂.lengths.2
  have hglen : g₁.length = g₂.length := by
    rw [he₁] at hl₁; rw [he₂] at hl₂
    simp only [List.length_append, List.length_cons] at hl₁ hl₂
    omega
  have hg : g₁ = g₂ := by
    rw [List.eq_replicate_iff.mpr ⟨rfl, hz₁⟩, List.eq_replicate_iff.mpr ⟨rfl, hz₂⟩, hglen]
  exact even_events_output_unique hcode side W v p s hEnc (List.take_prefix n v) h₁ h₂
    (by rw [he₁, he₂, hg])

/-- **The control before the last input bit is keyed.** -/
theorem last_keyed (i : Fin 4) (dig : Bool × Bool) (cb : List (List (Bool × Bool)))
    (probe : List Bool) (p : ℕ) (s : Fin 4)
    (hfr : Framed (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb
        probe))
    (v : List Bool) (hv : v = Tile.Construction.Select.Payload.rowWord code hcode dig cb probe p s)
    (L : Nat) (hL : L + 1 = v.length) (out events : List Bool) (u : Nat)
    (hpath : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 (v.take L) out
        events u) :
    4 ≤ (Tile.Construction.Family.Select.evenData i).keyOf u := by
  set cc := Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig cb probe with
      hcc
  set body := rowF cc (selInMarks (p,s))
  have hv' : v = true :: (body ++ [Sym.E]).flatMap encF := by
    rw [hv,Tile.Construction.Select.Payload.rowWord,render_eq_rowF]
    rfl
  obtain ⟨hph,hfin⟩ := render_phRun cc hfr (selInMarks (p,s)) rfl
  have halpha := rowF_sel cc (p,s)
  have hFact := prefixEffectFact_even i
  have hE : (encF Sym.E).length = 6 := rfl
  have hflat : (body ++ [Sym.E]).flatMap encF = body.flatMap encF ++ encF Sym.E := by
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  have hlen : v.length = 1 + ((body.flatMap encF).length + 6) := by
    rw [hv',hflat,List.length_cons,List.length_append,hE]; omega
  have hLv : L = 1 + ((body.flatMap encF).length + 5) := by omega
  have htake : v.take L = true :: (body.flatMap encF ++ (encF Sym.E).take 5) := by
    rw [hv',hflat,hLv,Nat.add_comm 1,List.take_succ_cons]
    congr 1
    rw [List.take_append,List.take_of_length_le (by omega),Nat.add_sub_cancel_left]
  rw [htake] at hpath
  cases hpath with
  | cons _ _ _ out' events' _ r0 hr0 hs0 hb0 hk0 hrest =>
    have hhead : EffectPath (Tile.Construction.Family.Select.evenData i) namedTakeB 3 [true] [r0.bp]
        [namedTakeB 3 true r0.bp r0.t] r0.t :=
      .cons 3 true [] [] [] r0.t r0 hr0 hs0 hb0 hk0 (.nil r0.t)
    obtain ⟨-,-,hcode0⟩ := hFact.header_reverse r0.t [r0.bp] [namedTakeB 3 true r0.bp r0.t] hhead
    obtain ⟨body',used,q',u',o₂,e₁,e₂,hrun,ho,-,hcode',hE5⟩ :=
      select_body_split _ _ _ hFact body ph0 Tile.Construction.Select.Select.Data.q0 r0.t halpha hph
          hcode0
        ((encF Sym.E).take 5) out' events' u hrest
    rw [hfin] at hcode'
    have hx := mem_of_lookupCode hcode'
    exact terminal_active _ _ _ (treeOK_even i) (prefixLocalCheck_even i) _ hx rfl 5
      (by rw [hE]; omega) o₂ e₂ u hE5

end Tile.Construction.Select.PostTakeOutput



end

-- source: Tile.Construction.Transport.SenderPrime
section

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderPrime

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.CarriedWord (Content Marks render stage selInMarks outMarks outSide digVal pfxMarks sTarget)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (Certificate Valid)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The pristine counters have the native width. -/
theorem seedCB_widths (n : ℕ) :
    ∀ x ∈ Tile.Construction.Seed.MacroSeedWord.seedCB n, x.length =
        (Tile.Construction.Model.Scale.widths n).1 := by
  intro x hx
  simp only [Tile.Construction.Seed.MacroSeedWord.seedCB, List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  simp

/-- `Framed` does not read the digits. -/
theorem framed_seed (dig : Bool × Bool) :
    Tile.Construction.Select.Select.Framed
        (Tile.Construction.Select.CarriedWordSelection.codeContent code hcode dig
      (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
          (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)) := by
  have h := Tile.Construction.Seed.Input.seed_framed code hcode code.tiles.length
  exact ⟨h.1, h.2.1, h.2.2⟩

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

end

end Tile.Construction.Transport.SenderPrime



end

-- source: Tile.Construction.Select.Tail
section

set_option autoImplicit false

namespace Tile.Construction.Select.Tail

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData CbpColumn WordVersion)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

section Generic

variable {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}

theorem colTrace_prefix (exit : CbpExit word side odd start) (c : Nat) (hc : c < word.bits.length) :
    (colTrace exit c hc).writtenPrefix = exit.output.take c :=
  (Classical.choose_spec (col_exists exit c hc)).1

theorem colTrace_keyed (exit : CbpExit word side odd start) (c : Nat)
    (hc : c + 1 < word.bits.length) :
    4 ≤ (cbpData side odd).keyOf (colTrace exit c (by omega)).state :=
  (Classical.choose_spec (col_exists exit c (by omega))).2.2 hc

variable (hW : (cbpData side odd).WF)

include hW

end Generic

section Selection

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Intake.SourceSelection

theorem sel_wf (sel : SourceSelection cert x u) :
    (cbpData sel.role.side sel.role.odd).WF := by
  rw [sel.even]
  exact Tile.Construction.Select.ExitTake.evenData_wf sel.role.side

theorem take_keyed (sel : SourceSelection cert x u) :
    4 ≤ (cbpData sel.role.side sel.role.odd).keyOf sel.role.trace.state := by
  rw [← sel.role.trace.source_eq]
  exact Tile.Construction.Invariant.StationTake.take_source_keyed sel.role.side sel.role.odd _ _ _ _
      sel.is_take.2

theorem take_prefix (sel : SourceSelection cert x u) :
    sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] =
      sel.exit.output.take (sel.role.column.val + 1) := by
  obtain ⟨tl, htl⟩ := sel.exit_prefix
  have hlen : (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp]).length =
      sel.role.column.val + 1 := by
    rw [List.length_append, sel.role.trace.path.length, List.length_take]
    simp only [List.length_singleton]
    have := sel.role.column.isLt
    omega
  rw [← htl, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

end Selection

end

end Tile.Construction.Select.Tail



end

-- source: Tile.Construction.Select.StationSamePath
section

set_option autoImplicit false

namespace Tile.Construction.Select.StationSamePath

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn)

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB effectPath_of_outputPath)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem take_effect {cert : LineageCertificate code hcode hseed G alpha}
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) :
    ∃ E, EffectPath (Tile.Construction.Family.Select.evenData sel.role.side) namedTakeB 3
      (sel.role.word.bits.take (sel.role.column.val + 1))
      (sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp]) (E ++ [true])
      sel.role.trace.row.t := by
  have hD := Tile.Construction.Return.Take.cbpData_even (side := sel.role.side) sel.even
  obtain ⟨E, hE⟩ := effectPath_of_outputPath namedTakeB sel.role.trace.path
  have hstep : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB
      sel.role.trace.state [sel.role.word.bits[sel.role.column.val]'sel.role.column.isLt]
      [sel.role.trace.row.bp]
      [namedTakeB sel.role.trace.state
          (sel.role.word.bits[sel.role.column.val]'sel.role.column.isLt)
        sel.role.trace.row.bp sel.role.trace.row.t] sel.role.trace.row.t :=
    .cons _ _ [] [] [] _ sel.role.trace.row sel.role.trace.row_mem sel.role.trace.source_eq
      sel.role.trace.read_eq (Tile.Construction.Select.Tail.take_keyed sel) (.nil _)
  have hev : namedTakeB sel.role.trace.state
      (sel.role.word.bits[sel.role.column.val]'sel.role.column.isLt)
      sel.role.trace.row.bp sel.role.trace.row.t = true := by
    rw [← sel.role.trace.source_eq, ← sel.role.trace.read_eq]
    exact sel.is_take.2
  have h := hE.append hstep
  rw [← List.take_succ_eq_append_getElem sel.role.column.isLt, hev, hD] at h
  exact ⟨E, h⟩

/-- **A station of a later column has the continuation's row.** -/
theorem later_row_eq_proof (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (col : Fin sel.role.word.bits.length)
    (tr : Tile.Construction.Prefix.Source.SelectColumn sel.role.side sel.role.odd sel.role.word.bits
        col)
    (hcol : sel.role.column.val < col.val)
    (hT : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+: tr.writtenPrefix) :
    tr.row = (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row := by
  have hD := Tile.Construction.Return.Take.cbpData_even (side := sel.role.side) sel.even
  have hW := Tile.Construction.Select.Tail.sel_wf sel
  have hcc : sel.role.column.val + 1 ≤ col.val := hcol
  have hcl := col.isLt
  have hEncP : Tile.Construction.Select.Payload.Encodes code hcode
      (Tile.Construction.Model.Scale.widths code.tiles.length).1
      sel.role.word.bits sel.p sel.s :=
    ⟨sel.hp, sel.dig, Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length,
      Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length,
      Tile.Construction.Transport.SenderPrime.framed_seed sel.dig,
          Tile.Construction.Transport.SenderPrime.seedCB_widths code.tiles.length,
      sel.input⟩
  obtain ⟨E, hTP⟩ := take_effect sel
  have hTo : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] =
      sel.exit.output.take (sel.role.column.val + 1) := Tile.Construction.Select.Tail.take_prefix
          sel
  have hpct : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+:
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).writtenPrefix := by
    rw [Tile.Construction.Select.Tail.colTrace_prefix, hTo,
      show sel.exit.output.take (sel.role.column.val + 1) =
          (sel.exit.output.take col.val).take (sel.role.column.val + 1) by
        rw [List.take_take]; congr 1; omega]
    exact List.take_prefix _ _
  -- the written prefixes and controls agree
  obtain ⟨e₁, h₁⟩ := effectPath_of_outputPath namedTakeB tr.path
  obtain ⟨e₂, h₂⟩ := effectPath_of_outputPath namedTakeB
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).path
  rw [hD] at h₁ h₂
  obtain ⟨hwp, hst⟩ := Tile.Construction.Select.PostTakeOutput.post_take_unique hcode sel.role.side
      _ sel.role.word.bits
    sel.p sel.s hEncP hTP (n := col.val) (by omega) (le_of_lt col.isLt) h₁ h₂ hT hpct
  -- the canonical control is keyed
  have hkey : 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).state := by
    by_cases hlast : col.val + 1 < sel.role.word.bits.length
    · exact Tile.Construction.Select.Tail.colTrace_keyed sel.exit col.val hlast
    · rw [hD]
      exact Tile.Construction.Select.PostTakeOutput.last_keyed hcode sel.role.side sel.dig
        (Tile.Construction.Seed.MacroSeedWord.seedCB code.tiles.length)
            (Tile.Construction.Seed.MacroSeedWord.seedProbe code.tiles.length)
        sel.p sel.s (Tile.Construction.Transport.SenderPrime.framed_seed sel.dig) sel.role.word.bits
            sel.input col.val (by omega) _ _ _ h₂
  have hkey₁ : 4 ≤ (cbpData sel.role.side sel.role.odd).keyOf tr.state := by
    rw [hst]; exact hkey
  -- one keyed step further fixes the written bit
  have hs₁ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB tr.state
      [sel.role.word.bits[col.val]'col.isLt] [tr.row.bp]
          [namedTakeB tr.state (sel.role.word.bits[col.val]'col.isLt) tr.row.bp tr.row.t]
      tr.row.t :=
    .cons _ _ [] [] [] _ tr.row tr.row_mem tr.source_eq tr.read_eq hkey₁ (.nil _)
  have hs₂ : EffectPath (cbpData sel.role.side sel.role.odd) namedTakeB
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).state
      [sel.role.word.bits[col.val]'col.isLt] [(Tile.Construction.Select.Tail.colTrace sel.exit
          col.val col.isLt).row.bp] [namedTakeB (Tile.Construction.Select.Tail.colTrace sel.exit
          col.val col.isLt).state (sel.role.word.bits[col.val]'col.isLt)
          (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row.bp
          (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row.t]
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row.t :=
    .cons _ _ [] [] [] _ (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row
        (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row_mem
        (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).source_eq
        (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).read_eq hkey (.nil _)
  obtain ⟨e₁', h₁'⟩ := effectPath_of_outputPath namedTakeB tr.path
  obtain ⟨e₂', h₂'⟩ := effectPath_of_outputPath namedTakeB
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).path
  have g₁ := h₁'.append hs₁
  have g₂ := h₂'.append hs₂
  rw [← List.take_succ_eq_append_getElem col.isLt, hD] at g₁ g₂
  obtain ⟨hout, -⟩ := Tile.Construction.Select.PostTakeOutput.post_take_unique hcode sel.role.side _
      sel.role.word.bits
    sel.p sel.s hEncP hTP (n := col.val + 1) (by omega) col.isLt g₁ g₂
    (hT.trans (List.prefix_append _ _)) (hpct.trans (List.prefix_append _ _))
  rw [hwp] at hout
  have hbp : tr.row.bp = (Tile.Construction.Select.Tail.colTrace sel.exit col.val
      col.isLt).row.bp := List.singleton_inj.mp (List.append_cancel_left hout)
  exact Tile.Construction.Select.Select.Data.row_eq_of_opts _ hW.optsFun_prop
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row tr.row
      (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row_mem
    tr.row_mem (by rw [tr.source_eq, (Tile.Construction.Select.Tail.colTrace sel.exit col.val
        col.isLt).source_eq, hst]) (by rw [tr.read_eq, (Tile.Construction.Select.Tail.colTrace
        sel.exit col.val col.isLt).read_eq]) hbp

end

end Tile.Construction.Select.StationSamePath



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Select in
open Tile.Construction.Select.StationSamePath in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Blocks in
open Tile.Simulation in
open Tile.Construction.Tower.History in
open Tile.Construction.Prefix.Source in
open Tile.Construction.Passes.Cbp.Adm0 in
open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData CbpColumn) in
open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB) in
theorem solution :
    ∀ {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1} {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State} (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (col : Fin sel.role.word.bits.length)
    (tr : Tile.Construction.Prefix.Source.SelectColumn sel.role.side sel.role.odd sel.role.word.bits
        col)
    (hcol : sel.role.column.val < col.val)
    (hT : sel.role.trace.writtenPrefix ++ [sel.role.trace.row.bp] <+: tr.writtenPrefix),
    tr.row = (Tile.Construction.Select.Tail.colTrace sel.exit col.val col.isLt).row :=
  @Tile.Construction.Select.StationSamePath.later_row_eq_proof
end
