-- Prove2me | solution 2 for DynApproxIdx.Main.EditSupport21At.editSupport21_of_actualBodies21
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-16T16:00:53.835145+00:00
-- url     : https://prove2.me/submissions/34e2f279-21fa-4717-b1c3-272da6c429a8

import Definitions.hex_57.hex_9d.Def_DynApproxIdx_Main_ActualBodies19
import Definitions.hex_cb.hex_e2.Def_DynApproxIdx_Main_ActualBodies21
import Definitions.hex_01.hex_55.Def_DynApproxIdx_Main_D02Assembly21At
import Theorems.hex_7b.hex_5e.Thm_DynApproxIdx_Main_native_good_empty_live_seed
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame
import Theorems.hex_84.hex_b2.Thm_DynApproxIdx_Main_native_rejected_live_frame
import Theorems.hex_c4.hex_4a.Thm_DynApproxIdx_Main_native_parse_levels_no_letter_frame
import Theorems.hex_bb.hex_70.Thm_DynApproxIdx_Main_native_transport_signature_reachable_records
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice
import Theorems.hex_2b.hex_65.Thm_DynApproxIdx_Main_measured_splice_repair_schedule
import Theorems.hex_d5.hex_1e.Thm_DynApproxIdx_Main_native_commit_fixed_scale_operation
import Theorems.hex_dc.hex_17.Thm_DynApproxIdx_Main_native_fallback_fits
import Theorems.hex_ff.hex_59.Thm_DynApproxIdx_Main_SplitLedgerPersistence_uniformImage_persistent
import Mathlib.Util.PrintSorries

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

/-!
# The edit half of D02 at the repaired 19 certificate (split form)

`results/submit/SolEditSupport18At.lean` -- the accepted exponent-four edit
half -- with its certificate consumed at the **published** 19 layer
`Definitions.Def_DynApproxIdx_Main_ActualBodies19`, i.e. at

  `Wave24Edit.ActualBodiesAt19 = FirstActualBodiesAt19 ∧ NonemptyActualBodiesAt19`

with the repaired `Wave24Edit.DirectoryReserve19` (the step limit charged to the
clock budget, the step limit plus the cell slack to the space budget) in place of
`directory + slack ≤ nativeDirectoryEnvelope17 s`.

Why the 19 layer and not the 18 one: wave 23/24 proved that the 18 field compares
a step limit with a cell allowance and that no published supplier can inhabit it
(`results/FINDING-24.md`), and that the 18 certificate's count/index pair
`cellsIn … ≤ n·growthBudget17` with `n < σ.length` is jointly unsatisfiable at a
one-operation workload (`results/FINDING-25.md`).  The split certificate is the
repair, and this file consumes *both* branches:

* the **empty-history** branch has no `n` and no counted-cell conjunct, so its
  room comes from the image itself (`reachableCountingImage` gives
  `FrameCellBound (initialCells 0 s)`, hence `usedCells ≤ initialCells + 129`);
* the **nonempty-history** branch carries the counting conjunct and the index
  witness, and is consumed exactly as the 18 adapter consumes them.

The only `sorry`s below are the local reconstructions of platform theorems, all
Proved on the platform (the same nine the accepted 18 edit submission cites).
This is a reduction from actual native bodies: it does not construct them and it
does not claim the mission target.
-/

/-!
The edit half of D02 at the corrected clock parameters: exponent four and
`K = max C₀ 10^24`.

The first part is the verified exponent-three edit submission
`SolEditSupport17At.lean` unchanged, except that its `solution` is renamed
`solution17`.  The second part is the exponent-four layer: the two resource
relaxations `K17*s*F*L^3 ≤ K18*s*F*L^4` and `K17*(F+q)*L^3 ≤ K18*(F+q)*L^4`,
the relaxed three-stage body, the two D10 suppliers at the new constant, and the
adapter `ActualBodiesAt18 → EditSupport 2 4 …`.

This is a reduction from actual native bodies; it does not construct them and
does not claim the mission target.
-/

/-!
Platform-only D09/D10 reduction at the E17 parameters.  The final theorem is
`editSupport17_of_actualBodies`; it does not construct `ActualBodiesAt17` and
is not a proof of `UniformSupport`.  All proof components below are flattened
from the accepted waves; the six discarded alternative-image/run modules are
not imported or inlined.
-/

namespace DynApproxIdx.Main.FixedScaleInterface

open DynBrooks


lemma k_le_logb_of_restricted {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) : (k : ℝ) ≤ Real.logb 2 s := by
  have hs : (2 : ℕ) ^ k ≤ s := hσ.2.1
  have hsreal : (2 : ℝ) ^ k ≤ (s : ℝ) := by exact_mod_cast hs
  have h := (Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity : (0 : ℝ) < 2 ^ k) hsreal)
  simpa [Real.logb_pow] using h


lemma one_le_logb_of_restricted {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) : 1 ≤ Real.logb 2 s := by
  have h := k_le_logb_of_restricted hσ
  exact le_trans (by exact_mod_cast hk) h


lemma factorial_le_logb_pow {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) :
    (Nat.factorial k : ℝ) ≤ (Real.logb 2 s) ^ k := by
  have hkL : (k : ℝ) ≤ Real.logb 2 s := k_le_logb_of_restricted hσ
  calc
    (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
      exact_mod_cast Nat.factorial_le_pow k
    _ ≤ (Real.logb 2 s) ^ k := by gcongr

/-- For `c = 2`, the fixed-scale factor is at least `2^k`, uniformly in the
operation sequence. -/


lemma two_pow_le_factor {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) :
    (2 : ℝ) ^ k ≤ 2 ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) := by
  have hfact := factorial_le_logb_pow hσ
  have hpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hpos]
  exact mul_le_mul_of_nonneg_left hfact (by positivity)


lemma one_le_factor {k s : ℕ} {σ : List Op}
    (hσ : RestrictedSeq k s σ) :
    1 ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) := by
  exact le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (two_pow_le_factor hσ)


end DynApproxIdx.Main.FixedScaleInterface


namespace DynApproxIdx.Main.NativeFixedScaleQuery

open DynApproxIdx.Main


theorem factorial_le_pow_pred : ∀ {k : ℕ}, 1 ≤ k → Nat.factorial k ≤ k ^ (k - 1)
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
      change (k + 2) * Nat.factorial (k + 1) ≤ (k + 2) ^ (k + 1)
      have ih : Nat.factorial (k + 1) ≤ (k + 1) ^ k :=
        factorial_le_pow_pred (by omega)
      calc
        (k + 2) * Nat.factorial (k + 1) ≤ (k + 2) * ((k + 1) ^ k) :=
          Nat.mul_le_mul_left _ ih
        _ ≤ (k + 2) * ((k + 2) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) k)
        _ = (k + 2) ^ (k + 1) := by ring


theorem two_pow_mul_log_le_factor {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    let L := Real.logb 2 s
    (2 : ℝ) ^ k * L ≤ (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ) := by
  dsimp only
  have hkL := FixedScaleInterface.k_le_logb_of_restricted hσ
  have hfacNat := factorial_le_pow_pred hk
  have hfac : (Nat.factorial k : ℝ) ≤ (Real.logb 2 s) ^ (k - 1) := by
    calc
      (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ (k - 1) := by exact_mod_cast hfacNat
      _ ≤ (Real.logb 2 s) ^ (k - 1) := by gcongr
  have hL1 := FixedScaleInterface.one_le_logb_of_restricted hk hσ
  have hL0 : 0 ≤ Real.logb 2 s := by linarith
  have hfacL : (Nat.factorial k : ℝ) * Real.logb 2 s ≤
      (Real.logb 2 s) ^ k := by
    calc
      (Nat.factorial k : ℝ) * Real.logb 2 s ≤
          (Real.logb 2 s) ^ (k - 1) * Real.logb 2 s :=
        mul_le_mul_of_nonneg_right hfac hL0
      _ = (Real.logb 2 s) ^ (k - 1 + 1) := (pow_succ _ _).symm
      _ = (Real.logb 2 s) ^ k := by congr 1; omega
  have hfacpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  rw [le_div_iff₀ hfacpos]
  calc
    (2 : ℝ) ^ k * Real.logb 2 s * (Nat.factorial k : ℝ) =
        (2 : ℝ) ^ k * ((Nat.factorial k : ℝ) * Real.logb 2 s) := by ring
    _ ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k :=
      mul_le_mul_of_nonneg_left hfacL (by positivity)


end DynApproxIdx.Main.NativeFixedScaleQuery

/-!
Publication flattening for the reachable split-ledger image.

Only platform `Definitions` and `Theorems` modules are imported.  The six
 discarded alternative-image/raw-run modules in the original import closure
 (`RichInvariant`, `StagedRich`, `RichRepaired`, `TextInvariant`,
 `DispatchSupport`, and `EditRun`) are not in this dependency graph.  The
 declarations below are the exact frame, cell, arithmetic, initialization,
 persistence and dispatch lemmas used by the final reachable image.

The exported `solution` packages persistence with the final dispatcher bound.
 It does not claim an edit/query RunHandler or the mission target.
-/

namespace DynApproxIdx.Main.NativeGoodHandlerCoreGlue

open DynBrooks
open NativeNumericFormation (Pass)
open FixedScaleController (directory levels arenaSize firstSource)
open RangeTree.RAM (cap)

def alternatingOps (j : ℕ) : FragmentPass := if j % 2 = 0 then .runs else .half ∅

@[simp] theorem alternatingOps_kind (j : ℕ) :
    NativeParseInfo.kind (alternatingOps j) = if j % 2 = 0 then .runs else .pairs := by
  unfold alternatingOps
  split <;> rfl

theorem clog_two_le_self (s : ℕ) : Nat.clog 2 s ≤ s :=
  (Nat.clog_le_iff_le_pow (by omega)).2 (Nat.le_of_lt Nat.lt_two_pow_self)

end DynApproxIdx.Main.NativeGoodHandlerCoreGlue

namespace DynApproxIdx.Main.NativeFixedScaleQuery

/-- Elementary two-sided bounds for a fold by `max`, flattened from the only
first-phase helper used by the capacity proof. -/
lemma foldl_max_bounds : ∀ (l : List ℕ) (a : ℕ),
    a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a
  | [], a => by simp
  | y :: ys, a => by
      have h := foldl_max_bounds ys (max a y)
      refine ⟨le_trans (Nat.le_max_left _ _) h.1, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact le_trans (Nat.le_max_right _ _) h.1
      · exact h.2 x hx

end DynApproxIdx.Main.NativeFixedScaleQuery


/- Pruned from results/submit/SolHistorySequence.lean, lines 122-445. -/

namespace DynApproxIdx.Main.Wave12Counting.Arithmetic

open DynBrooks
open FixedScaleController (arenaSize)
open NativeFallbackImage (spliceBound)
open Wave12Counting
open Wave12Edit (historyNameBound historyRoomBudget)

lemma foldl_max_le_of_forall : ∀ (l : List ℕ) (a b : ℕ),
    a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b
  | [], a, b, ha, _ => by simpa using ha
  | x :: xs, a, b, ha, h => by
      apply foldl_max_le_of_forall xs (max a x) b
      · exact max_le ha (h x (by simp))
      · intro y hy
        exact h y (by simp [hy])

lemma nat_le_two_pow : ∀ k : ℕ, k ≤ 2 ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := nat_le_two_pow k
      have hp : 0 < 2 ^ k := pow_pos (by omega) _
      rw [pow_succ]
      omega

lemma op_apply_length_le (o : Op) (T : List ℕ) : (o.apply T).length ≤ T.length + 1 := by
  cases o with
  | ins p x =>
      have hlength : (T.take p).length + (T.drop p).length = T.length := by
        rw [← List.length_append, List.take_append_drop]
      simp only [Op.apply, List.length_append, List.length_cons]
      omega
  | del p => exact (List.length_eraseIdx_le T p).trans (Nat.le_add_right _ _)
  | qry κ P => simp [Op.apply]

lemma apply_textAt_succ_local {σ : List Op} {i : ℕ} {o : Op} (hop : σ[i]? = some o) :
    o.apply (textAt σ i) = textAt σ (i + 1) := by
  rw [textAt, textAt, List.take_add_one, hop]
  simp

lemma textAt_length_le_index (σ : List Op) (i : ℕ) : (textAt σ i).length ≤ i := by
  induction i with
  | zero => simp [textAt]
  | succ i ih =>
      by_cases hi : i < σ.length
      · have hop : σ[i]? = some σ[i] := List.getElem?_eq_getElem hi
        have hnext := apply_textAt_succ_local hop
        rw [← hnext]
        exact (op_apply_length_le _ _).trans (by omega)
      · have hlen : σ.length ≤ i := Nat.le_of_not_gt hi
        have htake : σ.take (i + 1) = σ.take i := by
          rw [List.take_of_length_le (hlen.trans (Nat.le_succ i)),
            List.take_of_length_le hlen]
        simpa only [textAt, htake] using ih.trans (Nat.le_succ i)

lemma textAt_length_le_three_mul {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) (i : ℕ)
    (hi : i ≤ σ.length) : (textAt σ i).length ≤ 3 * s := by
  by_cases his : i < s
  · exact (textAt_length_le_index σ i).trans (by omega)
  · have hn := hσ.2.2.2.2 i (Nat.le_of_not_gt his) hi
    exact (Nat.le_max_left (textAt σ i).length (2 ^ k)).trans hn.2

lemma maxLen_le_three_mul {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) :
    maxLen k σ ≤ 3 * s := by
  have hs : 2 ^ k ≤ s := hσ.2.1
  have hseed : 2 ^ k ≤ 3 * s := by omega
  have hbound : ∀ j ∈ List.range (σ.length + 1), (textAt σ j).length ≤ 3 * s := by
    intro j hj
    simp only [List.mem_range] at hj
    exact textAt_length_le_three_mul hσ j (by omega)
  have hfold : ∀ (l : List ℕ) (a b : ℕ), a ≤ b → (∀ x ∈ l, x ≤ b) → l.foldl max a ≤ b := by
    intro l
    induction l with
    | nil => intro a b ha _; simpa using ha
    | cons x xs ih =>
        intro a b ha h
        exact ih (max a x) b (max_le ha (h x (by simp))) (fun y hy => h y (by simp [hy]))
  have := hfold ((List.range (σ.length + 1)).map (fun j => (textAt σ j).length)) (2 ^ k) (3 * s)
    hseed
    (by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      exact hbound j hj)
  simpa only [maxLen] using this

lemma logb_two_pow_mul (a s : ℕ) (hs : 0 < s) :
    Real.logb 2 ((2 : ℝ) ^ a * s) = a + Real.logb 2 s := by
  rw [Real.logb_mul (by positivity) (by exact_mod_cast hs.ne'), Real.logb_pow]
  norm_num

lemma natLog_le_add_logb_of_le_pow_mul {a n s : ℕ} (hs : 0 < s)
    (h : n ≤ 2 ^ a * s) :
    (Nat.log 2 n : ℝ) ≤ a + Real.logb 2 s := by
  have hL : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) (by exact_mod_cast hs)
  by_cases hn : n = 0
  · simp [hn]
    positivity
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hreal : (n : ℝ) ≤ (2 : ℝ) ^ a * s := by exact_mod_cast h
    calc
      (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb _ _
      _ ≤ Real.logb 2 ((2 : ℝ) ^ a * s) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hnpos) hreal
      _ = a + Real.logb 2 s := logb_two_pow_mul a s hs

lemma windowBound_le {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) :
    windowBound k σ ≤ 4 * s + 2 := by
  have hm := maxLen_le_three_mul hσ
  have hk : k ≤ s := (nat_le_two_pow k).trans hσ.2.1
  unfold windowBound
  omega

lemma power_one_arena_eq (s : ℕ) :
    arenaSize 0 1 s = (256 + 960 * s) * (s + 3) := by simp [arenaSize]

lemma spliceBound_window_le {k s : ℕ} {σ : List Op} (hσ : RestrictedSeq k s σ) :
    (spliceBound (windowBound k σ) : ℝ) ≤ 4 + Real.logb 2 s := by
  have hs : 0 < s := by
    have hp : 0 < 2 ^ k := pow_pos (by omega) _
    have hs' := hσ.2.1
    omega
  have hM := windowBound_le hσ
  have hpow : windowBound k σ + 2 ≤ 2 ^ 3 * s := by
    norm_num
    omega
  have hlog := natLog_le_add_logb_of_le_pow_mul (a := 3) hs hpow
  unfold spliceBound
  push_cast
  norm_num at hlog ⊢
  linarith

lemma clog_le_log_add_one (s : ℕ) (hs : 0 < s) :
    Nat.clog 2 s ≤ Nat.log 2 s + 1 := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
  exact Nat.le_of_lt (by
    simpa [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) s)

lemma clog_real_le {s : ℕ} (hs : 0 < s) :
    (Nat.clog 2 s : ℝ) ≤ Real.logb 2 s + 1 := by
  have hc := clog_le_log_add_one s hs
  calc
    (Nat.clog 2 s : ℝ) ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by exact_mod_cast hc
    _ = (Nat.log 2 s : ℝ) + 1 := by norm_num
    _ ≤ Real.logb 2 s + 1 := by
      have h : (Nat.log 2 s : ℝ) ≤ Real.logb 2 s := Real.natLog_le_logb _ _
      linarith

lemma logb_le_clog_real {s : ℕ} (hs : 0 < s) :
    Real.logb 2 s ≤ (Nat.clog 2 s : ℝ) := by
  have hp : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog (by decide : 1 < 2) s
  have hreal : (s : ℝ) ≤ ((2 ^ Nat.clog 2 s : ℕ) : ℝ) := by exact_mod_cast hp
  have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
    (by exact_mod_cast hs) hreal
  simpa [Real.logb_pow] using h

lemma logb_le_log_succ_real {s : ℕ} (hs : 0 < s) :
    Real.logb 2 s ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by
  calc
    Real.logb 2 s ≤ (Nat.clog 2 s : ℝ) := logb_le_clog_real hs
    _ ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by exact_mod_cast clog_le_log_add_one s hs

lemma historyNameBound_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (historyNameBound σ.length : ℝ) ≤ 4 + Real.logb 2 s := by
  have hs : 0 < s := by
    have hp : 0 < 2 ^ k := pow_pos (by omega) _
    have hs' := hσ.2.1
    omega
  have hN : σ.length + 2 ≤ 2 ^ 3 * s := by
    have hlen := hσ.2.2.1
    norm_num
    omega
  have hlog := natLog_le_add_logb_of_le_pow_mul (a := 3) hs hN
  unfold historyNameBound
  push_cast
  norm_num at hlog ⊢
  linarith

lemma historyRoomBudget_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
      2220 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64 := by
  have hb := spliceBound_window_le (k := k) hσ
  have hn := historyNameBound_real_le (k := k) (σ := σ) hk hσ
  have hM := windowBound_le hσ
  have hMR : (windowBound k σ : ℝ) ≤ 4 * (s : ℝ) + 2 := by exact_mod_cast hM
  calc
    (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
        1100 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64 +
          1120 * (4 + Real.logb 2 s) ^ 2 := by
      unfold historyRoomBudget
      push_cast
      gcongr
    _ = 2220 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64 := by ring

lemma quad_ten_add_nine_le_six_pow (q : ℕ) (hq : 3 ≤ q) :
    q ^ 2 + 10 * q + 9 ≤ 6 * 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have hqpow : q ≤ 2 ^ q := nat_le_two_pow q
    have hfour : 4 ≤ 2 ^ q := by
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ q := Nat.pow_le_pow_right (by omega) (by omega)
    have ih' := Nat.mul_le_mul_left 2 ih
    have hqnon : 0 ≤ q ^ 2 + 8 * q := Nat.zero_le _
    rw [show 2 ^ (q + 1) = 2 ^ q * 2 by exact pow_succ 2 q]
    nlinarith

lemma logb_three_le_five_thirds : Real.logb 2 3 ≤ (5 : ℝ) / 3 := by
  have hpow : (3 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 5 := by norm_num
  have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 3 ^ 3) hpow
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num [Real.logb_self_eq_one] at h ⊢
  linarith

lemma logb_five_le_five_halves : Real.logb 2 5 ≤ (5 : ℝ) / 2 := by
  have hpow : (5 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 5 := by norm_num
  have h := Real.logb_le_logb_of_le (b := (2 : ℝ)) (by norm_num)
    (by norm_num : (0 : ℝ) < 5 ^ 2) hpow
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num [Real.logb_self_eq_one] at h ⊢
  linarith

lemma log_poly_le_six_of_two_le {s : ℕ} (hs : 2 ≤ s) :
    (Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s ≤ 6 * (s : ℝ) := by
  by_cases hsmall : s < 6
  · interval_cases s
    · norm_num [Real.logb_self_eq_one]
    · have h := logb_three_le_five_thirds
      have h0 : 0 ≤ Real.logb 2 (3 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
      norm_num only [Nat.cast_ofNat] at h h0 ⊢
      nlinarith
    · have h : Real.logb 2 (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow]
        norm_num [Real.logb_self_eq_one]
      norm_num only [Nat.cast_ofNat] at h ⊢
      rw [h]
      norm_num
    · have h := logb_five_le_five_halves
      have h0 : 0 ≤ Real.logb 2 (5 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
      norm_num only [Nat.cast_ofNat] at h h0 ⊢
      nlinarith
  · have hs6 : 6 ≤ s := by omega
    have hs0 : 0 < s := by omega
    let q := Nat.log 2 s
    have hL : Real.logb 2 s ≤ ((q + 1 : ℕ) : ℝ) := logb_le_log_succ_real hs0
    have hL0 : 0 ≤ Real.logb 2 s :=
      Real.logb_nonneg (by norm_num) (by exact_mod_cast hs0)
    have hP : (Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s ≤
        (((q + 1 : ℕ) : ℝ)) ^ 2 + 8 * ((q + 1 : ℕ) : ℝ) := by gcongr
    have hmono := Nat.log_mono_right (b := 2) (show 4 ≤ s by omega)
    have heval : Nat.log 2 4 = 2 := by decide
    have hq2 : 2 ≤ q := by dsimp [q]; omega
    by_cases hq : q = 2
    · rw [hq] at hP
      norm_num at hP
      have hs6R : (6 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs6
      nlinarith
    · have hq3 : 3 ≤ q := by omega
      have hpows : 2 ^ q ≤ s := Nat.pow_log_le_self 2 hs0.ne'
      have hqpow := quad_ten_add_nine_le_six_pow q hq3
      have hR : (((q + 1 : ℕ) : ℝ)) ^ 2 + 8 * ((q + 1 : ℕ) : ℝ) ≤
          6 * (s : ℝ) := by
        have hqpowR : ((q ^ 2 + 10 * q + 9 : ℕ) : ℝ) ≤
            ((6 * 2 ^ q : ℕ) : ℝ) := by exact_mod_cast hqpow
        have hsR : ((6 * 2 ^ q : ℕ) : ℝ) ≤ 6 * (s : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 6 hpows
        push_cast at hqpowR hsR ⊢
        nlinarith
      exact hP.trans hR

lemma power_one_four_mul_historyRoom_real {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ((4 * s * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
      (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hB := historyRoomBudget_real_le (k := k) (σ := σ) hk hσ
  have hP := log_poly_le_six_of_two_le hs2
  rw [power_one_arena_eq]
  change ((4 * s * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
    ((68 * ((256 + 960 * s) * (s + 3)) : ℕ) : ℝ)
  push_cast
  calc
    4 * (s : ℝ) * (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
        4 * (s : ℝ) * (2220 * (4 + Real.logb 2 s) ^ 2 +
          8 * (4 * (s : ℝ) + 2) + 64) := by gcongr
    _ = 8880 * (s : ℝ) * (16 + ((Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by ring
    _ ≤ 8880 * (s : ℝ) * (16 + 6 * (s : ℝ)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hP
        (show 0 ≤ 8880 * (s : ℝ) by positivity)
      nlinarith
    _ ≤ 68 * ((256 + 960 * (s : ℝ)) * ((s : ℝ) + 3)) := by
      nlinarith [sq_nonneg (s : ℝ)]

/-- The power-one arena reserves the entire history-aware room budget. -/
theorem sequence_historyRoomBudget_le_width {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 s) := by
  have hfour := power_one_four_mul_historyRoom_real (k := k) (σ := σ) hk hσ
  have hN : σ.length ≤ 4 * s := hσ.2.2.1
  have hmul : σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      4 * s * historyRoomBudget (windowBound k σ) σ.length :=
    Nat.mul_le_mul_right _ hN
  have hreal : ((σ.length * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
      (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := by
    calc
      ((σ.length * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
          ((4 * s * historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) := by
        exact_mod_cast hmul
      _ ≤ (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := hfour
  exact_mod_cast hreal

end DynApproxIdx.Main.Wave12Counting.Arithmetic

namespace DynApproxIdx.Main.Wave14Counting

open DynBrooks
open FixedScaleController (arenaSize firstSource)
open FixedScaleInterface
open NativeFallbackImage (spliceBound)
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave12Edit (historyNameBound historyRoomBudget)


/- Pruned from .ultramath/smxmks5gs/m1/CountingArithmeticFinal.lean, lines 133-204. -/

lemma firstSource_zero_le (s : ℕ) : firstSource 0 s ≤ 192 + 480 * s := by
  have hc := NativeGoodHandlerCoreGlue.clog_two_le_self s
  rw [show firstSource 0 s =
    160 + 5 * (2 * (3 * ((0 + 16) * Nat.clog 2 s))) + 32 by rfl]
  nlinarith

/-- The power-one arena funds both the actual initial cursor and the whole
sequence's history-aware room allowance. -/
lemma firstSource_add_four_mul_historyRoom_real {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    ((firstSource 0 s + 4 * s *
      historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
      (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hB := historyRoomBudget_real_le (k := k) (σ := σ) hk hσ
  have hP := log_poly_le_six_of_two_le hs2
  have hsource := firstSource_zero_le s
  have hsourceR : (firstSource 0 s : ℝ) ≤ 192 + 480 * (s : ℝ) := by
    exact_mod_cast hsource
  rw [power_one_arena_eq]
  change ((firstSource 0 s + 4 * s *
    historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
    ((68 * ((256 + 960 * s) * (s + 3)) : ℕ) : ℝ)
  push_cast
  calc
    (firstSource 0 s : ℝ) + 4 * (s : ℝ) *
        (historyRoomBudget (windowBound k σ) σ.length : ℝ) ≤
      (192 + 480 * (s : ℝ)) + 4 * (s : ℝ) *
        (2220 * (4 + Real.logb 2 s) ^ 2 + 8 * (4 * (s : ℝ) + 2) + 64) := by
      gcongr
    _ = 192 + 480 * (s : ℝ) +
        8880 * (s : ℝ) * (16 + ((Real.logb 2 s) ^ 2 + 8 * Real.logb 2 s)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by ring
    _ ≤ 192 + 480 * (s : ℝ) + 8880 * (s : ℝ) * (16 + 6 * (s : ℝ)) +
        128 * (s : ℝ) ^ 2 + 320 * (s : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hP
        (show 0 ≤ 8880 * (s : ℝ) by positivity)
      nlinarith
    _ ≤ 68 * ((256 + 960 * (s : ℝ)) * ((s : ℝ) + 3)) := by
      nlinarith [sq_nonneg (s : ℝ)]

/-- Full reachable arena certificate at the actual initial cursor. -/
theorem firstSource_add_sequence_historyRoomBudget_le_width {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    firstSource 0 s + σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 s) := by
  have hfour := firstSource_add_four_mul_historyRoom_real (k := k) (σ := σ) hk hσ
  have hN : σ.length ≤ 4 * s := hσ.2.2.1
  have hmul : σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      4 * s * historyRoomBudget (windowBound k σ) σ.length :=
    Nat.mul_le_mul_right _ hN
  have hnat : firstSource 0 s + σ.length *
      historyRoomBudget (windowBound k σ) σ.length ≤
      firstSource 0 s + 4 * s * historyRoomBudget (windowBound k σ) σ.length :=
    Nat.add_le_add_left hmul _
  have hreal : ((firstSource 0 s + σ.length *
      historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
      (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := by
    calc
      ((firstSource 0 s + σ.length *
        historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) ≤
          ((firstSource 0 s + 4 * s *
            historyRoomBudget (windowBound k σ) σ.length : ℕ) : ℝ) := by
        exact_mod_cast hnat
      _ ≤ (NativeEnterRejectedMode.width (arenaSize 0 1 s) : ℝ) := hfour
  exact_mod_cast hreal

end DynApproxIdx.Main.Wave14Counting

namespace DynApproxIdx.Main.DispatchBound

open DynBrooks
open FixedScaleDispatch (overhead)
open FixedScaleController (header)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (editHistory Image Invariant)
open NativeFallbackImage (windows)
open NativeFallbackLedger (FallbackAt counted)
open NativeGoodHandlerCoreGlue (alternatingOps)
open NativeRejectedHardQuery (flagCell)


/- Pruned from results/swarm/DispatchSupport.lean, lines 82-137. -/

theorem leReal_mono {x y : ℕ∞} {space : ℝ} (hxy : x ≤ y) (hy : LeReal y space) :
    LeReal x space := by
  rcases hy with ⟨m, hym, hm⟩
  rw [hym] at hxy
  rcases ENat.le_natCast_iff.mp hxy with ⟨n, hn, hnm⟩
  refine ⟨n, hn, ?_⟩
  exact (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)).trans hm

/-- A finite interval for the two text windows and the eight-cell raw-search
workspace occurring in a fallback ledger. -/
theorem windows_card_le (U inv M : ℕ) :
    (windows U inv M).card ≤ 2 * M + 8 := by
  unfold windows
  calc
    (Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M) ∪
        Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M) ∪
        NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card
      ≤ (Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M) ∪
        Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M)).card +
        (NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card :=
      Finset.card_union_le _ _
    _ ≤ ((Finset.Ico (NativeEnterRejectedMode.pattern U inv)
          (NativeEnterRejectedMode.pattern U inv + M)).card +
        (Finset.Ico (NativeEnterRejectedMode.snapshot U inv)
          (NativeEnterRejectedMode.snapshot U inv + M)).card) +
        (NativeRawSearchSpace.workspace (NativeEnterRejectedMode.scratch U inv)).card := by
      exact Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ 2 * M + 8 := by
      simp [NativeRawSearchSpace.workspace]
      omega

/-- The complement of the ledger's counted set consists of the 128 registers,
the operation counter, and the two windows plus the eight-cell workspace. -/
theorem counted_compl (U inv M : ℕ) :
    (counted U inv M)ᶜ =
      (((Finset.range 128 ∪ {header + 2}) ∪ windows U inv M : Finset ℕ) : Set ℕ) := by
  ext j
  simp only [NativeFallbackLedger.counted, Set.mem_compl_iff, Set.mem_setOf_eq,
    Finset.mem_coe, Finset.mem_union, Finset.mem_range, Finset.mem_singleton,
    not_and, Classical.not_not]
  constructor
  · intro h
    by_cases hj : j = header + 2
    · exact Or.inl (Or.inr hj)
    by_cases h128 : j < 128
    · exact Or.inl (Or.inl h128)
    · exact Or.inr (h (Nat.le_of_not_gt h128) hj)
  · intro h hge hne
    rcases h with (hlt | heq) | hw
    · exact (Nat.not_le_of_lt hlt hge).elim
    · exact (hne heq).elim
    · exact hw


/- Pruned from results/swarm/DispatchSupport.lean, lines 180-192. -/

theorem nonzeroCells_le_update_flag {w : ℕ} (m : ℕ → BitVec w)
    (hzero : m flagCell = 0) :
    {a | m a ≠ 0}.encard ≤
      {a | Function.update m flagCell 1 a ≠ 0}.encard := by
  apply Set.encard_le_encard
  intro a ha
  change m a ≠ 0 at ha
  change Function.update m flagCell 1 a ≠ 0
  by_cases haf : a = flagCell
  · subst a
    simp [hzero] at ha
  · simpa [Function.update_of_ne haf] using ha


/- Pruned from results/swarm/DispatchSupport.lean, lines 248-253. -/

theorem editHistory_length_le (σ : List Op) (i : ℕ) :
    (editHistory σ i).length ≤ σ.length := by
  calc
    (editHistory σ i).length ≤ (σ.take i).length := List.length_filter_le _ _
    _ = min i σ.length := by simp
    _ ≤ σ.length := min_le_right _ _

end DynApproxIdx.Main.DispatchBound

namespace DynApproxIdx.Main.Wave6Cells

open DynBrooks
open FixedScaleController (header directory)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open FixedScaleInterface


/- Pruned from results/swarm/leanimage/UsedCellsBound.lean, lines 23-36. -/

theorem frameCells_eq_of_frame {w : ℕ} {a b : ℕ → BitVec w}
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    cellsIn b frameRegion = cellsIn a frameRegion := by
  apply DynApproxIdx.Main.native_count_cells_by_frame.2.2.1
  intro j hj
  exact hframe j hj.1 hj.2

theorem frameCellBound_stable {w : ℕ} (B : ℕ) :
    Stable (fun (_es : List Op) (_ts : List ℕ) (_coins : ℕ) (m : ℕ → BitVec w) =>
      FrameCellBound B m) := by
  intro es ts coins a b h hframe
  unfold FrameCellBound at h ⊢
  rw [frameCells_eq_of_frame hframe]
  exact h


/- Pruned from results/swarm/leanimage/UsedCellsBound.lean, lines 44-83. -/

theorem frameRegion_compl :
    frameRegionᶜ =
      (((Finset.range 128 ∪ {header + 2}) : Finset ℕ) : Set ℕ) := by
  ext a
  simp only [frameRegion, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_coe,
    Finset.mem_union, Finset.mem_range, Finset.mem_singleton, not_and,
    Classical.not_not]
  constructor
  · intro h
    by_cases h128 : a < 128
    · exact Or.inl h128
    · exact Or.inr (h (Nat.le_of_not_gt h128))
  · intro h h128
    rcases h with hlt | heq
    · exact (Nat.not_le_of_lt hlt h128).elim
    · exact heq

/-- The complete nonzero-cell count is the frame-independent count plus at
most 129 controller cells. -/
theorem encard_le_of_frameCellBound {w : ℕ} {B : ℕ} {m : ℕ → BitVec w}
    (h : FrameCellBound B m) :
    {a | m a ≠ 0}.encard ≤ ((B + 129 : ℕ) : ℕ∞) := by
  let S : Finset ℕ := Finset.range 128 ∪ {header + 2}
  have hcompl : frameRegionᶜ = (S : Set ℕ) := frameRegion_compl
  have houtside : cellsIn m frameRegionᶜ ≤ ((129 : ℕ) : ℕ∞) := by
    calc
      cellsIn m frameRegionᶜ = cellsIn m (S : Set ℕ) := by rw [hcompl]
      _ ≤ (S.card : ℕ∞) :=
        DynApproxIdx.Main.native_count_cells_by_frame.2.2.2 w m S
      _ = ((129 : ℕ) : ℕ∞) := by simp [S, header]
  rw [DynApproxIdx.Main.native_count_cells_by_frame.2.1 w m frameRegion]
  calc
    cellsIn m frameRegion + cellsIn m frameRegionᶜ ≤
        (B : ℕ∞) + (129 : ℕ∞) := add_le_add h houtside
    _ = ((B + 129 : ℕ) : ℕ∞) := by norm_cast

theorem usedCells_le_of_frameCellBound {w : ℕ} {B : ℕ} {v : Config w}
    (h : FrameCellBound B v.mem) : usedCells v ≤ ((B + 129 : ℕ) : ℕ∞) :=
  encard_le_of_frameCellBound h


/- Pruned from results/swarm/leanimage/UsedCellsBound.lean, lines 249-256. -/

theorem overhead_eq_640 : FixedScaleDispatch.overhead = 640 := by
  simp [FixedScaleDispatch.overhead, FixedScaleDispatch.decode,
    FixedScaleDispatch.afterTag, FixedScaleDispatch.editInput,
    FixedScaleDispatch.increment, RangeTree.RAM.Cmd.emit,
    RangeTree.RAM.testCode, RangeTree.RAM.Expr.emit,
    RangeTree.RAM.Op.emit, RangeTree.RAM.constCode,
    RangeTree.RAM.Block.size, FixedScaleController.header]


end DynApproxIdx.Main.Wave6Cells

namespace DynApproxIdx.Main.Wave12Counting

open DynBrooks RangeTree.RAM SignatureArena OrderedNameTable
open FixedScaleController (header arenaSize levels directory firstSource PassRow)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackImage (windows growth editCost queryCost)
open NativeFallbackLedger (counted)
open NativeNumericFormation (Pass)
open NativeGoodPairedImage (state)
open NativeParseLevelsNoLetter
open DirectoryParseRepair
open NativeGoodHandlerCoreGlue (alternatingOps initAlphabet)


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 62-70. -/

lemma top_le_inv_of_room {U inv top N n A : ℕ}
    (hscale : NativeEnterRejectedMode.descriptor U + 6 ≤ inv)
    (hroom : top + (N - n) * A ≤ NativeEnterRejectedMode.width U) : top ≤ inv := by
  have htop : top ≤ NativeEnterRejectedMode.width U :=
    (Nat.le_add_right top ((N - n) * A)).trans hroom
  simp only [NativeEnterRejectedMode.descriptor,
    NativeEnterRejectedMode.width] at hscale htop ⊢
  omega


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 144-207. -/

theorem noLetter_stable {ops : ℕ → FragmentPass}
    {arenas : Pass → NativeMeasuredSplice.Arena} {D H top U : ℕ}
    {rows : ℕ → PassRow} {xs : ℕ → Table} {dones : Pass → Finset ℕ}
    {decs : ℕ → ℕ → ParseSymbol} {names : ℕ → ParseSymbol → ℕ} {w : ℕ}
    (hU : header + 2 < U) {a b : ℕ → BitVec w}
    (h : ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state a))
    (hready : ∀ mo, highReady (minSource D H) (dones mo))
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    ImageWithNoLetter ops arenas D H top U rows xs dones decs names (state b) := by
  apply native_parse_levels_no_letter_frame ops arenas D H top U rows xs dones decs names
    (state a) (state b) h hready
  · intro c hDc _hct
    have hD : 160 ≤ D := h.1.1.directory
    have hge : 128 ≤ c := by omega
    have hne : c ≠ header + 2 := by
      norm_num [header]
      omega
    exact congrArg BitVec.toNat (hframe c hge hne)
  · intro l hl q hq k hk
    have hav := h.1.1.levels l hl
    have ha : NativeMeasuredSplice.Enough (NativeParseLevels.arenaAt ops arenas l) := hav.1
    have hlim : (NativeParseLevels.arenaAt ops arenas l).limit = U := hav.2.2.1
    have hClim : (NativeParseLevels.arenaAt ops arenas l).limit ≤
        (NativeParseLevels.arenaAt ops arenas l).C := ha.2.2.1
    have h128 : 128 ≤ (NativeParseLevels.arenaAt ops arenas l).limit := ha.2.1
    have haddr : 128 ≤ MeasuredSpliceCompanion.base
        (NativeParseLevels.arenaAt ops arenas l).C q + k := by
      have hq' : q < (NativeParseLevels.arenaAt ops arenas l).limit := hq
      simp only [MeasuredSpliceCompanion.base]
      omega
    have hne : MeasuredSpliceCompanion.base (NativeParseLevels.arenaAt ops arenas l).C q + k ≠
        header + 2 := by
      simp only [MeasuredSpliceCompanion.base]
      norm_num [header] at hU ⊢
      omega
    exact congrArg BitVec.toNat (hframe _ haddr hne)

/-- Global-dictionary transport uses the proved reachable-record frame and
its explicit `160 ≤ p` floor. -/
theorem globalHolds_stable {dictScale B top w : ℕ} {a b : ℕ → BitVec w}
    (h : NativeGoodGlobalDictionaryImage.Holds dictScale B top (state a))
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    NativeGoodGlobalDictionaryImage.Holds dictScale B top (state b) := by
  rcases h with ⟨htop, hhead, dictionary, vocabulary, hplaced, hmodel, hfloor⟩
  have hhead' : (b (header + 8)).toNat = top := by
    rw [hframe (header + 8) (by norm_num [header]) (by norm_num [header])]
    exact hhead
  have hqr : (b (header + 9)).toNat = (a (header + 9)).toNat := by
    exact congrArg BitVec.toNat
      (hframe (header + 9) (by norm_num [header]) (by norm_num [header]))
  obtain ⟨hplaced', hoptional⟩ := native_transport_signature_reachable_records.2.2
    B (cap dictScale) top B top (header + 9) (header + 9)
    (state a) (state b) dictionary hplaced le_rfl le_rfl hqr (by
      intro p hp j hj
      have hp160 := hfloor p hp
      have hge : 128 ≤ p + j := by omega
      have hne : p + j ≠ header + 2 := by
        norm_num [header]
        omega
      exact congrArg BitVec.toNat (hframe (p + j) hge hne))
  refine ⟨htop, hhead', dictionary, vocabulary, hplaced', hmodel, ?_⟩
  intro i hi
  rw [hoptional] at hi
  exact hfloor i hi


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 275-307. -/

theorem nonzeroCells_le_of_counted {w U inv M bound : ℕ} {m : ℕ → BitVec w}
    (hcells : cellsIn m (counted U inv M) ≤ (bound : ℕ∞)) :
    {a | m a ≠ 0}.encard ≤ ((bound + (2 * M + 137) : ℕ) : ℕ∞) := by
  let S : Finset ℕ := (Finset.range 128 ∪ {header + 2}) ∪ windows U inv M
  have hcompl : (counted U inv M)ᶜ = (S : Set ℕ) := DispatchBound.counted_compl U inv M
  have hScard : S.card ≤ 2 * M + 137 := by
    calc
      S.card ≤ (Finset.range 128 ∪ {header + 2}).card + (windows U inv M).card :=
        Finset.card_union_le _ _
      _ ≤ ((Finset.range 128).card + ({header + 2} : Finset ℕ).card) +
          (windows U inv M).card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (128 + 1) + (2 * M + 8) := by
        have hw := DispatchBound.windows_card_le U inv M
        simp only [Finset.card_range, Finset.card_singleton]
        omega
      _ = 2 * M + 137 := by omega
  have hsplit : {a | m a ≠ 0}.encard =
      cellsIn m (counted U inv M) + cellsIn m (counted U inv M)ᶜ :=
    native_count_cells_by_frame.2.1 w m (counted U inv M)
  have houtside : cellsIn m (counted U inv M)ᶜ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by
    calc
      cellsIn m (counted U inv M)ᶜ = cellsIn m (S : Set ℕ) := by rw [hcompl]
      _ ≤ (S.card : ℕ∞) := native_count_cells_by_frame.2.2.2 w m S
      _ ≤ ((2 * M + 137 : ℕ) : ℕ∞) := by exact_mod_cast hScard
  rw [hsplit]
  exact (add_le_add hcells houtside).trans_eq (Nat.cast_add _ _).symm

theorem nonzeroCells_le_of_goodLedger {w sc M X E A N n : ℕ} {T : List ℕ}
    {m : ℕ → BitVec w} (h : GoodLedger sc M X E A N n T m) :
    {a | m a ≠ 0}.encard ≤ ((X + n * E + (2 * M + 137) : ℕ) : ℕ∞) := by
  rcases h with ⟨U, inv, B, top, t, L, old, hLive, hn, hL, hroom, hB, hM,
    htop, hcells, hgrowth⟩
  exact nonzeroCells_le_of_counted hcells


/- Pruned from .ultramath/smxm764bf/m7/CountingImage16.lean, lines 394-404. -/

lemma power_arena_floor (nlevels power scale : ℕ) :
    256 ≤ arenaSize nlevels power scale := by
  have hp : 1 ≤ (scale + 3) ^ power := by
    simpa using Nat.one_le_pow' power (scale + 2)
  calc
    256 ≤ 256 + 60 * (nlevels + 16) * scale := by omega
    _ = (256 + 60 * (nlevels + 16) * scale) * 1 := by simp
    _ ≤ (256 + 60 * (nlevels + 16) * scale) * (scale + 3) ^ power :=
      Nat.mul_le_mul_left _ hp
    _ = arenaSize nlevels power scale := rfl


end DynApproxIdx.Main.Wave12Counting

namespace DynApproxIdx.Main.Wave12Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory observe)
open FixedScaleDispatch (Header)
open NativeRejectedHardQuery (flagCell)
open NativeEnterRejectedMode (width)
open NativeFallbackImage (growth nameBound spliceBound)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open Wave12Counting

theorem historyGoodLedger_to_split {w sc M X E A N n : ℕ} {T : List ℕ}
    {m : ℕ → BitVec w} (h : HistoryGoodLedger sc M X E A N n T m) :
    Wave12Counting.GoodLedger sc M X E A N n T m := by
  rcases h with ⟨U, inv, B, top, t, L, old, hlive, hn, hL0, hroom, hB, hM,
    htop, hcells, hgrowth, _hnames⟩
  exact ⟨U, inv, B, top, t, L, old, hlive, hn, hL0, hroom, hB, hM, htop,
    hcells, hgrowth⟩


/- Pruned from .ultramath/smxm764bf/m4/Wave12HistoryImage.lean, lines 300-338. -/

lemma historyFallbackImage_stable (w sc M X E A N : ℕ) :
    Stable (historyFallbackImage (w := w) sc M X E A N) := by
  intro es ts coins a b h hframe
  have hflag : (b flagCell).toNat = 0 := by
    have hf := hframe flagCell (by norm_num [flagCell, header])
      (by norm_num [flagCell, header])
    exact (congrArg BitVec.toNat hf).trans h.1
  refine ⟨hflag, h.2.1, ?_⟩
  intro hes
  rcases h.2.2 hes with ⟨U, inv, B, top, t, L, old, hlive, hn, hL0, hroom,
    hB, hM, htop, hcells, hgrowth, hnames⟩
  have htopInv := top_le_inv_of_room hlive.scale.2.1 htop
  have hu (j : ℕ) (hj : 128 ≤ j) (hne : j ≠ header + 2) :
      (Function.update b flagCell 1 j).toNat = (Function.update a flagCell 1 j).toNat := by
    by_cases hjf : j = flagCell
    · subst j
      simp
    · simp only [Function.update_of_ne hjf]
      exact congrArg BitVec.toNat (hframe j hj hne)
  have hlive' : NativeRejectedLive.Live (cap sc) U inv B top t L old ts
      (NativeGoodPairedImage.state (Function.update b flagCell 1)) := by
    apply native_rejected_live_frame (cap sc) U inv B top t L old ts
      (NativeGoodPairedImage.state (Function.update a flagCell 1))
      (NativeGoodPairedImage.state (Function.update b flagCell 1)) hlive htopInv
    intro j hj _ hne
    exact hu j hj hne
  have hc : cellsIn (Function.update b flagCell 1) (counted U inv M) =
      cellsIn (Function.update a flagCell 1) (counted U inv M) := by
    apply native_count_cells_by_frame.2.2.1
    intro j hj
    by_cases hjf : j = flagCell
    · subst j
      simp
    · simp only [Function.update_of_ne hjf]
      exact hframe j hj.1 hj.2.1
  refine ⟨U, inv, B, top, t, L, old, hlive', hn, hL0, hroom, hB, hM, htop,
    ?_, hgrowth, hnames⟩
  rw [hc]
  exact hcells

end DynApproxIdx.Main.Wave12Edit

namespace DynApproxIdx.Main.Wave14Counting

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory levels arenaSize firstSource PassRow)
open FixedScaleDispatch (Header overhead)
open NativeNumericFormation (Pass)
open NativeGoodPairedImage (state)
open NativeParseLevelsNoLetter
open DirectoryParseRepair
open NativeGoodHandlerCoreGlue (alternatingOps initAlphabet)
open NativeRejectedHardQuery (flagCell)
open NativeEnterRejectedMode (width)
open NativeFallbackImage (growth)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave12Edit

/-- Directory initialization, proved directly from `Initialized`; this replaces
the sole former use of `Wave9Rich.initialized_directory_zero`. -/
theorem initialized_directory_zero {w b power k scale : ℕ} {z : Config w}
    (hinit : FixedScaleController.Initialized b power k scale
      (FixedScaleController.observe (initConfig w [k, scale]))
      (FixedScaleController.observe z)) :
    (FixedScaleController.observe z).mem directory = 0 := by
  by_cases hr : FixedScaleController.rounds b scale = 0
  · have hlevels : levels b scale = 0 := by simp [levels, hr]
    have hout := hinit.2.2.2.2 directory
      (Or.inr (by norm_num [directory])) (by norm_num [directory])
      (Or.inr (by norm_num [header, directory]))
      (Or.inr (by omega))
    simpa [FixedScaleController.observe, initConfig] using hout
  · have hrow := (hinit.2.2.2.1 0 (by omega)).1 (0 : Fin 5)
    simpa [FixedScaleController.rowAt, FixedScaleController.rowAddress,
      FixedScaleController.emptyRun, FixedScaleController.PassRow.words] using hrow


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 48-65. -/

lemma historyStartLayout_frame {w sc M A N : ℕ} {a b : ℕ → BitVec w}
    (h : HistoryStartLayout sc M A N a)
    (hframe : ∀ j, 128 ≤ j → j ≠ header + 2 → b j = a j) :
    HistoryStartLayout sc M A N b := by
  rcases h with ⟨U, top, B, hU, htop, hB, hdir, hlen, hscale, hscratch,
    htop160, hB3, hNroom, hM, hroom⟩
  refine ⟨U, top, B, ?_, ?_, ?_, ?_, ?_, hscale, hscratch,
    htop160, hB3, hNroom, hM, hroom⟩
  · rw [hframe (header + 7) (by norm_num [header]) (by norm_num [header])]
    exact hU
  · rw [hframe (header + 8) (by norm_num [header]) (by norm_num [header])]
    exact htop
  · rw [hframe (header + 10) (by norm_num [header]) (by norm_num [header])]
    exact hB
  · rw [hframe directory (by norm_num [directory]) (by norm_num [directory, header])]
    exact hdir
  · rw [hframe (header + 3) (by norm_num [header]) (by norm_num [header])]
    exact hlen


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 111-140. -/

theorem reachableGoodImage_of_goodImage_empty
    {w sc M X E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : Wave12Counting.goodImage w sc M X E A N D H U dictScale B
      ops arenas es ts coins m) (hes : es = []) :
    reachableGoodImage w sc M X E A N D H U dictScale B ops arenas es ts coins m := by
  subst es
  refine ⟨⟨⟨⟨h.1.1.1.1, h.1.1.1.2.1, ?_⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  intro hn
  exact (hn rfl).elim

/-- Stability uses precisely the history-aware ledger, not a forgetful
projection to the old split ledger. -/
theorem reachableGoodImage_stable (w sc M X E A N D H U dictScale B : ℕ)
    (hU : header + 2 < U) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) :
    Stable (reachableGoodImage w sc M X E A N D H U dictScale B ops arenas) := by
  intro es ts coins a b h hframe
  have hf := historyFallbackImage_stable (w := w) sc M X E A N es ts coins a b
    h.1.1.1 hframe
  rcases h.1.1.2 with ⟨top, rows, xs, dones, decs, names, hp, hr⟩
  have hp' := Wave12Counting.noLetter_stable hU hp hr hframe
  rcases h.1.2 with ⟨top', rows', xs', dones', decs', names', hp0, hr0, htext⟩
  have hp0' := Wave12Counting.noLetter_stable hU hp0 hr0 hframe
  rcases h.2 with ⟨gTop, hg⟩
  exact ⟨⟨⟨hf, top, rows, xs, dones, decs, names, hp', hr⟩,
    top', rows', xs', dones', decs', names', hp0', hr0, htext⟩,
    gTop, Wave12Counting.globalHolds_stable hg hframe⟩


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 149-216. -/

theorem reachableCountingImage_stable (w sc M X I E A N D H U dictScale B : ℕ)
    (hU : header + 2 < U) (ops : ℕ → FragmentPass)
    (arenas : Pass → NativeMeasuredSplice.Arena) :
    Stable (reachableCountingImage w sc M X I E A N D H U dictScale B ops arenas) := by
  intro es ts coins a b h hframe
  refine ⟨reachableGoodImage_stable w sc M X E A N D H U dictScale B hU ops arenas
    es ts coins a b h.1 hframe, ?_, ?_⟩
  · intro hes
    exact Wave6Cells.frameCellBound_stable I es ts coins a b (h.2.1 hes) hframe
  · intro hes
    exact historyStartLayout_frame (h.2.2 hes) hframe

theorem reachableCountingImage_historyGoodLedger
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins m) (hes : es ≠ []) :
    HistoryGoodLedger sc M X E A N es.length ts (Function.update m flagCell 1) :=
  h.1.1.1.1.2.2 hes

theorem reachableCountingImage_splitGoodLedger
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins m) (hes : es ≠ []) :
    Wave12Counting.GoodLedger sc M X E A N es.length ts
      (Function.update m flagCell 1) :=
  historyGoodLedger_to_split (reachableCountingImage_historyGoodLedger h hes)

theorem reachableCountingImage_flag
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {m : ℕ → BitVec w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins m) : (m flagCell).toNat = 0 :=
  h.1.1.1.1.1

/-- Occupancy follows from the retained cell conjunct; the extra vocabulary
and layout fields impose no uncosted cells. -/
theorem reachableCountingImage_usedCells_le
    {w sc M X I E A N D H U dictScale B : ℕ}
    {ops : ℕ → FragmentPass} {arenas : Pass → NativeMeasuredSplice.Arena}
    {es : List Op} {ts : List ℕ} {coins : ℕ} {v : Config w}
    (h : reachableCountingImage w sc M X I E A N D H U dictScale B
      ops arenas es ts coins v.mem) :
    usedCells v ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
  by_cases hes : es = []
  · have hc := Wave6Cells.usedCells_le_of_frameCellBound (h.2.1 hes)
    calc
      usedCells v ≤ ((I + 129 : ℕ) : ℕ∞) := hc
      _ ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
        exact_mod_cast (show I + 129 ≤ I + X + es.length * E + (2 * M + 137) by
          simp only [hes, List.length_nil, Nat.zero_mul, Nat.add_zero]
          omega)
  · have hflag : v.mem flagCell = 0 := by
      apply BitVec.toNat_injective
      simpa using reachableCountingImage_flag h
    have hu := DispatchBound.nonzeroCells_le_update_flag v.mem hflag
    have hc := Wave12Counting.nonzeroCells_le_of_goodLedger
      (reachableCountingImage_splitGoodLedger h hes)
    calc
      usedCells v ≤ ((X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := hu.trans hc
      _ ≤ ((I + X + es.length * E + (2 * M + 137) : ℕ) : ℕ∞) := by
        exact_mod_cast (show X + es.length * E + (2 * M + 137) ≤
          I + X + es.length * E + (2 * M + 137) by omega)


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 228-283. -/

theorem initialized_historyStartLayout (w sc M A N nlevels power k scale : ℕ)
    (z : Config w)
    (hinit : FixedScaleController.Initialized nlevels power k scale
      (FixedScaleController.observe (initConfig w [k, scale])) (FixedScaleController.observe z))
    (hscale : 256 ≤ arenaSize nlevels power scale)
    (hscratch : NativeEnterRejectedMode.scratch (arenaSize nlevels power scale)
      (69 * arenaSize nlevels power scale + 22) + 28 < cap sc)
    (hNroom : N + 8 ≤ arenaSize nlevels power scale)
    (hM : M ≤ arenaSize nlevels power scale)
    (hroom : firstSource nlevels scale + N * A ≤
      width (arenaSize nlevels power scale)) :
    HistoryStartLayout sc M A N z.mem := by
  let U := arenaSize nlevels power scale
  have hh := hinit.2.2.1
  have hlen := hh (3 : Fin 13)
  have hUcell := hh (7 : Fin 13)
  have htopCell := hh (8 : Fin 13)
  have hBcell := hh (10 : Fin 13)
  norm_num [FixedScaleController.headerWords] at hlen hUcell htopCell hBcell
  have hdir : (z.mem directory).toNat = 0 := by
    simpa [FixedScaleController.observe] using initialized_directory_zero hinit
  refine ⟨U, firstSource nlevels scale, U, ?_, ?_, ?_, hdir, ?_, hscale,
    hscratch, ?_, by omega, hNroom, hM, hroom⟩
  · simpa [FixedScaleController.observe, U] using hUcell
  · simpa [FixedScaleController.observe] using htopCell
  · simpa [FixedScaleController.observe, U] using hBcell
  · simpa [FixedScaleController.observe] using hlen
  · unfold firstSource directory levels FixedScaleController.rounds
    omega

/-- Generic initialization of the complete reachable image. -/
theorem reachableUniformImage_initialized (w sc M E A N nlevels power k scale : ℕ)
    (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs)
    (hscale : 256 ≤ arenaSize nlevels power scale)
    (hscratch : NativeEnterRejectedMode.scratch (arenaSize nlevels power scale)
      (69 * arenaSize nlevels power scale + 22) + 28 < cap sc)
    (hNroom : N + 8 ≤ arenaSize nlevels power scale)
    (hM : M ≤ arenaSize nlevels power scale)
    (hroom : firstSource nlevels scale + N * A ≤
      width (arenaSize nlevels power scale)) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized nlevels power k scale
        (FixedScaleController.observe (initConfig w [k, scale])) (FixedScaleController.observe z) →
      z.coinPos = 0 →
      reachableUniformImage w sc M E A N nlevels power scale ops η [] [] 0 z.mem := by
  intro η z hinit hcoin
  have hold := (SplitLedgerPersistence.uniformImage_persistent w sc M E A N
    nlevels power k scale ops hkind).2 η z hinit hcoin
  refine ⟨reachableGoodImage_of_goodImage_empty hold.1 rfl,
    (fun _ => hold.2 rfl), ?_⟩
  intro _hes
  exact initialized_historyStartLayout w sc M A N nlevels power k scale z hinit
    hscale hscratch hNroom hM hroom

/-- Full dispatch bound for the repaired image. -/


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 284-308. -/

theorem dispatchSupport_reachableUniformImage {w k nlevels power s : ℕ}
    (σ : List Op) (space : ℝ) (ops : ℕ → FragmentPass) (sc M E A N : ℕ)
    (hN : ∀ i, (editHistory σ i).length ≤ N)
    (hspace : ((initialCells nlevels s + N * E + 2 * M + 777 : ℕ) : ℝ) ≤ space) :
    FixedScaleInterface.DispatchSupport nlevels power k s σ space
      (reachableUniformImage w sc M E A N nlevels power s ops) := by
  intro η i o v _hidx hinv
  have hc := reachableCountingImage_usedCells_le hinv.2.2.2
  have hn := Nat.mul_le_mul_right E (hN i)
  have hnat : initialCells nlevels s + 0 + (editHistory σ i).length * E +
      (2 * M + 137) + overhead ≤ initialCells nlevels s + N * E + 2 * M + 777 := by
    rw [Wave6Cells.overhead_eq_640]
    omega
  apply DispatchBound.leReal_mono
    (y := ((initialCells nlevels s + N * E + 2 * M + 777 : ℕ) : ℕ∞))
  · calc
      usedCells v + (overhead : ℕ∞) ≤
          ((initialCells nlevels s + 0 + (editHistory σ i).length * E +
            (2 * M + 137) : ℕ) : ℕ∞) + (overhead : ℕ∞) :=
        add_le_add hc (le_refl _)
      _ = ((initialCells nlevels s + 0 + (editHistory σ i).length * E +
          (2 * M + 137) + overhead : ℕ) : ℕ∞) := (Nat.cast_add _ _).symm
      _ ≤ ((initialCells nlevels s + N * E + 2 * M + 777 : ℕ) : ℕ∞) := by
        exact_mod_cast hnat
  · exact ⟨initialCells nlevels s + N * E + 2 * M + 777, rfl, hspace⟩


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 310-379. -/

/-- Uniform capacity for the dynamic first seed.  The lower bound on
`scaleBound` comes from `maxLen`'s initial `2^k`, including empty σ. -/
lemma scratch_power_one_lt_cap_scaleBound {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    NativeEnterRejectedMode.scratch (arenaSize 0 1 s)
      (69 * arenaSize 0 1 s + 22) + 28 < cap (scaleBound k s σ) := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hpow : 2 ^ k ≤ maxLen k σ := by
    unfold maxLen
    exact (NativeFixedScaleQuery.foldl_max_bounds _ _).1
  have htwo : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hsc : s + 2 ≤ scaleBound k s σ := by
    unfold scaleBound
    omega
  have hseven : 7 ≤ scaleBound k s σ + 3 := by omega
  have hbase : s + 5 ≤ scaleBound k s σ + 3 := by omega
  have hp6 : 7 ^ 6 ≤ (scaleBound k s σ + 3) ^ 6 :=
    Nat.pow_le_pow_left hseven 6
  have hp2 : (s + 5) ^ 2 ≤ (scaleBound k s σ + 3) ^ 2 :=
    Nat.pow_le_pow_left hbase 2
  have hprod := Nat.mul_le_mul hp6 hp2
  have hcap : 7 ^ 6 * (s + 5) ^ 2 ≤ cap (scaleBound k s σ) := by
    unfold cap
    calc
      7 ^ 6 * (s + 5) ^ 2 ≤ (scaleBound k s σ + 3) ^ 6 *
        (scaleBound k s σ + 3) ^ 2 := hprod
      _ = (scaleBound k s σ + 3) ^ 8 := by ring
  have hnum : NativeEnterRejectedMode.scratch (arenaSize 0 1 s)
      (69 * arenaSize 0 1 s + 22) + 28 < 7 ^ 6 * (s + 5) ^ 2 := by
    rw [power_one_arena_eq]
    norm_num [NativeEnterRejectedMode.scratch]
    nlinarith
  exact hnum.trans_le hcap

lemma sequence_add_eight_le_power_one_arena {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    σ.length + 8 ≤ arenaSize 0 1 s := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hN := hσ.2.2.1
  rw [power_one_arena_eq]
  nlinarith

lemma windowBound_le_power_one_arena {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    windowBound k σ ≤ arenaSize 0 1 s := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hM := Wave12Counting.Arithmetic.windowBound_le hσ
  rw [power_one_arena_eq]
  nlinarith


/- Pruned from .ultramath/smxmks5gs/m1/ReachableCountingImage.lean, lines 391-418. -/

theorem finalUniformImage_initialized {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized 0 1 k s
        (FixedScaleController.observe (initConfig w [k, s])) (FixedScaleController.observe z) →
      z.coinPos = 0 → finalUniformImage w k s σ ops η [] [] 0 z.mem := by
  apply reachableUniformImage_initialized w (scaleBound k s σ) (windowBound k σ)
    (growthBudget 0 1 k s σ)
    (historyRoomBudget (windowBound k σ) σ.length) σ.length 0 1 k s ops hkind
  · exact power_arena_floor 0 1 s
  · exact scratch_power_one_lt_cap_scaleBound hk hσ
  · exact sequence_add_eight_le_power_one_arena hk hσ
  · exact windowBound_le_power_one_arena hk hσ
  · exact firstSource_add_sequence_historyRoomBudget_le_width hk hσ

/-- Standard persistent-image package for the final reachable ledger. -/
theorem finalUniformImage_persistent {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) = if j % 2 = 0 then .runs else .pairs) :
    FixedScaleInterface.PersistentImage 0 1 k s w (finalUniformImage w k s σ ops) := by
  refine ⟨?_, finalUniformImage_initialized hk hσ ops hkind⟩
  intro η
  apply reachableCountingImage_stable
  have h := power_arena_floor 0 1 s
  norm_num [header] at h ⊢
  omega


/-- Dispatcher support at the exact published allocation formula. -/
theorem finalUniformImage_dispatch {w k s : ℕ} (σ : List Op)
    (ops : ℕ → FragmentPass) (space : ℝ)
    (hspace : ((Wave12Counting.allocation 0 1 k s σ : ℕ) : ℝ) ≤ space) :
    FixedScaleInterface.DispatchSupport 0 1 k s σ space
      (finalUniformImage w k s σ ops) := by
  exact dispatchSupport_reachableUniformImage σ space ops (scaleBound k s σ)
    (windowBound k σ) (growthBudget 0 1 k s σ)
    (Wave12Edit.historyRoomBudget (windowBound k σ) σ.length) σ.length
    (fun i => DispatchBound.editHistory_length_le σ i) hspace

end DynApproxIdx.Main.Wave14Counting

namespace DynApproxIdx.Main.Wave12Counting.Arithmetic

open DynBrooks
open FixedScaleController (arenaSize levels)
open FixedScaleInterface
open NativeFallbackImage (growth nameBound spliceBound)
open Wave12Counting
open Wave12Edit (historyNameBound historyRoomBudget)

lemma power_one_arena_le (s : ℕ) (hs : 2 ≤ s) : arenaSize 0 1 s + 2 ≤ 4096 * s ^ 2 := by
  rw [power_one_arena_eq]
  nlinarith


lemma natLog_le_add_two_mul_logb {a n s : ℕ} (hs : 0 < s)
    (h : n ≤ 2 ^ a * s ^ 2) :
    (Nat.log 2 n : ℝ) ≤ a + 2 * Real.logb 2 s := by
  by_cases hn : n = 0
  · have hL : 0 ≤ Real.logb 2 s := Real.logb_nonneg (by norm_num) (by exact_mod_cast hs)
    simp [hn]
    linarith
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hreal : (n : ℝ) ≤ ((2 ^ a * s ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    calc
      (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := Real.natLog_le_logb _ _
      _ ≤ Real.logb 2 (((2 ^ a * s ^ 2 : ℕ)) : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hnpos) hreal
      _ = a + 2 * Real.logb 2 s := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        rw [Real.logb_mul (by positivity) (by positivity)]
        norm_num [Real.logb_pow]


lemma nameBound_power_one_le {s : ℕ} (hs : 2 ≤ s) :
    (nameBound (arenaSize 0 1 s) : ℝ) ≤ 13 + 2 * Real.logb 2 s := by
  have hs0 : 0 < s := by omega
  have hU := power_one_arena_le s hs
  have hp : arenaSize 0 1 s + 2 ≤ 2 ^ 12 * s ^ 2 := by
    norm_num
    omega
  have hlog := natLog_le_add_two_mul_logb (a := 12) hs0 hp
  unfold nameBound
  push_cast
  norm_num at hlog ⊢
  linarith


lemma growth_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (growth (arenaSize 0 1 s) (windowBound k σ) : ℝ) ≤
      279531 * (Real.logb 2 s) ^ 2 := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hn := nameBound_power_one_le hs2
  have hq := spliceBound_window_le (k := k) hσ
  have hn' : (nameBound (arenaSize 0 1 s) : ℝ) ≤ 15 * Real.logb 2 s := by linarith
  have hq' : (spliceBound (windowBound k σ) : ℝ) ≤ 5 * Real.logb 2 s := by linarith
  have hn2 : (nameBound (arenaSize 0 1 s) : ℝ) ^ 2 ≤
      (15 * Real.logb 2 s) ^ 2 := by gcongr
  have hq2 : (spliceBound (windowBound k σ) : ℝ) ^ 2 ≤
      (5 * Real.logb 2 s) ^ 2 := by gcongr
  change ((1120 * nameBound (arenaSize 0 1 s) ^ 2 + 13 +
    1100 * spliceBound (windowBound k σ) ^ 2 + 18 : ℕ) : ℝ) ≤ _
  push_cast
  nlinarith [sq_nonneg (Real.logb 2 s)]


lemma relay_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (CountingAudit.hierarchyRelayAllowance (levels 0 s) : ℝ) ≤
      83164538880000 * (Real.logb 2 s) ^ 4 := by
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hc := clog_real_le (s := s) (by omega)
  have hcLo : 1 ≤ Nat.clog 2 s := by
    exact Nat.clog_pos (by decide : 1 < 2) (by omega)
  have hH : levels 0 s = 96 * Nat.clog 2 s := by
    simp only [FixedScaleController.levels, FixedScaleController.rounds]
    ring
  have hHreal : (levels 0 s : ℝ) ≤ 192 * Real.logb 2 s := by
    rw [hH]
    push_cast
    nlinarith
  have hcub : 3 * (levels 0 s : ℝ) + 4 ≤ 580 * Real.logb 2 s := by
    nlinarith
  change ((levels 0 s * (2220 * (3 * levels 0 s + 4) ^ 3) : ℕ) : ℝ) ≤ _
  push_cast
  calc
    (levels 0 s : ℝ) * (2220 * (3 * (levels 0 s : ℝ) + 4) ^ 3) ≤
        (192 * Real.logb 2 s) * (2220 * (580 * Real.logb 2 s) ^ 3) := by
      gcongr
    _ = 83164538880000 * (Real.logb 2 s) ^ 4 := by ring


lemma growthBudget_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (growthBudget 0 1 k s σ : ℝ) ≤
      (83164538880000 + 279531 : ℝ) * (Real.logb 2 s) ^ 4 := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hg := growth_real_le (k := k) (σ := σ) hk hσ
  have hr := relay_real_le (k := k) (σ := σ) hk hσ
  have hg4 : (growth (arenaSize 0 1 s) (windowBound k σ) : ℝ) ≤
      279531 * (Real.logb 2 s) ^ 4 := by
    have hp : (Real.logb 2 s) ^ 2 ≤ (Real.logb 2 s) ^ 4 := by
      have hL2 : 1 ≤ (Real.logb 2 s) ^ 2 := one_le_pow₀ hL
      nlinarith [sq_nonneg (Real.logb 2 s)]
    nlinarith
  change ((max (growth (arenaSize 0 1 s) (windowBound k σ))
    (CountingAudit.hierarchyRelayAllowance (levels 0 s)) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_max]
  exact max_le (by linarith) (by linarith)


end DynApproxIdx.Main.Wave12Counting.Arithmetic

namespace DynApproxIdx.Main.Wave12Arithmetic

open DynBrooks
open FixedScaleInterface


lemma two_mul_log_le_factor {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    2 * Real.logb 2 s ≤
      (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) := by
  have h := NativeFixedScaleQuery.two_pow_mul_log_le_factor hk hσ
  dsimp only at h
  have hp : (1 : ℝ) ≤ 2 ^ (k - 1) := one_le_pow₀ (by norm_num)
  have hpow : (2 : ℝ) ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hL0 : 0 ≤ Real.logb 2 s := by
    have hL := one_le_logb_of_restricted hk hσ
    linarith
  calc
    2 * Real.logb 2 s = 1 * (2 * Real.logb 2 s) := by ring
    _ ≤ 2 ^ (k - 1) * (2 * Real.logb 2 s) :=
      mul_le_mul_of_nonneg_right hp (mul_nonneg (by norm_num) hL0)
    _ = 2 * 2 ^ (k - 1) * Real.logb 2 s := by ring
    _ = 2 ^ k * Real.logb 2 s := by rw [hpow]
    _ ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k / (Nat.factorial k : ℝ) := h


end DynApproxIdx.Main.Wave12Arithmetic

namespace DynApproxIdx.Main.Wave17Counting

open DynBrooks
open FixedScaleController (arenaSize levels firstSource)
open FixedScaleInterface
open NativeFallbackImage (growth)
open Wave12Counting (windowBound scaleBound initialCells)
open Wave12Edit (historyRoomBudget)
open Wave12Counting.Arithmetic
open Wave12Arithmetic (two_mul_log_le_factor)


lemma baseK17_pos : 0 < baseK17 := by norm_num [baseK17]
lemma countingK17_pos (C₀ : ℕ) : 0 < countingK17 C₀ :=
  baseK17_pos.trans_le (le_max_right _ _)
lemma C₀_le_countingK17 (C₀ : ℕ) : (C₀ : ℝ) ≤ countingK17 C₀ := le_max_left _ _
lemma baseK17_le_countingK17 (C₀ : ℕ) : baseK17 ≤ countingK17 C₀ := le_max_right _ _

@[simp] lemma emittedFootprint_value (H : ℕ) :
    emittedFootprint H = 34 * (H * (2220 * (3 * H + 4) ^ 3)) := by
  rfl

lemma relay_add_emittedFootprint (H : ℕ) :
    CountingAudit.hierarchyRelayAllowance H + emittedFootprint H =
      35 * (H * NativeRelayCommitPatch.charge H) := by
  unfold emittedFootprint CountingAudit.hierarchyRelayAllowance
  ring

lemma growth_le_growthBudget17 (nlevels power k s : ℕ) (σ : List Op) :
    growth (arenaSize nlevels power s) (windowBound k σ) ≤
      growthBudget17 nlevels power k s σ := by
  unfold growthBudget17
  omega

lemma relay_le_growthBudget17 (nlevels power k s : ℕ) (σ : List Op) :
    CountingAudit.hierarchyRelayAllowance (levels nlevels s) ≤
      growthBudget17 nlevels power k s σ := by
  unfold growthBudget17
  omega

lemma emittedFootprint_le_growthBudget17 (nlevels power k s : ℕ) (σ : List Op) :
    emittedFootprint (levels nlevels s) ≤ growthBudget17 nlevels power k s σ := by
  unfold growthBudget17
  omega

lemma growthBudget_le_growthBudget17 (nlevels power k s : ℕ) (σ : List Op) :
    Wave12Counting.growthBudget nlevels power k s σ ≤
      growthBudget17 nlevels power k s σ := by
  unfold Wave12Counting.growthBudget growthBudget17
  apply max_le <;> omega

lemma growthBudget17_eq_growth_add_35_relay (nlevels power k s : ℕ) (σ : List Op) :
    growthBudget17 nlevels power k s σ =
      growth (arenaSize nlevels power s) (windowBound k σ) +
        35 * CountingAudit.hierarchyRelayAllowance (levels nlevels s) := by
  unfold growthBudget17 emittedFootprint
  ring

lemma scaleArithmetic17_e_three {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    ScaleArithmetic 2 3 C₀ (countingK17 C₀) k s := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hL3 : 1 ≤ (Real.logb 2 s) ^ 3 := one_le_pow₀ hL
  have hF : 1 ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ) := one_le_factor hσ
  have hK : (C₀ : ℝ) ≤ countingK17 C₀ := C₀_le_countingK17 C₀
  have hK0 : 0 ≤ countingK17 C₀ := (countingK17_pos C₀).le
  have hbase : baseK17 ≤ countingK17 C₀ := baseK17_le_countingK17 C₀
  dsimp [ScaleArithmetic]
  refine ⟨?_, ?_, ?_⟩
  · calc
      (C₀ : ℝ) * s ≤ countingK17 C₀ * s := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = countingK17 C₀ * s * 1 * 1 := by ring
      _ ≤ countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by gcongr
  · have hb : (4 : ℝ) ≤ baseK17 := by norm_num [baseK17]
    nlinarith
  · have hb : (FixedScaleDispatch.overhead + 4 : ℝ) ≤ baseK17 := by
      rw [Wave6Cells.overhead_eq_640]
      norm_num [baseK17]
    calc
      (FixedScaleDispatch.overhead + 4 : ℝ) ≤ baseK17 := hb
      _ ≤ countingK17 C₀ := hbase
      _ = countingK17 C₀ * 1 * 1 := by ring
      _ ≤ countingK17 C₀ * (Real.logb 2 s) ^ 3 *
          ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
            (Nat.factorial k : ℝ)) := by
        gcongr

lemma growthBudget17_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (growthBudget17 0 1 k s σ : ℝ) ≤
      (35 * 83164538880000 + 279531 : ℝ) * (Real.logb 2 s) ^ 4 := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hg := growth_real_le (k := k) (σ := σ) hk hσ
  have hr := relay_real_le (k := k) (σ := σ) hk hσ
  have hg4 : (growth (arenaSize 0 1 s) (windowBound k σ) : ℝ) ≤
      279531 * (Real.logb 2 s) ^ 4 := by
    have hp : (Real.logb 2 s) ^ 2 ≤ (Real.logb 2 s) ^ 4 := by
      have hL2 : 1 ≤ (Real.logb 2 s) ^ 2 := one_le_pow₀ hL
      nlinarith [sq_nonneg (Real.logb 2 s)]
    nlinarith
  unfold growthBudget17 emittedFootprint
  push_cast
  nlinarith


/-- The published initial-cell formula is `13 + 5 * levels`; at level zero
this is `13 + 480 * clog₂ s`. -/
lemma initialCells17_real_le {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (initialCells 0 s : ℝ) ≤ 973 * Real.logb 2 s := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hs : 0 < s := by
    have hp : 0 < 2 ^ k := pow_pos (by omega) _
    have hs' := hσ.2.1
    omega
  have hc := clog_real_le (s := s) hs
  change ((13 + 5 * levels 0 s : ℕ) : ℝ) ≤ _
  have hH : levels 0 s = 96 * Nat.clog 2 s := by
    simp only [FixedScaleController.levels, FixedScaleController.rounds]
    ring
  rw [hH]
  push_cast
  nlinarith


lemma allocation17_real_le_aux {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (allocation17 0 1 k s σ : ℝ) ≤
      (4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) *
        s * (Real.logb 2 s) ^ 4 := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hE := growthBudget17_real_le (k := k) (σ := σ) hk hσ
  have hI := initialCells17_real_le (k := k) (σ := σ) hk hσ
  have hN : σ.length ≤ 4 * s := hσ.2.2.1
  have hM := windowBound_le hσ
  have hNR : (σ.length : ℝ) ≤ 4 * (s : ℝ) := by exact_mod_cast hN
  have hMR : (windowBound k σ : ℝ) ≤ 4 * (s : ℝ) + 2 := by exact_mod_cast hM
  have hmul : ((σ.length * growthBudget17 0 1 k s σ : ℕ) : ℝ) ≤
      4 * (35 * 83164538880000 + 279531 : ℝ) * s *
        (Real.logb 2 s) ^ 4 := by
    push_cast
    calc
      (σ.length : ℝ) * (growthBudget17 0 1 k s σ : ℝ) ≤
          (4 * s : ℝ) * (growthBudget17 0 1 k s σ : ℝ) := by gcongr
      _ ≤ (4 * s : ℝ) *
          ((35 * 83164538880000 + 279531 : ℝ) * (Real.logb 2 s) ^ 4) := by
        gcongr
      _ = 4 * (35 * 83164538880000 + 279531 : ℝ) * s *
          (Real.logb 2 s) ^ 4 := by ring
  push_cast at hmul
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (show 1 ≤ s by omega)
  have hsL1 : (1 : ℝ) ≤ (s : ℝ) * Real.logb 2 s := by
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ (s : ℝ) * Real.logb 2 s := by gcongr
  have hLs : Real.logb 2 s ≤ (s : ℝ) * Real.logb 2 s := by
    calc
      Real.logb 2 s = 1 * Real.logb 2 s := by ring
      _ ≤ (s : ℝ) * Real.logb 2 s :=
        mul_le_mul_of_nonneg_right hsR (by positivity)
  have hssL : (s : ℝ) ≤ (s : ℝ) * Real.logb 2 s :=
    le_mul_of_one_le_right (by positivity) hL
  have hsmall : (initialCells 0 s : ℝ) + 2 * (windowBound k σ : ℝ) + 777 ≤
      1762 * s * Real.logb 2 s := by
    have h973 := mul_le_mul_of_nonneg_left hLs (by norm_num : (0 : ℝ) ≤ 973)
    have h8 := mul_le_mul_of_nonneg_left hssL (by norm_num : (0 : ℝ) ≤ 8)
    have h781 : (781 : ℝ) ≤ 781 * ((s : ℝ) * Real.logb 2 s) := by
      calc
        (781 : ℝ) = 781 * 1 := by ring
        _ ≤ 781 * ((s : ℝ) * Real.logb 2 s) :=
          mul_le_mul_of_nonneg_left hsL1 (by positivity)
    nlinarith
  unfold allocation17
  calc
    ((initialCells 0 s + σ.length * growthBudget17 0 1 k s σ +
        2 * windowBound k σ + 777 : ℕ) : ℝ) =
      (initialCells 0 s : ℝ) + (σ.length : ℝ) * (growthBudget17 0 1 k s σ : ℝ) +
        2 * (windowBound k σ : ℝ) + 777 := by
      push_cast
      ring
    _ ≤ (4 * (35 * 83164538880000 + 279531 : ℝ) * s *
        (Real.logb 2 s) ^ 4) + 1762 * s * Real.logb 2 s := by
      linarith
    _ ≤ (4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) * s *
        (Real.logb 2 s) ^ 4 := by
      have hsL : (s : ℝ) * Real.logb 2 s ≤ (s : ℝ) * (Real.logb 2 s) ^ 4 := by
        have hp : (1 : ℝ) ≤ (Real.logb 2 s) ^ 3 := one_le_pow₀ hL
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ s by positivity)
          (show 0 ≤ Real.logb 2 s by linarith)]
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ s by positivity)
        (show 0 ≤ Real.logb 2 s by linarith)]

/-- The full D01 cell-space inequality at the enlarged allowance. -/
theorem counting_space17_e_three {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤
      countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have haux := allocation17_real_le_aux (k := k) (σ := σ) hk hσ
  have hF := two_mul_log_le_factor (k := k) (σ := σ) hk hσ
  have hK := baseK17_le_countingK17 C₀
  have hfactor : 2 * baseK17 * (s : ℝ) * (Real.logb 2 s) ^ 4 ≤
      countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
    calc
      2 * baseK17 * (s : ℝ) * (Real.logb 2 s) ^ 4 =
          (baseK17 * s) * (2 * Real.logb 2 s) * (Real.logb 2 s) ^ 3 := by ring
      _ ≤ (countingK17 C₀ * s) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
        have hKs0 : 0 ≤ countingK17 C₀ * (s : ℝ) :=
          mul_nonneg (countingK17_pos C₀).le (by positivity)
        gcongr
      _ = countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by ring
  calc
    ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤
        (4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) *
          s * (Real.logb 2 s) ^ 4 := haux
    _ ≤ 2 * baseK17 * (s : ℝ) * (Real.logb 2 s) ^ 4 := by
      have hc : (4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) ≤
          2 * baseK17 := by
        norm_num [baseK17]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ s))
        (by positivity)
    _ ≤ countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := hfactor


/-- The two E17 arithmetic certificates used by the closing assembly. -/
theorem arithmetic17_package {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    ScaleArithmetic 2 3 C₀ (countingK17 C₀) k s ∧
    ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤
      countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
  exact ⟨scaleArithmetic17_e_three hk hσ C₀,
    counting_space17_e_three hk hσ C₀⟩

end DynApproxIdx.Main.Wave17Counting


namespace DynApproxIdx.Main.CountingAudit
 theorem controller_levels_at_zero (s : ℕ) :
    FixedScaleController.levels 0 s = 96 * Nat.clog 2 s := by
  simp only [FixedScaleController.levels, FixedScaleController.rounds]
  ring
 theorem hierarchyRelayAllowance_value (H : ℕ) :
    hierarchyRelayAllowance H = H * (2220 * (3 * H + 4) ^ 3) := by
  rfl
end DynApproxIdx.Main.CountingAudit

namespace DynApproxIdx.Main.Wave17Counting
open DynBrooks
open FixedScaleController (arenaSize firstSource)
open Wave12Counting (windowBound)
open Wave12Edit (historyRoomBudget)
 theorem sequence_historyRoomBudget17_le_width {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 s) :=
  Wave12Counting.Arithmetic.sequence_historyRoomBudget_le_width hk hσ
 theorem firstSource_add_sequence_historyRoomBudget17_le_width
    {k s : ℕ} {σ : List Op} (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    firstSource 0 s + σ.length * historyRoomBudget (windowBound k σ) σ.length ≤
      NativeEnterRejectedMode.width (arenaSize 0 1 s) :=
  Wave14Counting.firstSource_add_sequence_historyRoomBudget_le_width hk hσ
end DynApproxIdx.Main.Wave17Counting


namespace DynApproxIdx.Main.NativeSimpleEdit
open DynBrooks RangeTree.RAM
open FixedScaleController (header observe)
open FixedScaleDispatch (Header)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeAssembleFixedScale (RunHandler)
open NativeRestrictedTrace (OperationResult)

theorem run_add_prefix {w : ℕ} (R : Program) (η : ℕ → BitVec w) (u : Config w)
    (a b : ℕ) : run R η u (a+b) = run R η (run R η u a) b := by
  unfold run
  rw [Nat.add_comm, Function.iterate_add_apply]

theorem leReal_mono {x y : ℕ∞} {space : ℝ} (hxy : x ≤ y) (hy : LeReal y space) :
    LeReal x space := by
  rcases hy with ⟨m, hym, hm⟩
  rw [hym] at hxy
  rcases ENat.le_natCast_iff.mp hxy with ⟨n, hn, hnm⟩
  refine ⟨n, hn, ?_⟩
  exact (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)).trans hm

theorem usedCells_le_of_frame {w : ℕ} {v u : Config w}
    (hframe : ∀ j, 128 ≤ j → u.mem j = v.mem j) :
    usedCells u ≤ usedCells v + (128 : ℕ) := by
  have hsub : {a | u.mem a ≠ 0} ⊆ {a | v.mem a ≠ 0} ∪ Set.Iio 128 := by
    intro a ha
    by_cases h128 : 128 ≤ a
    · left
      change v.mem a ≠ 0
      rw [← hframe a h128]
      exact ha
    · right
      exact Nat.lt_of_not_ge h128
  unfold usedCells
  calc
    {a | u.mem a ≠ 0}.encard ≤ ({a | v.mem a ≠ 0} ∪ Set.Iio 128).encard :=
      Set.encard_le_encard hsub
    _ ≤ {a | v.mem a ≠ 0}.encard + (Set.Iio 128).encard := Set.encard_union_le _ _
    _ = {a | v.mem a ≠ 0}.encard + (128 : ℕ) := by
      rw [show (Set.Iio (128 : ℕ)).encard = (128 : ℕ∞) from Set.Nat.encard_range 128]
      simp

theorem matches_observe {w : ℕ} (c : Config w) : Matches (observe c) (view c) := by
  refine ⟨?_, rfl, rfl⟩
  intro i hi
  rfl

theorem block_code_length (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc with
  | skip => rfl
  | prim => rfl
  | seq x y ihx ihy => simp [Block.code, Block.size, ihx, ihy]
  | branch r x y ihx ihy => simp [Block.code, Block.size, ihx, ihy]; omega
  | loop r x ih => simp [Block.code, Block.size, ih]; omega

theorem at_middle (pre frag post : Program) : At (pre++frag++post) pre.length frag := by
  rw [List.append_assoc]
  intro i hi
  simp only [List.getElem?_append]
  rw [if_neg (by omega)]
  simp [hi]

theorem At.left {P : Program} {pc : ℕ} {a b : Program} (h : At P pc (a++b)) : At P pc a := by
  intro i hi
  have hab := h i (by simp; omega)
  simpa [List.getElem?_append, hi] using hab

theorem At.right {P : Program} {pc : ℕ} {a b : Program} (h : At P pc (a++b)) :
    At P (pc+a.length) b := by
  intro i hi
  have hab := h (a.length+i) (by simp; omega)
  simpa [List.getElem?_append, hi, Nat.add_assoc] using hab

theorem directQueryFront_length (entry residual : ℕ) :
    (directQueryFront entry residual).length=34 := by
  rfl

theorem routine_length (entry update residual : ℕ) :
    entry+(FixedScaleDispatch.routine entry update residual).length =
      FixedScaleDispatch.endPc entry := by
  simp only [FixedScaleDispatch.routine, List.length_append, List.length_cons,
    List.length_nil, block_code_length, directQueryFront_length]
  unfold FixedScaleDispatch.endPc FixedScaleDispatch.commitPc FixedScaleDispatch.frontPc
  omega

theorem validFrom_get_valid {T : List ℕ} {σ : List Op} (hv : ValidFrom T σ) :
    ∀ {i : ℕ} {o : Op}, σ[i]?=some o →
      o.Valid ((σ.take i).foldl (fun X op => op.apply X) T) := by
  induction σ generalizing T with
  | nil => intro i o h; simp at h
  | cons a σ ih =>
      intro i o hop
      rcases hv with ⟨ha, hrest⟩
      cases i with
      | zero =>
          simp at hop
          subst o
          simpa using ha
      | succ i =>
          simpa using ih hrest (T := a.apply T) (i := i) (o := o) hop

theorem restricted_get_valid {k s i : ℕ} {σ : List Op} {o : Op}
    (hseq : RestrictedSeq k s σ) (hop : σ[i]?=some o) : o.Valid (textAt σ i) :=
  validFrom_get_valid hseq.1 hop

end DynApproxIdx.Main.NativeSimpleEdit


namespace DynApproxIdx.Main.NativeSimpleEdit

open DynBrooks
open RangeTree.RAM
open FixedScaleController (header observe)
open FixedScaleDispatch (Header)
open NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open NativeAssembleFixedScale (RunHandler)
open NativeRestrictedTrace (OperationResult)

/- An edit body with an explicit additive cell-growth allowance.  The time
bound remains `limit`; `slack` occurs only in the space bound. -/
/-- Zero-slack bodies are the original raw-edit bodies. -/
def EditBody.toSlack {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {image : Image w} {σ : List Op} {k commit i : ℕ} {u : Config w}
    {limit : ℕ} (body : EditBody R η image σ k commit i u limit) :
    EditBodySlack R η image σ k commit i u limit 0 where
  cost := body.cost
  pc := body.pc
  input := body.input
  output := body.output
  header := body.header
  nextImage := body.nextImage
  cost_le := body.cost_le
  no_earlier := body.no_earlier
  stepwise_space := by
    intro j hj
    calc
      usedCells (run R η u j) ≤ usedCells u + (j : ℕ) := body.stepwise_space j hj
      _ ≤ usedCells u + (limit : ℕ∞) + (0 : ℕ∞) := by
        simp only [add_zero]
        apply add_le_add (le_refl _)
        exact_mod_cast (Nat.le_trans hj body.cost_le)

/-- Forget the terminal image of a raw body and retain its physical prefix.
The header is the successor-text header, as required before directory repair. -/
def EditBody.toSuccessorPrefix {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {image : Image w} {σ : List Op} {k commit i : ℕ} {u : Config w}
    {limit : ℕ} (body : EditBody R η image σ k commit i u limit) :
    EditPrefix R η u commit k (textAt σ (i+1)).length i limit where
  cost := body.cost
  cost_le := body.cost_le
  pc := body.pc
  input := body.input
  output := body.output
  header := body.header
  no_earlier := body.no_earlier
  stepwise_space := body.stepwise_space

/-- Sequence a zero-slack physical prefix with a slack-carrying suffix. -/
def prependEditBodySlack {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {image : Image w} {σ : List Op} {k rawStart commit i oldLength : ℕ}
    {u : Config w} {a b slack : ℕ}
    (pre : EditPrefix R η u rawStart k oldLength i a)
    (body : EditBodySlack R η image σ k commit i
      (run R η u pre.cost) b slack) :
    EditBodySlack R η image σ k commit i u (a+b) slack where
  cost := pre.cost + body.cost
  pc := by rw [run_add_prefix]; exact body.pc
  input := by rw [run_add_prefix]; exact body.input
  output := by rw [run_add_prefix, body.output, pre.output]
  header := by rw [run_add_prefix]; exact body.header
  nextImage := by rw [run_add_prefix]; exact body.nextImage
  cost_le := Nat.add_le_add pre.cost_le body.cost_le
  no_earlier := by
    intro j hj
    by_cases hja : j < pre.cost
    · exact pre.no_earlier j hja
    · have hja' : pre.cost ≤ j := Nat.le_of_not_gt hja
      have hjb : j-pre.cost < body.cost := by omega
      have hdecomp : pre.cost+(j-pre.cost) = j := Nat.add_sub_cancel' hja'
      rw [← hdecomp, run_add_prefix]
      exact body.no_earlier (j-pre.cost) hjb
  stepwise_space := by
    intro j hj
    by_cases hja : j < pre.cost
    · have hjab : j ≤ a+b := Nat.le_trans hj (Nat.le_trans
        (Nat.add_le_add pre.cost_le body.cost_le) (le_refl _))
      calc
        usedCells (run R η u j) ≤ usedCells u + (j : ℕ) := pre.stepwise_space j (by omega)
        _ ≤ usedCells u + (j : ℕ∞) + (slack : ℕ∞) := self_le_add_right _ _
        _ ≤ usedCells u + ((a+b : ℕ) : ℕ∞) + (slack : ℕ∞) := by
          apply add_le_add _ (le_refl _)
          apply add_le_add (le_refl _)
          exact_mod_cast hjab
    · have hja' : pre.cost ≤ j := Nat.le_of_not_gt hja
      have hjb : j-pre.cost ≤ body.cost := by omega
      have hdecomp : pre.cost+(j-pre.cost) = j := Nat.add_sub_cancel' hja'
      conv_lhs => rw [← hdecomp, run_add_prefix]
      calc
        usedCells (run R η (run R η u pre.cost) (j-pre.cost)) ≤
            usedCells (run R η u pre.cost) + (b : ℕ∞) + (slack : ℕ∞) :=
          body.stepwise_space (j-pre.cost) hjb
        _ ≤ (usedCells u + (a : ℕ∞)) + (b : ℕ∞) + (slack : ℕ∞) := by
          apply add_le_add _ (le_refl _)
          apply add_le_add _ (le_refl _)
          exact (pre.stepwise_space pre.cost (le_refl _)).trans
            (add_le_add (le_refl _) (by exact_mod_cast pre.cost_le))
        _ = usedCells u + ((a+b : ℕ) : ℕ∞) + (slack : ℕ∞) := by
          simp only [Nat.cast_add, add_assoc, add_comm, add_left_comm]

/-- A raw successor followed by directory repair.  The raw body's terminal
image is deliberately forgotten: only its physical prefix is reused, while
the directory suffix supplies the final reachable image. -/
def rawEditThenSlack {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {rawImage finalImage : Image w} {σ : List Op} {k rawStart commit i : ℕ}
    {u : Config w} {a b slack : ℕ}
    (raw : EditBody R η rawImage σ k rawStart i u a)
    (directory : EditBodySlack R η finalImage σ k commit i
      (run R η u raw.cost) b slack) :
    EditBodySlack R η finalImage σ k commit i u (a+b) slack :=
  prependEditBodySlack raw.toSuccessorPrefix directory

/-- Add the initial conditional-seed/raw prefix around the raw-and-directory
composition.  This is the physical body of `combinedUpdateBody`; its three
instruction bounds occur in the same order as execution. -/
def prependRawDirectoryBody {w : ℕ} {R : Program} {η : ℕ → BitVec w}
    {rawImage finalImage : Image w} {σ : List Op}
    {k rawStart directoryStart exitPC i oldLength : ℕ}
    {u : Config w} {a b c slack : ℕ}
    (pre : EditPrefix R η u rawStart k oldLength i a)
    (raw : EditBody R η rawImage σ k directoryStart i
      (run R η u pre.cost) b)
    (directory : EditBodySlack R η finalImage σ k exitPC i
      (run R η (run R η u pre.cost) raw.cost) c slack) :
    EditBodySlack R η finalImage σ k exitPC i u (a + (b + c)) slack :=
  prependEditBodySlack pre (rawEditThenSlack raw directory)

/-- Close the exact `RunHandler` from a slack-carrying body and the proved
shared commit.  Only the room inequality, not the residual time inequality,
contains `slack`. -/
theorem runHandler_of_editBodySlack {w A : ℕ} {R : Program} {η : ℕ → BitVec w}
    {image : Image w} {σ : List Op} {k entry commit i : ℕ} {o : Op}
    {space budget : ℝ} {good : Prop} {u : Config w} {limit slack : ℕ}
    (body : EditBodySlack R η image σ k commit i u limit slack)
    (hstable : Stable image)
    (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hAt : At R commit (NativeCommitFixedScaleOperation.code commit entry))
    (hnext : R[entry]? = some (.read 0))
    (hcapHeader : header+3 < cap A) (hcapCount : i+1 < cap A)
    (hwideCommit : (8*(FixedScaleDispatch.increment.degree+1))*Nat.clog 2 (A+3) ≤ w)
    (hroom : LeReal
      (usedCells u+(((limit+slack)+NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space)
    (htime : good →
      (((limit+NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ) : ℝ) ≤ budget) :
    RunHandler R η (Invariant image σ k entry) i k (textAt σ i) o space budget good u := by
  have hcapCell : NativeCommitFixedScaleOperation.cell < cap A := by
    unfold NativeCommitFixedScaleOperation.cell
    omega
  have hcell : 128 ≤ NativeCommitFixedScaleOperation.cell := by
    norm_num [NativeCommitFixedScaleOperation.cell, header]
  obtain ⟨b, hbCost, hbPc, hbComplete, hbCompleteOption, hbTime, hbCount,
      hbInput, hbOutput, hbOutside, hbEarly, hbSpace⟩ :=
    native_commit_fixed_scale_operation A w i commit entry R η
      (run R η u body.cost) (observe (run R η u body.cost))
      hcell hcapCell hcapCount hwideCommit body.pc hAt hnext
      (matches_observe _) body.input body.header.2.2
  have hcost : body.cost+b ≤ limit+NativeCommitFixedScaleOperation.allowance :=
    Nat.add_le_add body.cost_le hbCost
  have hpreserve (j : ℕ) (hj : 128 ≤ j)
      (hne : j ≠ NativeCommitFixedScaleOperation.cell) :
      (run R η (run R η u body.cost) b).mem j = (run R η u body.cost).mem j :=
    hbOutside j (Or.inr hj) hne
  have hk : ((run R η (run R η u body.cost) b).mem header).toNat = k := by
    rw [hpreserve header (by norm_num [header])
      (by norm_num [NativeCommitFixedScaleOperation.cell, header])]
    exact body.header.1
  have hlen : ((run R η (run R η u body.cost) b).mem (header+3)).toNat =
      (textAt σ (i+1)).length := by
    rw [hpreserve (header+3) (by norm_num [header])
      (by norm_num [NativeCommitFixedScaleOperation.cell, header])]
    exact body.header.2.1
  have hcount : ((run R η (run R η u body.cost) b).mem (header+2)).toNat = i+1 := by
    simpa [NativeCommitFixedScaleOperation.cell] using hbCount
  have hframe : ∀ j, 128 ≤ j → j ≠ header+2 →
      (run R η (run R η u body.cost) b).mem j = (run R η u body.cost).mem j := by
    intro j hj hne
    apply hpreserve j hj
    simpa [NativeCommitFixedScaleOperation.cell] using hne
  have himage : image (editHistory σ (i+1)) (textAt σ (i+1))
      (run R η (run R η u body.cost) b).coinPos
      (run R η (run R η u body.cost) b).mem := by
    have hdCoin : (run R η (run R η u body.cost) b).coinPos =
        (run R η u body.cost).coinPos := (hbSpace b (le_refl b)).1
    rw [hdCoin]
    exact hstable _ _ (run R η u body.cost).coinPos (run R η u body.cost).mem
      (run R η (run R η u body.cost) b).mem body.nextImage hframe
  have hresult : OperationResult k (textAt σ i) o [] := by
    cases o <;> simp_all [OperationResult]
  refine ⟨body.cost+b, [], ?_, ?_, ?_, ?_, ?_, hresult, ?_⟩
  · rw [run_add_prefix]
    exact hbComplete
  · intro j hj
    by_cases hja : j < body.cost
    · exact body.no_earlier j hja
    · have hja' : body.cost ≤ j := Nat.le_of_not_gt hja
      have hjb : j-body.cost < b := by omega
      have hdecomp : body.cost+(j-body.cost) = j := Nat.add_sub_cancel' hja'
      rw [← hdecomp, run_add_prefix]
      exact hbEarly (j-body.cost) hjb
  · intro j hj
    apply leReal_mono
      (y := usedCells u+((((limit+slack)+NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)))
      ?_ hroom
    by_cases hja : j < body.cost
    · calc
        usedCells (run R η u j) ≤ usedCells u + (limit : ℕ∞) + (slack : ℕ∞) :=
          body.stepwise_space j (by omega)
        _ ≤ usedCells u+((((limit+slack)+NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) := by
          rw [Nat.cast_add, Nat.cast_add]
          simpa only [add_assoc] using self_le_add_right
            (usedCells u + (limit : ℕ∞) + (slack : ℕ∞))
            (NativeCommitFixedScaleOperation.allowance : ℕ∞)
    · have hja' : body.cost ≤ j := Nat.le_of_not_gt hja
      have hjb : j-body.cost ≤ b := by omega
      have hdecomp : body.cost+(j-body.cost) = j := Nat.add_sub_cancel' hja'
      rw [← hdecomp, run_add_prefix]
      calc
        usedCells (run R η (run R η u body.cost) (j-body.cost)) ≤
            usedCells (run R η u body.cost)+(NativeCommitFixedScaleOperation.allowance : ℕ) :=
          (hbSpace (j-body.cost) hjb).2
        _ ≤ (usedCells u+(limit : ℕ)+(slack : ℕ))+
            (NativeCommitFixedScaleOperation.allowance : ℕ) := by
          apply add_le_add _ (le_refl _)
          exact body.stepwise_space body.cost (le_refl _)
        _ = usedCells u+((((limit+slack)+NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) := by
          rw [Nat.cast_add, Nat.cast_add]
          ac_rfl
        _ ≤ usedCells u+((((limit+slack)+NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) :=
          le_refl _
  · rw [run_add_prefix]
    exact ⟨hbPc, hbInput, ⟨hk, hlen, hcount⟩, himage⟩
  · rw [run_add_prefix, hbOutput, body.output]
    simp
  · intro hg
    exact (by exact_mod_cast hcost : ((body.cost+b : ℕ) : ℝ) ≤
      ((limit+NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ)).trans (htime hg)

end DynApproxIdx.Main.NativeSimpleEdit


namespace DynApproxIdx.Main.FixedScaleInterface
open DynBrooks

end DynApproxIdx.Main.FixedScaleInterface


namespace DynApproxIdx.Main.FixedScaleInterface
open DynBrooks
open RangeTree.RAM
open FixedScaleController (header)
open FixedScaleDispatch (machine startPc endPc charge overhead)
open NativeAssembleCoinFixedScale (Handoff)
open NativeDirectFixedScaleInvariant (Image Stable Invariant)
open NativeSimpleEdit (EditBody block_code_length)

/-- The custom update block is installed at `endPc entry`, for every choice of
update and query programs.  This is the generic form of the simple-block layout
theorem in `EditRun`. -/
theorem machine_update_at_general (levels power : ℕ) (updates queries : ℕ → Program) :
    let entry := startPc levels power
    let upd := endPc entry
    At (machine levels power updates queries) upd (updates upd) := by
  let entry := startPc levels power
  let upd := endPc entry
  let hard := upd + (updates upd).length
  let pre := (FixedScaleController.initProgram levels power).emit.code 0 ++
    FixedScaleDispatch.routine entry upd hard
  have hlen : upd = pre.length := by
    calc
      upd = entry + (FixedScaleDispatch.routine entry upd hard).length :=
        (NativeSimpleEdit.routine_length entry upd hard).symm
      _ = pre.length := by
        simp [pre, block_code_length, entry, startPc]
  have hAt := NativeSimpleEdit.at_middle pre (updates upd) (queries hard)
  rw [← hlen] at hAt
  exact hAt

/-- The shared fixed-scale entry is the blocking operation read, independently
of the installed update program. -/
theorem machine_entry_read_general (levels power : ℕ) (updates queries : ℕ → Program) :
    let entry := startPc levels power
    (machine levels power updates queries)[entry]? = some (.read 0) := by
  let entry := startPc levels power
  let upd := endPc entry
  let hard := upd + (updates upd).length
  let pre := (FixedScaleController.initProgram levels power).emit.code 0
  let post := updates upd ++ queries hard
  have hpre : pre.length = entry := by
    simp [pre, entry, startPc, block_code_length]
  have hAt := NativeSimpleEdit.at_middle pre
    (FixedScaleDispatch.routine entry upd hard) post
  rw [hpre] at hAt
  have hroutine : At (machine levels power updates queries) entry
      (FixedScaleDispatch.routine entry upd hard) := by
    simpa only [machine, pre, post, List.append_assoc] using hAt
  have h0 := hroutine 0 (by
    simp [FixedScaleDispatch.routine, FixedScaleDispatch.decode,
      Cmd.emit, Block.code])
  simpa [FixedScaleDispatch.routine, FixedScaleDispatch.decode,
    Cmd.emit, Block.code, Prim.instr, List.getElem?_append] using h0

/- An arbitrary native body followed by the shared operation-counter commit. -/
/-- The two code-layout fields of `SolidEditBody` are automatic for
`committedUpdates`. -/
theorem committedUpdates_layout (levels power : ℕ) (body : ℕ → Program)
    (queries : ℕ → Program) :
    let entry := startPc levels power
    let upd := endPc entry
    let R := machine levels power (committedUpdates entry body) queries
    At R (upd + (body upd).length)
        (NativeCommitFixedScaleOperation.code (upd + (body upd).length) entry) ∧
      R[entry]? = some (.read 0) := by
  dsimp only
  have hAt := machine_update_at_general levels power (committedUpdates
    (startPc levels power) body) queries
  have hright := NativeSimpleEdit.At.right hAt
  exact ⟨by simpa only [committedUpdates] using hright,
    machine_entry_read_general levels power (committedUpdates
      (startPc levels power) body) queries⟩
end DynApproxIdx.Main.FixedScaleInterface


namespace DynApproxIdx.Main.Wave7Independent
open DynBrooks RangeTree.RAM
open NativeRejectedHardQuery (flagCell)
end DynApproxIdx.Main.Wave7Independent

namespace DynApproxIdx.Main.Wave12Edit
open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory observe)
open NativeRejectedHardQuery (flagCell)
open NativeLetterIngress (Edit allocated duration)
open NativeRawBaseEditMeaning (replacement edited)
open RangeTree.RAM.Expr (reg)

end DynApproxIdx.Main.Wave12Edit

namespace DynApproxIdx.Main.Wave16Edit
open DynBrooks RangeTree.RAM
open FixedScaleController (directory)
open FixedScaleInterface
open Wave12Edit

lemma fallbackWidth_le_handlerWidth (d₀ : ℕ) :
    NativeFallbackFits.fallbackWidth ≤ handlerWidth d₀ := Nat.le_max_right _ _

end DynApproxIdx.Main.Wave16Edit

namespace DynApproxIdx.Main.Wave9RouteA
open DynBrooks
open NativeLetterIngress

@[simp] theorem editOfOp_operation {o : Op}
    (ho : ∀ κ pat, o ≠ .qry κ pat) :
    (editOfOp o).operation (FixedScaleInterface.updatePosition o) = o := by
  cases o with
  | ins p a => rfl
  | del p => rfl
  | qry κ pat => exact (ho κ pat rfl).elim

end DynApproxIdx.Main.Wave9RouteA


namespace DynApproxIdx.Main.Wave12Edit
open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header directory observe)
open NativeFallbackImage (growth nameBound spliceBound)
open NativeLetterIngress (Edit allocated duration)
open NativeRawBaseEditMeaning (replacement)
open NativeDirectFixedScaleInvariant (editHistory)
open Wave9RouteA (editOfOp)
lemma nameLog_le_nameBound_of_live {R U inv B top : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {s : NatState}
    (h : NativeRejectedLive.Live R U inv B top t L old T s) :
    SignatureArena.nameLog t ≤ nameBound U := by
  have hlength : L.length = optCount t := by
    simpa [OrderedNameTable.count, optCount] using h.model.2.2.1
  have hle : optCount t + 2 ≤ U + 2 := by
    have hU := h.arena.2.2
    omega
  have hlog := Nat.log_mono_right (b := 2) hle
  exact Nat.add_le_add_right hlog 1

lemma sound_replacement (e : Edit) (id : ℕ) : Sound orderOps (replacement e id) := by
  cases e with
  | insertion a =>
      intro x hx
      simp only [replacement, Option.mem_some_iff] at hx
      subst x
      exact Good.leaf _
  | deletion =>
      intro x hx
      simp [replacement] at hx

lemma optCount_replacement (e : Edit) (id : ℕ) :
    optCount (replacement e id) = e.newLength := by
  cases e <;> rfl

lemma textAt_succ_native_edit {σ : List Op} {opIdx pos : ℕ} {e : Edit}
    (h : σ[opIdx]? = some (e.operation pos)) :
    textAt σ (opIdx + 1) = (e.operation pos).apply (textAt σ opIdx) := by
  rw [textAt, textAt, List.take_add_one, h]
  simp

lemma editHistory_succ_native_edit {σ : List Op} {opIdx pos : ℕ} {e : Edit}
    (h : σ[opIdx]? = some (e.operation pos)) :
    editHistory σ (opIdx + 1) = editHistory σ opIdx ++ [e.operation pos] := by
  simp only [editHistory, List.take_add_one, h, Option.toList_some, List.filter_append]
  cases e <;> simp [Edit.operation, NativeDirectFixedScaleInvariant.isEdit]

lemma textAt_length_le_maxLen (k : ℕ) (σ : List Op) (i : ℕ) (hi : i ≤ σ.length) :
    (textAt σ i).length ≤ maxLen k σ := by
  unfold maxLen
  apply (NativeFixedScaleQuery.foldl_max_bounds _ _).2
  simp only [List.mem_map, List.mem_range]
  exact ⟨i, by omega, rfl⟩

lemma textAt_length_lt_windowBound {k : ℕ} (hk : 1 ≤ k) (σ : List Op)
    (i : ℕ) (hi : i ≤ σ.length) :
    (textAt σ i).length < Wave12Counting.windowBound k σ := by
  have h := textAt_length_le_maxLen k σ i hi
  unfold Wave12Counting.windowBound
  omega
lemma edit_sum_lt_windowBound {k s : ℕ} {σ : List Op} {opIdx : ℕ} {o : Op}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ) (hop : σ[opIdx]? = some o)
    (ho : ∀ κ pat, o ≠ .qry κ pat) :
    (textAt σ opIdx).length + (editOfOp o).newLength <
      Wave12Counting.windowBound k σ := by
  have hidx : opIdx < σ.length := by
    by_contra h
    have hnone : σ[opIdx]? = none := List.getElem?_eq_none (by omega)
    rw [hnone] at hop
    contradiction
  have heop := Wave9RouteA.editOfOp_operation ho
  cases o with
  | ins p a =>
      have hnext := textAt_length_lt_windowBound hk σ (opIdx + 1) (by omega)
      have hs := textAt_succ_native_edit
        (σ := σ) (opIdx := opIdx) (pos := p) (e := .insertion a) hop
      rw [hs] at hnext
      simp only [Wave9RouteA.editOfOp, Edit.newLength]
      simp only [Edit.operation, Op.apply, List.length_append, List.length_cons,
        List.length_drop, List.length_take] at hnext
      have htd : ((textAt σ opIdx).take p).length + ((textAt σ opIdx).drop p).length =
          (textAt σ opIdx).length := by
        rw [← List.length_append, List.take_append_drop]
      omega
  | del p =>
      simpa [Wave9RouteA.editOfOp, Edit.newLength] using
        textAt_length_lt_windowBound hk σ opIdx (by omega)
  | qry κ pat => exact (ho κ pat rfl).elim
end DynApproxIdx.Main.Wave12Edit

namespace DynApproxIdx.Main.Wave13Edit
open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (arenaSize levels)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeFallbackImage (editCost growth depthBound nameBound spliceBound)
open NativeLetterIngress (Edit allocated duration)
open NativeRawBaseEditMeaning (replacement)
open NativeAssembleCoinFixedScale (Handoff)
open Wave12Edit Wave12Counting Wave12Counting.Arithmetic
/-- Every good 2--3 tree has at least `2^height` leaves. -/
lemma two_pow_height_le_count {α β : Type} {o : Ops α β} {h : ℕ}
    {t : MeasuredSequence.Tree α β} (hg : Good o h t) : 2 ^ h ≤ t.count := by
  induction hg with
  | leaf x =>
      change 1 ≤ 1
      omega
  | @two h a b ha hb iha ihb =>
      change 2 ^ (h + 1) ≤ a.count + b.count
      rw [pow_succ]
      omega
  | @three h a b c ha hb hc iha ihb ihc =>
      change 2 ^ (h + 1) ≤ a.count + b.count + c.count
      rw [pow_succ]
      omega

lemma height_le_log_count {α β : Type} {o : Ops α β} {h : ℕ}
    {t : MeasuredSequence.Tree α β} (hg : Good o h t) : h ≤ Nat.log 2 t.count := by
  have hp := two_pow_height_le_count hg
  have hl := Nat.log_mono_right (b := 2) hp
  simpa using hl

lemma companionDepth_eq_ingressDepth (x : SignatureArena.Bin) :
    MeasuredCompanionSweep.depth x = NativeLetterIngress.depth x := by
  induction x with
  | tip k n => rfl
  | fork a l r ihl ihr =>
      simp [MeasuredCompanionSweep.depth, NativeLetterIngress.depth, ihl, ihr]

/-- The raw base tree has the logarithmic depth used by `editCost`. -/
lemma treeDepth_le_depthBound_of_live {R U inv B top M : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {s : NatState}
    (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hTM : T.length < M) :
    NativeLetterIngress.treeDepth (old.map encode) ≤ depthBound M := by
  cases old with
  | none => simp [NativeLetterIngress.treeDepth]
  | some x =>
      have hg := hlive.sound.1 x (by simp)
      have hd := (measured_splice_repair_schedule 0 0 0 0 0 x.height
        (fun _ => 0) ∅).2 x hg
      rw [companionDepth_eq_ingressDepth] at hd
      have hh := height_le_log_count hg
      have hc : x.count = T.length := by
        simpa [optCount] using hlive.sound.2
      have hlog := Nat.log_mono_right (b := 2)
        (show x.count ≤ M + 1 by omega)
      simp only [NativeLetterIngress.treeDepth, Option.map_some, Option.getD_some]
      unfold depthBound
      omega

lemma depthBound_le_two_spliceBound (M : ℕ) :
    depthBound M ≤ 2 * spliceBound M := by
  unfold depthBound spliceBound
  have h := Nat.log_mono_right (b := 2) (show M + 1 ≤ M + 2 by omega)
  omega

/-- Uniform duration bound for insertion and deletion. -/
lemma duration_le_edit_parts_of_live {R U inv B top M : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {e : Edit} {s : NatState}
    (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hTM : T.length < M) :
    duration t (old.map encode) e ≤
      1800 * nameBound U ^ 2 + 30 + (4 * depthBound M + 30) := by
  have hn := nameLog_le_nameBound_of_live hlive
  have hd := treeDepth_le_depthBound_of_live hlive hTM
  cases e with
  | insertion a =>
      simp only [duration]
      have hsq := Nat.pow_le_pow_left hn 2
      nlinarith
  | deletion =>
      simp only [duration]
      omega

lemma spliceTicks_le_spliceBound {M i id : ℕ} {T : List ℕ}
    {e : Edit} {old : Table}
    (hsound : Sound orderOps old) (hcount : optCount old = T.length)
    (hfit : T.length + e.newLength < M) :
    spliceTicks old (replacement e id) i e.oldLength ≤ 1700 * (spliceBound M) ^ 2 := by
  have hbound := (native_ordered_sequence_splice.2 old (replacement e id) i e.oldLength
    hsound (sound_replacement e id)).2
  have hsum : optCount old + optCount (replacement e id) + 2 ≤ M + 2 := by
    rw [hcount, optCount_replacement]
    omega
  have hlog : Nat.log 2 (optCount old + optCount (replacement e id) + 1) + 1 ≤
      Nat.log 2 (M + 2) + 1 := by
    apply Nat.add_le_add_right
    apply Nat.log_mono_right
    omega
  have hsq := Nat.pow_le_pow_left hlog 2
  exact hbound.trans (Nat.mul_le_mul_left 1700 hsq)

/-- The two flag stores need at most a factor two over the platform raw-edit
cost envelope.  This uses the concrete program sizes and the semantic cost bounds. -/
lemma bracketedEdit_le_two_editCost {R U inv B top M : ℕ}
    {t old : Table} {L : List ParseSymbol} {T : List ℕ} {e : Edit}
    {s : NatState} (hlive : NativeRejectedLive.Live R U inv B top t L old T s)
    (hfit : T.length + e.newLength < M) (i id : ℕ) :
    bracketedEditLimit t old e i id + NativeCommitFixedScaleOperation.allowance ≤
      2 * editCost U M := by
  have hd := duration_le_edit_parts_of_live (M := M) (e := e) hlive (by omega)
  have ht := spliceTicks_le_spliceBound (M := M) (i := i) (id := id)
    hlive.sound.1 hlive.sound.2 hfit
  have hq : duration t (old.map encode) e + 35 +
      spliceTicks old (replacement e id) i e.oldLength ≤
      1800 * nameBound U ^ 2 + 30 + (4 * depthBound M + 30) + 35 +
        1700 * spliceBound M ^ 2 := by omega
  unfold bracketedEditLimit editCost
  rw [show bracketedEdit.emit.size = 110056 by decide +kernel,
    show NativeRunRejectedEdit.program.emit.size = 110028 by decide +kernel,
    show NativeCommitFixedScaleOperation.allowance = 27 by decide +kernel]
  nlinarith
end DynApproxIdx.Main.Wave13Edit

namespace DynApproxIdx.Main.Wave17Counting

open DynBrooks RangeTree.RAM
open FixedScaleController (arenaSize levels firstSource)
open FixedScaleInterface
open NativeNumericFormation
open Wave12Counting (scaleBound windowBound initialCells)
open Wave12Edit (historyRoomBudget)

/- The corrected final reachable image at the enlarged per-edit cell budget. -/
/-- Empty-history initialization at `growthBudget17`, including the physical
first-seed layout. -/
theorem finalUniformImage17_initialized {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    ∀ (η : ℕ → BitVec w) (z : Config w),
      FixedScaleController.Initialized 0 1 k s
        (FixedScaleController.observe (initConfig w [k, s]))
        (FixedScaleController.observe z) →
      z.coinPos = 0 → finalUniformImage17 w k s σ ops η [] [] 0 z.mem := by
  apply Wave14Counting.reachableUniformImage_initialized w (scaleBound k s σ)
    (windowBound k σ) (growthBudget17 0 1 k s σ)
    (historyRoomBudget (windowBound k σ) σ.length) σ.length 0 1 k s ops hkind
  · exact Wave12Counting.power_arena_floor 0 1 s
  · exact Wave14Counting.scratch_power_one_lt_cap_scaleBound hk hσ
  · exact Wave14Counting.sequence_add_eight_le_power_one_arena hk hσ
  · exact Wave14Counting.windowBound_le_power_one_arena hk hσ
  · exact firstSource_add_sequence_historyRoomBudget17_le_width hk hσ

/-- The enlarged cell parameter does not affect stability or initialization,
so the old generic reachable-image proof gives persistence directly. -/
theorem finalUniformImage17_persistent {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    PersistentImage 0 1 k s w (finalUniformImage17 w k s σ ops) := by
  refine ⟨?_, finalUniformImage17_initialized hk hσ ops hkind⟩
  intro η
  apply Wave14Counting.reachableCountingImage_stable
  have h := Wave12Counting.power_arena_floor 0 1 s
  norm_num [FixedScaleController.header] at h ⊢
  omega

/-- Dispatcher space for the actual final image at the enlarged allowance. -/
theorem dispatchSupport_finalUniformImage17 {w k s : ℕ}
    (σ : List Op) (space : ℝ) (ops : ℕ → FragmentPass)
    (hspace : ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤ space) :
    DispatchSupport 0 1 k s σ space (finalUniformImage17 w k s σ ops) := by
  apply Wave14Counting.dispatchSupport_reachableUniformImage σ space ops
    (scaleBound k s σ) (windowBound k σ) (growthBudget17 0 1 k s σ)
    (historyRoomBudget (windowBound k σ) σ.length) σ.length
    (fun i => DispatchBound.editHistory_length_le σ i)
  simpa [allocation17] using hspace

end DynApproxIdx.Main.Wave17Counting


namespace DynApproxIdx.Main.Wave17Edit
open NativeCommitFixedScaleOperation (allowance)

def actualBodyLimit (pre raw directory : ℕ) : ℕ := pre + (raw + directory)
def actualRoomLimit (pre raw directory slack : ℕ) : ℕ :=
  actualBodyLimit pre raw directory + slack + NativeCommitFixedScaleOperation.allowance
def actualClockLimit (pre raw directory : ℕ) : ℕ :=
  actualBodyLimit pre raw directory + NativeCommitFixedScaleOperation.allowance

lemma actualRoomLimit_le_add {E pre raw directory slack : ℕ}
    (hraw : pre + raw + NativeCommitFixedScaleOperation.allowance ≤ E) :
    actualRoomLimit pre raw directory slack ≤ E + (directory + slack) := by
  unfold actualRoomLimit actualBodyLimit
  omega

lemma actualClockLimit_le_add {R pre raw directory : ℕ}
    (hraw : pre + raw + NativeCommitFixedScaleOperation.allowance ≤ R) :
    actualClockLimit pre raw directory ≤ R + directory := by
  unfold actualClockLimit actualBodyLimit
  omega

end DynApproxIdx.Main.Wave17Edit


namespace DynApproxIdx.Main.Wave17Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open NativeDirectFixedScaleInvariant (Invariant editHistory)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeRejectedHardQuery (flagCell)
open NativeLetterIngress (Edit allocated duration)
open NativeFallbackImage (editCost growth depthBound nameBound spliceBound)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open NativeAssembleCoinFixedScale (Handoff)
open Wave9RouteA (editOfOp)
open Wave12Edit
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave13Edit
open Wave14Counting
open Wave16Edit

/-- The larger of the taken and skipped conditional-seed instruction limits. -/
lemma conditionalPrefixLimit_value : conditionalPrefixLimit = 16150 := by
  unfold conditionalPrefixLimit
  rw [show conditionalFirstSeed.emit.size = 473 by decide +kernel]

lemma conditionalPrefix_taken_le :
    (conditionalFirstSeed.emit.size + 2) * (1 + (1 + 32)) ≤
      conditionalPrefixLimit := by
  rw [conditionalPrefixLimit_value,
    show conditionalFirstSeed.emit.size = 473 by decide +kernel]

lemma conditionalPrefix_skipped_le :
    (conditionalFirstSeed.emit.size + 2) * 2 ≤ conditionalPrefixLimit := by

  rw [conditionalPrefixLimit_value,
    show conditionalFirstSeed.emit.size = 473 by decide +kernel]
  norm_num

/-- Raw edit, commit and an additive prefix/seed allowance fit in one old cell
budget.  The raw estimate needs only three trillion times `L^4`; the relay
lower bound supplies four trillion, leaving room for the small prefix. -/
theorem bracketedEdit_add_cost_le_growthBudget
    {k s extra : ℕ} {σ : List Op}
    {R inv B top : ℕ} {t old : Table} {L : List ParseSymbol} {T : List ℕ}
    {e : Edit} {st : NatState}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hlive : NativeRejectedLive.Live R (arenaSize 0 1 s) inv B top t L old T st)
    (hfit : T.length + e.newLength < windowBound k σ) (i id : ℕ)
    (hextra : (extra : ℝ) ≤ 1000000000000 * (Real.logb 2 s) ^ 4) :
    extra + bracketedEditLimit t old e i id +
      NativeCommitFixedScaleOperation.allowance ≤ growthBudget 0 1 k s σ := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have hn := nameBound_power_one_le hs2
  have hn' : (nameBound (arenaSize 0 1 s) : ℝ) ≤ 15 * Real.logb 2 s := by linarith
  have hq := spliceBound_window_le (k := k) (σ := σ) hσ
  have hq' : (spliceBound (windowBound k σ) : ℝ) ≤ 5 * Real.logb 2 s := by linarith
  have hdN := depthBound_le_two_spliceBound (windowBound k σ)
  have hd : (depthBound (windowBound k σ) : ℝ) ≤ 10 * Real.logb 2 s := by
    calc
      (depthBound (windowBound k σ) : ℝ) ≤
          2 * (spliceBound (windowBound k σ) : ℝ) := by exact_mod_cast hdN
      _ ≤ 2 * (5 * Real.logb 2 s) := by gcongr
      _ = 10 * Real.logb 2 s := by ring
  have hn2 : (nameBound (arenaSize 0 1 s) : ℝ) ^ 2 ≤
      (15 * Real.logb 2 s) ^ 2 := by gcongr
  have hq2 : (spliceBound (windowBound k σ) : ℝ) ^ 2 ≤
      (5 * Real.logb 2 s) ^ 2 := by gcongr
  have hL0 : 0 ≤ Real.logb 2 s := by linarith
  have hLle2 : Real.logb 2 s ≤ (Real.logb 2 s) ^ 2 := by nlinarith
  have hL2le4 : (Real.logb 2 s) ^ 2 ≤ (Real.logb 2 s) ^ 4 := by
    nlinarith [sq_nonneg ((Real.logb 2 s) ^ 2 - 1)]
  have h1L4 : 1 ≤ (Real.logb 2 s) ^ 4 := one_le_pow₀ hL
  have hec : (editCost (arenaSize 0 1 s) (windowBound k σ) : ℝ) ≤
      1000000000000 * (Real.logb 2 s) ^ 4 := by
    unfold editCost
    rw [show NativeRunRejectedEdit.program.emit.size = 110028 by decide +kernel,
      show NativeRejectedHardQuery.gateTime = 19 by decide +kernel,
      show NativeRejectedHardQuery.commitTime = 27 by decide +kernel]
    push_cast
    nlinarith
  have hc := logb_le_clog_real (s := s) (by omega)
  have hH : levels 0 s = 96 * Nat.clog 2 s := CountingAudit.controller_levels_at_zero s
  have hHreal : 96 * Real.logb 2 s ≤ (levels 0 s : ℝ) := by
    rw [hH]
    push_cast
    nlinarith
  have hrelay : 4000000000000 * (Real.logb 2 s) ^ 4 ≤
      (CountingAudit.hierarchyRelayAllowance (levels 0 s) : ℝ) := by
    rw [CountingAudit.hierarchyRelayAllowance_value]
    push_cast
    calc
      4000000000000 * (Real.logb 2 s) ^ 4 ≤
          (96 * Real.logb 2 s) * 2220 * (280 * Real.logb 2 s) ^ 3 := by
            nlinarith
      _ ≤ (levels 0 s : ℝ) * 2220 * (3 * (levels 0 s : ℝ) + 4) ^ 3 := by
            have hthree : 280 * Real.logb 2 s ≤ 3 * (levels 0 s : ℝ) + 4 := by
              nlinarith
            gcongr
      _ = (levels 0 s : ℝ) * (2220 * (3 * (levels 0 s : ℝ) + 4) ^ 3) := by ring
  have hraw := bracketedEdit_le_two_editCost hlive hfit i id
  have hrawReal : ((bracketedEditLimit t old e i id +
      NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
      2 * (editCost (arenaSize 0 1 s) (windowBound k σ) : ℝ) := by
    exact_mod_cast hraw
  push_cast at hrawReal
  have hrelayGrowth : (CountingAudit.hierarchyRelayAllowance (levels 0 s) : ℝ) ≤
      (growthBudget 0 1 k s σ : ℝ) := by
    unfold growthBudget
    exact_mod_cast Nat.le_max_right _ _
  have htotal : ((extra + bracketedEditLimit t old e i id +
      NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
      (growthBudget 0 1 k s σ : ℝ) := by
    push_cast
    calc
      (extra : ℝ) + (bracketedEditLimit t old e i id : ℝ) +
          (NativeCommitFixedScaleOperation.allowance : ℝ) ≤
          (extra : ℝ) + 2 * (editCost (arenaSize 0 1 s) (windowBound k σ) : ℝ) := by
        linarith
      _ ≤ 1000000000000 * (Real.logb 2 s) ^ 4 +
          2 * (1000000000000 * (Real.logb 2 s) ^ 4) := by
        exact add_le_add hextra (by gcongr)
      _ ≤ 4000000000000 * (Real.logb 2 s) ^ 4 := by ring_nf; linarith
      _ ≤ CountingAudit.hierarchyRelayAllowance (levels 0 s) := hrelay
      _ ≤ growthBudget 0 1 k s σ := hrelayGrowth
  exact_mod_cast htotal

/-- Specialize the additive margin to the largest conditional-seed prefix. -/
theorem conditionalPrefix_bracketedEdit_cost_le_growthBudget
    {k s : ℕ} {σ : List Op}
    {R inv B top : ℕ} {t old : Table} {L : List ParseSymbol} {T : List ℕ}
    {e : Edit} {st : NatState}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hlive : NativeRejectedLive.Live R (arenaSize 0 1 s) inv B top t L old T st)
    (hfit : T.length + e.newLength < windowBound k σ) (i id : ℕ) :
    conditionalPrefixLimit + bracketedEditLimit t old e i id +
      NativeCommitFixedScaleOperation.allowance ≤ growthBudget 0 1 k s σ := by
  apply bracketedEdit_add_cost_le_growthBudget hk hσ hlive hfit i id
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hL4 : 1 ≤ (Real.logb 2 s) ^ 4 := one_le_pow₀ hL
  rw [conditionalPrefixLimit_value]
  norm_num
  nlinarith


end DynApproxIdx.Main.Wave17Edit

namespace DynApproxIdx.Main.Wave17Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open Wave9RouteA (editOfOp)
open Wave12Edit
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave13Edit
open Wave14Counting
open Wave16Edit
open Wave17Counting

/-- Only one `E` unit is needed when directory instructions and slack have
independent room `Q`: raw+seed+commit consumes it, and `n < N` gives
`n+1 ≤ N`. -/
theorem actual_room_single_cell_reserve
    {w I N n E M pre raw directory slack Q : ℕ}
    {v u : Config w} {space : ℝ}
    (hframe : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hused : usedCells v ≤ ((I + n * E + (2 * M + 137) : ℕ) : ℕ∞))
    (hn : n < N)
    (hraw : pre + raw + NativeCommitFixedScaleOperation.allowance ≤ E)
    (hdirSlack : directory + slack ≤ Q)
    (hspace : ((I + N * E + 2 * M + 777 + Q : ℕ) : ℝ) ≤ space) :
    LeReal (usedCells u + ((actualRoomLimit pre raw directory slack : ℕ) : ℕ∞)) space := by
  have hu := NativeSimpleEdit.usedCells_le_of_frame hframe
  have hu' : usedCells u ≤ ((I + n * E + (2 * M + 137) : ℕ) : ℕ∞) + (128 : ℕ∞) :=
    hu.trans (add_le_add hused (le_refl _))
  have hmul : (n + 1) * E ≤ N * E := Nat.mul_le_mul_right E (by omega)
  have hmul' : n * E + E ≤ N * E := by simpa [Nat.add_mul] using hmul
  have hro := actualRoomLimit_le_add (directory := directory) (slack := slack) hraw
  have hnat : I + n * E + (2 * M + 137) + 128 +
      actualRoomLimit pre raw directory slack ≤ I + N * E + 2 * M + 777 + Q := by
    omega
  apply DispatchBound.leReal_mono
    (y := ((I + N * E + 2 * M + 777 + Q : ℕ) : ℕ∞))
  · calc
      usedCells u + ((actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) ≤
          (((I + n * E + (2 * M + 137) : ℕ) : ℕ∞) + (128 : ℕ∞)) +
            ((actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) :=
        add_le_add hu' (le_refl _)
      _ = ((I + n * E + (2 * M + 137) + 128 +
          actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) := by
        norm_num [Nat.cast_add]
      _ ≤ ((I + N * E + 2 * M + 777 + Q : ℕ) : ℕ∞) := by exact_mod_cast hnat
  · exact ⟨I + N * E + 2 * M + 777 + Q, rfl, hspace⟩

/-- Exponent-three space at `E17` with a direct directory reserve. -/
theorem actual_space17_e_three {k s D : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ)
    (hD : (D : ℝ) ≤ baseK17 * (Real.logb 2 s) ^ 4) :
    ((allocation17 0 1 k s σ + D : ℕ) : ℝ) ≤
    countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hs2 : 2 ≤ s := by
    have h2 : 2 ≤ 2 ^ k := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    have hs := hσ.2.1
    omega
  have haux := allocation17_real_le_aux (k := k) (σ := σ) hk hσ
  have hF := Wave12Arithmetic.two_mul_log_le_factor (k := k) (σ := σ) hk hσ
  have hK := baseK17_le_countingK17 C₀
  have hfactor : 2 * baseK17 * (s : ℝ) * (Real.logb 2 s) ^ 4 ≤
      countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
    calc
      2 * baseK17 * (s : ℝ) * (Real.logb 2 s) ^ 4 =
          (baseK17 * s) * (2 * Real.logb 2 s) * (Real.logb 2 s) ^ 3 := by ring
      _ ≤ (countingK17 C₀ * s) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
        have hKs0 : 0 ≤ countingK17 C₀ * (s : ℝ) :=
          mul_nonneg (countingK17_pos C₀).le (by positivity)
        gcongr
      _ = countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by ring
  have hc : (4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) ≤
      (3 / 2 : ℝ) * baseK17 := by norm_num [baseK17]
  have hs2R : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
  have hB0 : (0 : ℝ) ≤ baseK17 := baseK17_pos.le
  have hcs : (4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) * s + baseK17 ≤
      2 * baseK17 * s := by
    have hleft := mul_le_mul_of_nonneg_right hc (by positivity : (0 : ℝ) ≤ (s : ℝ))
    have hhalf : (3 / 2 : ℝ) * (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by linarith
    have hright := mul_le_mul_of_nonneg_left hhalf hB0
    nlinarith
  have hcsL : ((4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) * s + baseK17) *
      (Real.logb 2 s) ^ 4 ≤ (2 * baseK17 * s) * (Real.logb 2 s) ^ 4 :=
    mul_le_mul_of_nonneg_right hcs (by positivity)
  unfold allocation17 at haux ⊢
  push_cast at haux ⊢
  calc
    (13 + 5 * (levels 0 s : ℕ) : ℝ) + (σ.length : ℝ) * (growthBudget17 0 1 k s σ : ℝ) +
        2 * (windowBound k σ : ℝ) + 777 + (D : ℝ) ≤
        ((4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) * s *
          (Real.logb 2 s) ^ 4) + baseK17 * (Real.logb 2 s) ^ 4 := by
      linarith
    _ = ((4 * (35 * 83164538880000 + 279531) + 1762 : ℝ) * s + baseK17) *
        (Real.logb 2 s) ^ 4 := by ring
    _ ≤ (2 * baseK17 * s) * (Real.logb 2 s) ^ 4 := hcsL
    _ = 2 * baseK17 * (s : ℝ) * (Real.logb 2 s) ^ 4 := by ring
    _ ≤ countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := hfactor

/-- The named relay allowance is a valid choice of direct resource envelope. -/
lemma hierarchyRelayAllowance_le_baseK17_log4 {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (CountingAudit.hierarchyRelayAllowance (levels 0 s) : ℝ) ≤
      baseK17 * (Real.logb 2 s) ^ 4 := by
  calc
    (CountingAudit.hierarchyRelayAllowance (levels 0 s) : ℝ) ≤
        83164538880000 * (Real.logb 2 s) ^ 4 := relay_real_le hk hσ
    _ ≤ baseK17 * (Real.logb 2 s) ^ 4 := by
      apply mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_num [baseK17]

/-- The old raw envelope plus a direct `D ≤ baseK17*L^4` fits the real clock. -/
lemma oldGrowth_add_direct_le_time17 {k s D : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hD : (D : ℝ) ≤ baseK17 * (Real.logb 2 s) ^ 4) :
    (growthBudget 0 1 k s σ : ℝ) + (D : ℝ) + 640 ≤
      2 * baseK17 * (Real.logb 2 s) ^ 4 := by
  have hg := growthBudget_real_le (k := k) (σ := σ) hk hσ
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hL4 : 1 ≤ (Real.logb 2 s) ^ 4 := one_le_pow₀ hL
  calc
    (growthBudget 0 1 k s σ : ℝ) + (D : ℝ) + 640 ≤
        (83164538880000 + 279531 : ℝ) * (Real.logb 2 s) ^ 4 +
          baseK17 * (Real.logb 2 s) ^ 4 + 640 := by linarith
    _ ≤ (baseK17 - 640) * (Real.logb 2 s) ^ 4 +
          baseK17 * (Real.logb 2 s) ^ 4 + 640 := by
      have hc : (83164538880000 + 279531 : ℝ) ≤ baseK17 - 640 := by
        norm_num [baseK17]
      have hmul := mul_le_mul_of_nonneg_right hc
        (by positivity : (0 : ℝ) ≤ (Real.logb 2 s) ^ 4)
      linarith
    _ ≤ 2 * baseK17 * (Real.logb 2 s) ^ 4 := by nlinarith

/-- Real residual clock at `countingK17`, with an actual directory cost. -/
theorem actualEdit_time17_le_residual
    {k s : ℕ} {σ : List Op} {opIdx : ℕ} {o : Op}
    {pre raw directory R D : ℕ}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hraw : pre + raw + NativeCommitFixedScaleOperation.allowance ≤ R)
    (hdir : directory ≤ D)
    (hbudget : (R : ℝ) + (D : ℝ) + 640 ≤
      2 * baseK17 * (Real.logb 2 s) ^ 4)
    (C₀ : ℕ) :
    ((actualClockLimit pre raw directory : ℕ) : ℝ) ≤
      countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 3 -
        (overhead + 4 * FixedScaleDispatch.charge k (textAt σ opIdx).length o : ℝ) := by
  have hq : queryCharge k σ opIdx = 0 := by
    cases o with
    | ins p a => simp [queryCharge, hop]
    | del p => simp [queryCharge, hop]
    | qry κ pat => exact (ho κ pat rfl).elim
  have hc : (FixedScaleDispatch.charge k (textAt σ opIdx).length o : ℝ) = 0 := by
    cases o <;> simp_all [FixedScaleDispatch.charge]
  have hcostN : actualClockLimit pre raw directory ≤ R + D :=
    (actualClockLimit_le_add (directory := directory) hraw).trans (by omega)
  have hcost : ((actualClockLimit pre raw directory : ℕ) : ℝ) ≤ (R : ℝ) + (D : ℝ) := by
    exact_mod_cast hcostN
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hF := Wave12Arithmetic.two_mul_log_le_factor (k := k) (σ := σ) hk hσ
  have hK := baseK17_le_countingK17 C₀
  have hbudget' : (R : ℝ) + (D : ℝ) + 640 ≤
      2 * countingK17 C₀ * (Real.logb 2 s) ^ 4 := by
    have hmono : 2 * baseK17 * (Real.logb 2 s) ^ 4 ≤
        2 * countingK17 C₀ * (Real.logb 2 s) ^ 4 := by gcongr
    linarith
  have hlarge : 2 * countingK17 C₀ * (Real.logb 2 s) ^ 4 ≤
      countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
    calc
      2 * countingK17 C₀ * (Real.logb 2 s) ^ 4 =
          countingK17 C₀ * (2 * Real.logb 2 s) * (Real.logb 2 s) ^ 3 := by ring
      _ ≤ countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
        apply mul_le_mul_of_nonneg_right ?_
          (by positivity : (0 : ℝ) ≤ (Real.logb 2 s) ^ 3)
        exact mul_le_mul_of_nonneg_left hF (countingK17_pos C₀).le
  rw [hq, hc, Wave6Cells.overhead_eq_640]
  norm_num
  linarith

/-- Full D09 room and real residual-clock inequalities at the final cell
parameter.  The only directory resource inputs are `directory + slack ≤ D`
and `(D:ℝ) ≤ baseK17*L^4`. -/
theorem actual_combined_allowances17_at_power_one_arena
    {w k s n C₀ : ℕ} {σ : List Op} {opIdx : ℕ} {o : Op}
    {v u : Config w} {inv B top : ℕ} {t old : Table} {L : List ParseSymbol}
    {pre directory slack D : ℕ}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hlive : NativeRejectedLive.Live (cap (scaleBound k s σ))
      (arenaSize 0 1 s) inv B top t L old (textAt σ opIdx)
      (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)))
    (hcells : cellsIn (Function.update v.mem flagCell 1)
      (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
        ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞))
    (hflag : v.mem flagCell = 0)
    (hmem : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hn : n < σ.length)
    (hpre : pre ≤ conditionalPrefixLimit)
    (hdirSlack : directory + slack ≤ D)
    (hD : (D : ℝ) ≤ baseK17 * (Real.logb 2 s) ^ 4) :
    ∀ id : ℕ,
      LeReal (usedCells u + ((actualRoomLimit pre
        (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id)
        directory slack : ℕ) : ℕ∞))
      (countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3) ∧
      ((actualClockLimit pre
        (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id)
        directory : ℕ) : ℝ) ≤
      countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 3 -
        (overhead + 4 * FixedScaleDispatch.charge k
          (textAt σ opIdx).length o : ℝ) := by
  have hfit : (textAt σ opIdx).length + (editOfOp o).newLength <
      windowBound k σ := edit_sum_lt_windowBound hk hσ hop ho
  have hused₀ : usedCells v ≤
      ((n * growthBudget17 0 1 k s σ + (2 * windowBound k σ + 137) : ℕ) : ℕ∞) := by
    have hu := DispatchBound.nonzeroCells_le_update_flag v.mem hflag
    have hc := Wave12Counting.nonzeroCells_le_of_counted hcells
    exact hu.trans hc
  have hused : usedCells v ≤
      ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
        (2 * windowBound k σ + 137) : ℕ) : ℕ∞) := by
    apply hused₀.trans
    exact_mod_cast (show n * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) ≤ initialCells 0 s +
        n * growthBudget17 0 1 k s σ + (2 * windowBound k σ + 137) by omega)
  intro id
  let raw := bracketedEditLimit t old (editOfOp o)
    (FixedScaleInterface.updatePosition o) id
  have hraw0 := conditionalPrefix_bracketedEdit_cost_le_growthBudget
    hk hσ hlive hfit (FixedScaleInterface.updatePosition o) id
  have hrawOld : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget 0 1 k s σ := by
    dsimp only [raw]
    omega
  have hraw17 : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget17 0 1 k s σ :=
    hrawOld.trans (growthBudget_le_growthBudget17 0 1 k s σ)
  have hdirClock : directory ≤ D := by omega
  constructor
  · exact actual_room_single_cell_reserve hmem hused hn hraw17 hdirSlack
      (actual_space17_e_three hk hσ C₀ hD)
  · exact actualEdit_time17_le_residual hk hσ hop ho hrawOld hdirClock
      (oldGrowth_add_direct_le_time17 hk hσ hD) C₀

end DynApproxIdx.Main.Wave17Edit

namespace DynApproxIdx.Main.Wave17Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open NativeSimpleEdit (EditBody EditPrefix EditBodySlack prependRawDirectoryBody)
open Wave9RouteA (editOfOp)
open Wave12Edit
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave14Counting
open Wave16Edit
open Wave17Counting

/-- The exact three-stage body and D10 allowance conclusion at the parameters
of record, including one shared commit. -/
theorem actual_combined_body17_at_power_one_arena
    {w k s n C₀ rawStart directoryStart exitPC : ℕ}
    {R : Program} {η : ℕ → BitVec w} {σ : List Op} {opIdx : ℕ} {o : Op}
    {v u : Config w} {inv B top : ℕ} {t old : Table} {L : List ParseSymbol}
    {pre directory slack D id : ℕ} {rawImage image : Image w}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hlive : NativeRejectedLive.Live (cap (scaleBound k s σ))
      (arenaSize 0 1 s) inv B top t L old (textAt σ opIdx)
      (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)))
    (hcells : cellsIn (Function.update v.mem flagCell 1)
      (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
        ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞))
    (hflag : v.mem flagCell = 0)
    (hmem : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hn : n < σ.length)
    (hpre : pre ≤ conditionalPrefixLimit)
    (preBody : EditPrefix R η u rawStart k (textAt σ opIdx).length opIdx pre)
    (rawBody : EditBody R η rawImage σ k directoryStart opIdx
      (run R η u preBody.cost)
      (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id))
    (directoryBody : EditBodySlack R η image σ k exitPC opIdx
      (run R η (run R η u preBody.cost) rawBody.cost) directory slack)
    (hdirSlack : directory + slack ≤ D)
    (hD : (D : ℝ) ≤ baseK17 * (Real.logb 2 s) ^ 4) :
    ∃ limit slackOut : ℕ, ∃ body : EditBodySlack R η image σ k exitPC opIdx u limit slackOut,
      LeReal (usedCells u + (((limit + slackOut) +
        NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞))
        (countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3) ∧
      (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
        countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 3 -
          (overhead + 4 * FixedScaleDispatch.charge k
            (textAt σ opIdx).length o : ℝ)) := by
  let raw := bracketedEditLimit t old (editOfOp o)
    (FixedScaleInterface.updatePosition o) id
  have hallow := actual_combined_allowances17_at_power_one_arena (C₀ := C₀)
    hk hσ hop ho hlive hcells hflag hmem hn hpre hdirSlack hD id
  refine ⟨actualBodyLimit pre raw directory, slack,
    prependRawDirectoryBody preBody rawBody directoryBody, ?_⟩
  simpa only [actualBodyLimit, actualRoomLimit, actualClockLimit] using hallow

end DynApproxIdx.Main.Wave17Edit

namespace DynApproxIdx.Main.Wave17Edit

open DynBrooks RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open FixedScaleDispatch (overhead)
open FixedScaleInterface
open NativeRejectedHardQuery (flagCell)
open NativeDirectFixedScaleInvariant (Image)
open NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open Wave9RouteA (editOfOp)
open Wave12Edit
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave14Counting
open Wave16Edit
open Wave17Counting

/-- Resource envelope for all directory layers at controller height zero.
This is the non-raw part of `growthBudget17`, not a single relay allowance. -/
lemma nativeDirectoryEnvelope17_eq_growthBudget17_sub_growth
    (k s : ℕ) (σ : List Op) :
    NativeFallbackImage.growth (arenaSize 0 1 s) (windowBound k σ) +
      nativeDirectoryEnvelope17 s = growthBudget17 0 1 k s σ := by
  rw [growthBudget17_eq_growth_add_35_relay]
  rfl

/-- The corrected envelope still fits the fixed-scale `L^4` reserve. -/
lemma nativeDirectoryEnvelope17_le_baseK17_log4 {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (nativeDirectoryEnvelope17 s : ℝ) ≤
      baseK17 * (Real.logb 2 s) ^ 4 := by
  have hr := relay_real_le (k := k) (σ := σ) hk hσ
  have hL4 : (0 : ℝ) ≤ (Real.logb 2 s) ^ 4 := by positivity
  unfold nativeDirectoryEnvelope17
  push_cast
  calc
    35 * (CountingAudit.hierarchyRelayAllowance (levels 0 s) : ℝ) ≤
        35 * (83164538880000 * (Real.logb 2 s) ^ 4) := by gcongr
    _ = (35 * 83164538880000 : ℝ) * (Real.logb 2 s) ^ 4 := by ring
    _ ≤ baseK17 * (Real.logb 2 s) ^ 4 := by
      apply mul_le_mul_of_nonneg_right ?_ hL4
      norm_num [baseK17]

/-- Concrete value at the legal standard-height probe scale. -/
lemma nativeDirectoryEnvelope17_at_two :
    nativeDirectoryEnvelope17 2 = 185712358809600 := by
  decide +kernel

/-- Space arithmetic specialized to the corrected directory envelope. -/
lemma actual_space17_at_nativeDirectoryEnvelope {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    ((allocation17 0 1 k s σ + nativeDirectoryEnvelope17 s : ℕ) : ℝ) ≤
    countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 := by
  exact actual_space17_e_three hk hσ C₀
    (nativeDirectoryEnvelope17_le_baseK17_log4 hk hσ)

/-- The old raw envelope and the corrected directory reserve fit the real
fixed-scale clock arithmetic. -/
lemma oldGrowth_add_nativeDirectoryEnvelope_le_time17 {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) :
    (growthBudget 0 1 k s σ : ℝ) + (nativeDirectoryEnvelope17 s : ℝ) + 640 ≤
      2 * baseK17 * (Real.logb 2 s) ^ 4 := by
  exact oldGrowth_add_direct_le_time17 hk hσ
    (nativeDirectoryEnvelope17_le_baseK17_log4 hk hσ)

/-- D09's room and residual-clock pair with the only remaining numerical
premise isolated as `directory + slack ≤ 35 * hierarchyRelayAllowance H`.
No native execution instance of that premise is asserted here. -/
theorem actual_combined_allowances17_at_nativeDirectoryEnvelope
    {w k s n C₀ : ℕ} {σ : List Op} {opIdx : ℕ} {o : Op}
    {v u : Config w} {inv B top : ℕ} {t old : Table} {L : List ParseSymbol}
    {pre directory slack : ℕ}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hlive : NativeRejectedLive.Live (cap (scaleBound k s σ))
      (arenaSize 0 1 s) inv B top t L old (textAt σ opIdx)
      (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)))
    (hcells : cellsIn (Function.update v.mem flagCell 1)
      (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
        ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞))
    (hflag : v.mem flagCell = 0)
    (hmem : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hn : n < σ.length)
    (hpre : pre ≤ conditionalPrefixLimit)
    (hdirSlack : directory + slack ≤ nativeDirectoryEnvelope17 s) :
    ∀ id : ℕ,
      LeReal (usedCells u + ((actualRoomLimit pre
        (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id)
        directory slack : ℕ) : ℕ∞))
      (countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3) ∧
      ((actualClockLimit pre
        (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id)
        directory : ℕ) : ℝ) ≤
      countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 3 -
        (overhead + 4 * FixedScaleDispatch.charge k
          (textAt σ opIdx).length o : ℝ) := by
  exact actual_combined_allowances17_at_power_one_arena hk hσ hop ho hlive
    hcells hflag hmem hn hpre hdirSlack
    (nativeDirectoryEnvelope17_le_baseK17_log4 hk hσ)

/-- The corresponding three-stage body adapter, again with only the native
resource inequality left to the caller. -/
theorem actual_combined_body17_at_nativeDirectoryEnvelope
    {w k s n C₀ rawStart directoryStart exitPC : ℕ}
    {R : Program} {η : ℕ → BitVec w} {σ : List Op} {opIdx : ℕ} {o : Op}
    {v u : Config w} {inv B top : ℕ} {t old : Table} {L : List ParseSymbol}
    {pre directory slack id : ℕ} {rawImage image : Image w}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hlive : NativeRejectedLive.Live (cap (scaleBound k s σ))
      (arenaSize 0 1 s) inv B top t L old (textAt σ opIdx)
      (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)))
    (hcells : cellsIn (Function.update v.mem flagCell 1)
      (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
        ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞))
    (hflag : v.mem flagCell = 0)
    (hmem : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hn : n < σ.length)
    (hpre : pre ≤ conditionalPrefixLimit)
    (preBody : EditPrefix R η u rawStart k (textAt σ opIdx).length opIdx pre)
    (rawBody : EditBody R η rawImage σ k directoryStart opIdx
      (run R η u preBody.cost)
      (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id))
    (directoryBody : EditBodySlack R η image σ k exitPC opIdx
      (run R η (run R η u preBody.cost) rawBody.cost) directory slack)
    (hdirSlack : directory + slack ≤ nativeDirectoryEnvelope17 s) :
    ∃ limit slackOut : ℕ, ∃ body : EditBodySlack R η image σ k exitPC opIdx u limit slackOut,
      LeReal (usedCells u + (((limit + slackOut) +
        NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞))
        (countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3) ∧
      (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
        countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 3 -
          (overhead + 4 * FixedScaleDispatch.charge k
            (textAt σ opIdx).length o : ℝ)) := by
  exact actual_combined_body17_at_power_one_arena hk hσ hop ho hlive hcells
    hflag hmem hn hpre preBody rawBody directoryBody hdirSlack
    (nativeDirectoryEnvelope17_le_baseK17_log4 hk hσ)

end DynApproxIdx.Main.Wave17Edit


namespace DynApproxIdx.Main.Wave14FirstEdit
open DynBrooks
open NativeDirectFixedScaleInvariant (editHistory isEdit)

theorem eq_zero_of_restricted_of_editHistory_eq_nil {k s i : ℕ}
    {σ : List Op} {o : Op} (hseq : RestrictedSeq k s σ)
    (hop : σ[i]? = some o) (hhistory : editHistory σ i = []) : i = 0 := by
  cases i with
  | zero => rfl
  | succ i =>
      cases σ with
      | nil => simp at hop
      | cons first rest =>
          cases first with
          | ins pos a => simp [editHistory, isEdit] at hhistory
          | del pos => simp [editHistory, isEdit] at hhistory
          | qry κ P =>
              have hvalid := NativeSimpleEdit.restricted_get_valid hseq
                (i := 0) (o := Op.qry κ P) (by rfl)
              simp [textAt, Op.Valid] at hvalid
end DynApproxIdx.Main.Wave14FirstEdit

namespace DynApproxIdx.Main.Wave9RouteA
open DynBrooks RangeTree.RAM
open NativeAssembleCoinFixedScale (Handoff)

theorem handoff_high_mem {w : ℕ} {entry upd hard k i : ℕ}
    {o : Op} {T : List ℕ} {space : ℝ} {v u : Config w}
    (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hhand : Handoff entry upd hard k i o T space v u) :
    ∀ j, 128 ≤ j → u.mem j = v.mem j := by
  rcases hhand with ⟨hres, -, -⟩
  intro j hj
  cases o with
  | ins p a => exact hres.2.2.2.2.2.2.2.2 j hj
  | del p => exact hres.2.2.2.2.2.2.2 j hj
  | qry κ pat => exact (ho κ pat rfl).elim

end DynApproxIdx.Main.Wave9RouteA


namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks
open RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header)
open FixedScaleDispatch (machine startPc endPc charge overhead Header)
open NativeNumericFormation (Pass)
open DirectoryParseRepair
open Wave13Edit
open Wave14Counting
open NativeAssembleCoinFixedScale (Handoff)
open NativeDirectFixedScaleInvariant (Invariant editHistory)
open NativeSimpleEdit (EditBodySlack)
open FixedScaleInterface
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave16Edit
open Wave17Counting

/-- The nonempty-history body supplier at `countingK17` and
`finalUniformImage17`. -/
def NonemptySlackBodyAt17 (body queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry body
  let hard := upd + (updates upd).length
  let commit := upd + (body upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK17 C₀ * s * F * L ^ 3
  ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
    σ[i]? = some o →
    Invariant (finalUniformImage17 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ i ≠ [] → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage17 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK17 C₀ * (F + queryCharge k σ i) * L ^ 3 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ))

/-- The first-edit body supplier at `countingK17` and `finalUniformImage17`. -/
def FirstSlackBodyAt17 (body queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry body
  let hard := upd + (updates upd).length
  let commit := upd + (body upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK17 C₀ * s * F * L ^ 3
  ∀ (η : ℕ → BitVec w) (o : Op) (v : Config w),
    σ[0]? = some o →
    Invariant (finalUniformImage17 w k s σ ops η) σ k entry 0 v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ 0 = [] → ∀ u,
      Handoff entry upd hard k 0 o [] space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage17 w k s σ ops η) σ k commit 0 u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK17 C₀ * (F + queryCharge k σ 0) * L ^ 3 -
            (overhead + 4 * charge k ([] : List ℕ).length o : ℝ))

/-- Sequence validity splits every nonquery operation into the two suppliers. -/
theorem slackBodyAt17_of_first_and_nonempty {body queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hseq : RestrictedSeq k s σ)
    (hfirst : FirstSlackBodyAt17 body queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt17 body queries C₀ k s σ ops (w := w)) :
    let entry := startPc 0 1
    let upd := endPc entry
    let updates := committedUpdates entry body
    let hard := upd + (updates upd).length
    let commit := upd + (body upd).length
    let R := machine 0 1 updates queries
    let L := Real.logb 2 s
    let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
    let space := countingK17 C₀ * s * F * L ^ 3
    ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
      σ[i]? = some o →
      Invariant (finalUniformImage17 w k s σ ops η) σ k entry i v →
      (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage17 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK17 C₀ * (F + queryCharge k σ i) * L ^ 3 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ)) := by
  dsimp only
  intro η i o v hop hInv ho u hhand
  by_cases hes : editHistory σ i = []
  · have hi : i = 0 := Wave14FirstEdit.eq_zero_of_restricted_of_editHistory_eq_nil
      hseq hop hes
    subst i
    exact hfirst η o v hop hInv ho hes u hhand
  · exact hnonempty η i o v hop hInv ho hes u hhand

/-- D10's installed-program adapter at the E17/K17 parameters. -/
theorem editSupport17_of_first_and_nonempty_slackBodies {body : ℕ → Program}
    {queries : ℕ → Program} {C₀ d w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hd : NativeFallbackFits.fallbackWidth ≤ d)
    (hw : d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hfirst : FirstSlackBodyAt17 body queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt17 body queries C₀ k s σ ops (w := w)) :
    EditSupport 2 3 0 1 (committedUpdates (startPc 0 1) body) queries
      (countingK17 C₀) k s σ Set.univ (finalUniformImage17 w k s σ ops) := by
  dsimp [EditSupport]
  intro η i o v hop hInv ho u hhand
  have hfi := native_fallback_fits k s σ w d hk hseq hd hw i o hop
  have hcapHeader : header + 3 < cap (scaleBound k s σ) := by
    change 131 < (scaleBound k s σ + 3) ^ 8
    have h3 : 3 ≤ scaleBound k s σ + 3 := by omega
    have hp := Nat.pow_le_pow_left h3 8
    norm_num at hp
    omega
  have hcapCount : i + 1 < cap (scaleBound k s σ) := by
    have hi := hfi.index.2.1
    have hN : σ.length + 1 < cap (scaleBound k s σ) := by
      simpa [scaleBound] using hfi.index.2.2
    omega
  have hwide : (8 * (FixedScaleDispatch.increment.degree + 1)) *
      Nat.clog 2 (scaleBound k s σ + 3) ≤ w := by
    simpa [scaleBound] using hfi.width.1.2
  have hstable := (finalUniformImage17_persistent hk hseq ops hkind (w := w)).1 η
  have hlayout := committedUpdates_layout 0 1 body queries
  dsimp only at hlayout
  obtain ⟨limit, slack, combined, hroom, htime⟩ :=
    slackBodyAt17_of_first_and_nonempty hseq hfirst hnonempty
      η i o v hop hInv ho u hhand
  exact NativeSimpleEdit.runHandler_of_editBodySlack combined hstable ho
    hlayout.1 hlayout.2 hcapHeader hcapCount hwide hroom (fun _ => htime)

/-- The concrete global program from wave 16, now at E17/K17. -/
theorem editSupport17_combinedUpdateBody_at_handlerWidth {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hfirst : FirstSlackBodyAt17 combinedUpdateBody queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt17 combinedUpdateBody queries C₀ k s σ ops (w := w)) :
    EditSupport 2 3 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK17 C₀) k s σ Set.univ (finalUniformImage17 w k s σ ops) :=
  editSupport17_of_first_and_nonempty_slackBodies hk hseq hkind
    (fallbackWidth_le_handlerWidth d₀) hw hfirst hnonempty

end DynApproxIdx.Main.Wave18Edit

namespace DynApproxIdx.Main.Wave18Edit

open DynBrooks
open RangeTree.RAM OrderedNameTable MeasuredSequence SignatureArena
open FixedScaleController (header arenaSize levels)
open FixedScaleDispatch (machine startPc endPc charge overhead)
open NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open NativeAssembleCoinFixedScale (Handoff)
open NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open FixedScaleInterface
open NativeRejectedHardQuery (flagCell)
open NativeFallbackLedger (counted)
open NativeCellCountFrame (cellsIn)
open Wave9RouteA (editOfOp)
open Wave12Counting
open Wave12Counting.Arithmetic
open Wave12Edit
open Wave14Counting
open Wave16Edit
open Wave17Edit
open Wave17Counting

/- m3's arithmetic envelope is reused.  No template-fuel proof of the
remaining runtime inequality is asserted. -/

/- Actual raw and directory executions for the concrete installed update
program, together with the single D09 resource envelope. -/
/-- D09's actual-cost composition, with only the controller flag and Handoff
frame projected locally; every physical execution comes from the certificate. -/
theorem combinedBodyAt17_of_actualBodies {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hactual : ActualBodiesAt17 queries C₀ k s σ ops (w := w)) :
    let entry := startPc 0 1
    let upd := endPc entry
    let updates := committedUpdates entry combinedUpdateBody
    let hard := upd + (updates upd).length
    let commit := upd + (combinedUpdateBody upd).length
    let R := machine 0 1 updates queries
    let L := Real.logb 2 s
    let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
    let space := countingK17 C₀ * s * F * L ^ 3
    ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
      σ[i]? = some o →
      Invariant (finalUniformImage17 w k s σ ops η) σ k entry i v →
      (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage17 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK17 C₀ * (F + queryCharge k σ i) * L ^ 3 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ)) := by
  dsimp only
  intro η i o v hop hInv ho u hhand
  obtain ⟨n, inv, B, top, t, old, names, pre, directory, slack, id,
    rawImage, hlive, hcells, hn, hpre, hdirSlack, preBody, rawBody,
    directoryBody, _⟩ := hactual η i o v hop hInv ho u hhand
  have hflagNat := Wave14Counting.reachableCountingImage_flag hInv.2.2.2
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using hflagNat
  have hmem := Wave9RouteA.handoff_high_mem ho hhand
  exact actual_combined_body17_at_nativeDirectoryEnvelope hk hseq hop ho hlive hcells
    hflag hmem hn hpre preBody rawBody directoryBody hdirSlack

/-- One actual-body certificate supplies both D10 branches. -/
theorem firstAndNonemptySlackBodyAt17_of_actualBodies {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hactual : ActualBodiesAt17 queries C₀ k s σ ops (w := w)) :
    FirstSlackBodyAt17 combinedUpdateBody queries C₀ k s σ ops (w := w) ∧
    NonemptySlackBodyAt17 combinedUpdateBody queries C₀ k s σ ops (w := w) := by
  constructor
  · dsimp [FirstSlackBodyAt17]
    intro η o v hop hInv ho _hes u hhand
    exact combinedBodyAt17_of_actualBodies hk hseq hactual
      η 0 o v hop hInv ho u hhand
  · dsimp [NonemptySlackBodyAt17]
    intro η i o v hop hInv ho _hes u hhand
    exact combinedBodyAt17_of_actualBodies hk hseq hactual
      η i o v hop hInv ho u hhand

/-- The edit half of `FinalHandlerRuns17` from actual native bodies and D09's
resource certificate. -/
theorem editSupport17_of_actualBodies {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt17 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 3 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK17 C₀) k s σ Set.univ (finalUniformImage17 w k s σ ops) := by
  obtain ⟨hfirst, hnonempty⟩ := firstAndNonemptySlackBodyAt17_of_actualBodies
    hk hseq hactual
  exact editSupport17_combinedUpdateBody_at_handlerWidth
    hk hseq hkind hw hfirst hnonempty

end DynApproxIdx.Main.Wave18Edit


open DynApproxIdx.Main
open DynBrooks
open FixedScaleDispatch (startPc)
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.Wave12Counting
open DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.Wave16Edit
open DynApproxIdx.Main.Wave18Edit

/-- D09/D10 at E17: real prefix, raw and directory bodies plus the native
resource envelope yield the installed `EditSupport`.  This is a helper
reduction, not the mission target; no `ActualBodiesAt17` inhabitant is claimed. -/
theorem solution17 {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt17 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 3 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK17 C₀) k s σ Set.univ (finalUniformImage17 w k s σ ops) :=
  editSupport17_of_actualBodies hk hseq hkind hw hactual

namespace DynApproxIdx.Main.Wave19EditPublication
open DynBrooks FixedScaleInterface Wave17Counting Wave17Edit

def probeSeq : List Op := [.ins 0 0, .ins 1 0, .qry .oneH [1, 1]]
lemma probeSeq_restricted : RestrictedSeq 1 2 probeSeq := by
  refine ⟨?_, by norm_num, by norm_num [probeSeq], ?_, ?_⟩
  · norm_num [probeSeq, ValidSeq, ValidFrom, Op.Valid, Op.apply]
    simp
  · intro i hi
    norm_num [probeSeq] at hi
    interval_cases i <;> simp [probeSeq]
  · intro i hi hilength
    dsimp only
    norm_num [probeSeq] at hilength
    interval_cases i <;> norm_num [probeSeq, textAt, Op.apply]

open NativeGoodHandlerCoreGlue Wave16Edit

/-- Every premise other than the execution certificate has a concrete
nontrivial instance: `k=1`, the legal sequence, the alternating schedule, and
the exact required handler width. -/
theorem probe_nonexecution_premises :
    1 ≤ 1 ∧ RestrictedSeq 1 2 probeSeq ∧
    (∀ j, NativeParseInfo.kind (alternatingOps j) =
      if j % 2 = 0 then .runs else .pairs) ∧
    handlerWidth 1 * Nat.clog 2
      (2 + maxLen 1 probeSeq + maxWord probeSeq + 3) ≤
    handlerWidth 1 * Nat.clog 2
      (2 + maxLen 1 probeSeq + maxWord probeSeq + 3) := by
  exact ⟨by decide, probeSeq_restricted, alternatingOps_kind, le_rfl⟩

/-- Nonvacuity of the numerical side at the legal H=96 workload.  There is
still no execution inhabitant of `ActualBodiesAt17`; this is deliberately not
hidden by the probe. -/
theorem probe_envelope_and_clock :
    nativeDirectoryEnvelope17 2 = 185712358809600 ∧
    (growthBudget 0 1 1 2 probeSeq : ℝ) +
      (185712359039051 : ℕ) + 640 ≤
      2 * baseK17 * (Real.logb 2 2) ^ 4 := by
  refine ⟨nativeDirectoryEnvelope17_at_two, ?_⟩
  have hE : growthBudget 0 1 1 2 probeSeq = 5306067394560 := by
    decide +kernel
  have hlog : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num)
  norm_num only [Nat.cast_ofNat]
  rw [hE, hlog]
  norm_num [baseK17]

end DynApproxIdx.Main.Wave19EditPublication


/- 18 layer: fully qualified opens at the root so that they cannot be registered twice. -/
open DynApproxIdx.Main
open DynBrooks
open DynApproxIdx.Main.RangeTree.RAM (cap)
open DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.SignatureArena
open DynApproxIdx.Main.FixedScaleController (header arenaSize levels)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.Wave9RouteA (editOfOp)
open DynApproxIdx.Main.Wave12Counting
open DynApproxIdx.Main.Wave12Counting.Arithmetic
open DynApproxIdx.Main.Wave12Edit
open DynApproxIdx.Main.Wave14Counting
open DynApproxIdx.Main.Wave16Edit
open DynApproxIdx.Main.Wave17Edit
open DynApproxIdx.Main.Wave17Counting

/-!
The edit half at the corrected clock parameters: `ActualBodiesAt18 →
EditSupport 2 4 0 1 … (countingK18 C₀)`.

The 17 reduction already isolates the exponent and the constant: every resource
lemma takes the directory cost `D` as a parameter with `(D:ℝ) ≤ baseK17*L^4`,
and both the room and the clock conclusions are *upper* bounds on a `K`-free
cost.  So moving to `(e, K) = (4, countingK18 C₀)` is the relaxation

  `K17*s*F*L^3 ≤ K18*s*F*L^4`   and   `K17*(F+q)*L^3 ≤ K18*(F+q)*L^4`,

which needs only `1 ≤ logb 2 s` (from `RestrictedSeq`), `0 ≤ F` and
`queryCharge = 0` on the non-query branch.  No new execution, no new arithmetic.
-/

namespace DynApproxIdx.Main.EditSupport18At


/-! ### Monotonicity of the two resource expressions -/

/-- `LeReal` is monotone in its real bound. -/
theorem leReal_mono_real {x : ℕ∞} {b b' : ℝ} (h : b ≤ b') (hb : LeReal x b) :
    LeReal x b' := by
  obtain ⟨m, rfl, hm⟩ := hb
  exact ⟨m, rfl, hm.trans h⟩

/-- The exponent-four space allowance dominates the exponent-three one. -/
theorem space17_le_space18 {k s : ℕ} {σ : List Op} (hk : 1 ≤ k)
    (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    countingK17 C₀ * (s : ℝ) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 ≤
      countingK18 C₀ * (s : ℝ) * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4 := by
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hK : countingK17 C₀ ≤ countingK18 C₀ := countingK17_le_countingK18 C₀
  have hK0 : (0 : ℝ) ≤ countingK17 C₀ := (countingK17_pos C₀).le
  have hKK0 : (0 : ℝ) ≤ countingK18 C₀ := (countingK18_pos C₀).le
  have hL0 : (0 : ℝ) ≤ Real.logb 2 s := le_trans (by norm_num) hL
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := by positivity
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hF0 : (0 : ℝ) ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 k)) hfact.le
  have h34 : (Real.logb 2 s) ^ 3 ≤ (Real.logb 2 s) ^ 4 :=
    pow_le_pow_right₀ hL (by norm_num)
  gcongr

/-- The exponent-four clock dominates the exponent-three clock on the non-query
branch, where `queryCharge = 0`. -/
theorem budget17_le_budget18 {k s : ℕ} {σ : List Op} {opIdx : ℕ} {o : Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (hop : σ[opIdx]? = some o)
    (ho : ∀ κ pat, o ≠ .qry κ pat) (C₀ : ℕ) :
    countingK17 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 3 ≤
      countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 4 := by
  have hq : queryCharge k σ opIdx = 0 := by
    cases o with
    | ins p a => simp [queryCharge, hop]
    | del p => simp [queryCharge, hop]
    | qry κ pat => exact (ho κ pat rfl).elim
  rw [hq]
  have hL : 1 ≤ Real.logb 2 s := one_le_logb_of_restricted hk hσ
  have hK : countingK17 C₀ ≤ countingK18 C₀ := countingK17_le_countingK18 C₀
  have hK0 : (0 : ℝ) ≤ countingK17 C₀ := (countingK17_pos C₀).le
  have hKK0 : (0 : ℝ) ≤ countingK18 C₀ := (countingK18_pos C₀).le
  have hL0 : (0 : ℝ) ≤ Real.logb 2 s := le_trans (by norm_num) hL
  have hfact : (0 : ℝ) < (Nat.factorial k : ℝ) := by
    exact_mod_cast Nat.factorial_pos k
  have hF0 : (0 : ℝ) ≤ (2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
      (Nat.factorial k : ℝ) :=
    div_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 k)) hfact.le
  have h34 : (Real.logb 2 s) ^ 3 ≤ (Real.logb 2 s) ^ 4 :=
    pow_le_pow_right₀ hL (by norm_num)
  gcongr

/-- The persistence of the assembly image at the 18 name (the image is unchanged). -/
theorem finalUniformImage18_persistent' {w k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (ops : ℕ → FragmentPass)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs) :
    PersistentImage 0 1 k s w (finalUniformImage18 w k s σ ops) :=
  finalUniformImage17_persistent hk hσ ops hkind

/-! ### The three-stage body at exponent four -/

/-- The 18 mirror of `actual_combined_body17_at_nativeDirectoryEnvelope`: same
hypotheses, conclusions relaxed to `countingK18` and `L^4`. -/
theorem actual_combined_body18_at_nativeDirectoryEnvelope
    {w k s n C₀ rawStart directoryStart exitPC : ℕ}
    {R : Program} {η : ℕ → BitVec w} {σ : List Op} {opIdx : ℕ} {o : Op}
    {v u : Config w} {inv B top : ℕ} {t old : Table} {L : List ParseSymbol}
    {pre directory slack id : ℕ} {rawImage image : Image w}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hlive : NativeRejectedLive.Live (cap (scaleBound k s σ))
      (arenaSize 0 1 s) inv B top t L old (textAt σ opIdx)
      (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)))
    (hcells : cellsIn (Function.update v.mem flagCell 1)
      (counted (arenaSize 0 1 s) inv (windowBound k σ)) ≤
        ((n * growthBudget17 0 1 k s σ : ℕ) : ℕ∞))
    (hflag : v.mem flagCell = 0)
    (hmem : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hn : n < σ.length)
    (hpre : pre ≤ conditionalPrefixLimit)
    (preBody : EditPrefix R η u rawStart k (textAt σ opIdx).length opIdx pre)
    (rawBody : EditBody R η rawImage σ k directoryStart opIdx
      (run R η u preBody.cost)
      (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id))
    (directoryBody : EditBodySlack R η image σ k exitPC opIdx
      (run R η (run R η u preBody.cost) rawBody.cost) directory slack)
    (hdirSlack : directory + slack ≤ nativeDirectoryEnvelope17 s) :
    ∃ limit slackOut : ℕ, ∃ body : EditBodySlack R η image σ k exitPC opIdx u limit slackOut,
      LeReal (usedCells u + (((limit + slackOut) +
        NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞))
        (countingK18 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4) ∧
      (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
        countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 4 -
          (overhead + 4 * FixedScaleDispatch.charge k
            (textAt σ opIdx).length o : ℝ)) := by
  obtain ⟨limit, slackOut, body, hroom, hclock⟩ :=
    actual_combined_body17_at_nativeDirectoryEnvelope hk hσ hop ho hlive hcells
      hflag hmem hn hpre preBody rawBody directoryBody hdirSlack
  refine ⟨limit, slackOut, body, leReal_mono_real (space17_le_space18 hk hσ C₀) hroom, ?_⟩
  have hb := budget17_le_budget18 hk hσ hop ho C₀
  linarith

/-! ### The two D10 suppliers at exponent four -/

/-- A final-image pinned directory suffix after an ordinary nonempty raw body,
at `countingK18` and `L^4`. -/
def NonemptySlackBodyAt18 (body queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry body
  let hard := upd + (updates upd).length
  let commit := upd + (body upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK18 C₀ * s * F * L ^ 4
  ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
    σ[i]? = some o →
    Invariant (finalUniformImage18 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ i ≠ [] → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage18 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK18 C₀ * (F + queryCharge k σ i) * L ^ 4 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ))

/-- The first-edit supplier at `countingK18` and `finalUniformImage18`. -/
def FirstSlackBodyAt18 (body queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry body
  let hard := upd + (updates upd).length
  let commit := upd + (body upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK18 C₀ * s * F * L ^ 4
  ∀ (η : ℕ → BitVec w) (o : Op) (v : Config w),
    σ[0]? = some o →
    Invariant (finalUniformImage18 w k s σ ops η) σ k entry 0 v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ 0 = [] → ∀ u,
      Handoff entry upd hard k 0 o [] space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage18 w k s σ ops η) σ k commit 0 u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK18 C₀ * (F + queryCharge k σ 0) * L ^ 4 -
            (overhead + 4 * charge k ([] : List ℕ).length o : ℝ))

/-- Sequence validity splits every nonquery operation into the two suppliers. -/
theorem slackBodyAt18_of_first_and_nonempty {body queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hseq : RestrictedSeq k s σ)
    (hfirst : FirstSlackBodyAt18 body queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt18 body queries C₀ k s σ ops (w := w)) :
    let entry := startPc 0 1
    let upd := endPc entry
    let updates := committedUpdates entry body
    let hard := upd + (updates upd).length
    let commit := upd + (body upd).length
    let R := machine 0 1 updates queries
    let L := Real.logb 2 s
    let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
    let space := countingK18 C₀ * s * F * L ^ 4
    ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
      σ[i]? = some o →
      Invariant (finalUniformImage18 w k s σ ops η) σ k entry i v →
      (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage18 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK18 C₀ * (F + queryCharge k σ i) * L ^ 4 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ)) := by
  dsimp only
  intro η i o v hop hInv ho u hhand
  by_cases hes : editHistory σ i = []
  · have hi : i = 0 := Wave14FirstEdit.eq_zero_of_restricted_of_editHistory_eq_nil
      hseq hop hes
    subst i
    exact hfirst η o v hop hInv ho hes u hhand
  · exact hnonempty η i o v hop hInv ho hes u hhand

/-- D10's installed-program adapter at the corrected parameters. -/
theorem editSupport18_of_first_and_nonempty_slackBodies {body : ℕ → Program}
    {queries : ℕ → Program} {C₀ d w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hd : NativeFallbackFits.fallbackWidth ≤ d)
    (hw : d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hfirst : FirstSlackBodyAt18 body queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt18 body queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) body) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage18 w k s σ ops) := by
  dsimp [EditSupport]
  intro η i o v hop hInv ho u hhand
  have hfi := native_fallback_fits k s σ w d hk hseq hd hw i o hop
  have hcapHeader : header + 3 < cap (scaleBound k s σ) := by
    change 131 < (scaleBound k s σ + 3) ^ 8
    have h3 : 3 ≤ scaleBound k s σ + 3 := by omega
    have hp := Nat.pow_le_pow_left h3 8
    norm_num at hp
    omega
  have hcapCount : i + 1 < cap (scaleBound k s σ) := by
    have hi := hfi.index.2.1
    have hN : σ.length + 1 < cap (scaleBound k s σ) := by
      simpa [scaleBound] using hfi.index.2.2
    omega
  have hwide : (8 * (FixedScaleDispatch.increment.degree + 1)) *
      Nat.clog 2 (scaleBound k s σ + 3) ≤ w := by
    simpa [scaleBound] using hfi.width.1.2
  have hstable := (finalUniformImage18_persistent' hk hseq ops hkind (w := w)).1 η
  have hlayout := committedUpdates_layout 0 1 body queries
  dsimp only at hlayout
  obtain ⟨limit, slack, combined, hroom, htime⟩ :=
    slackBodyAt18_of_first_and_nonempty hseq hfirst hnonempty
      η i o v hop hInv ho u hhand
  exact NativeSimpleEdit.runHandler_of_editBodySlack combined hstable ho
    hlayout.1 hlayout.2 hcapHeader hcapCount hwide hroom (fun _ => htime)

/-- The concrete global program at the corrected parameters. -/
theorem editSupport18_combinedUpdateBody_at_handlerWidth {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hfirst : FirstSlackBodyAt18 combinedUpdateBody queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt18 combinedUpdateBody queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage18 w k s σ ops) :=
  editSupport18_of_first_and_nonempty_slackBodies hk hseq hkind
    (fallbackWidth_le_handlerWidth d₀) hw hfirst hnonempty

/-! ### The actual-body certificate supplies both branches -/

/-- D09's actual-cost composition at exponent four. -/
theorem combinedBodyAt18_of_actualBodies {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hactual : DynApproxIdx.Main.Wave18Edit.ActualBodiesAt18 queries C₀ k s σ ops (w := w)) :
    let entry := startPc 0 1
    let upd := endPc entry
    let updates := committedUpdates entry combinedUpdateBody
    let hard := upd + (updates upd).length
    let commit := upd + (combinedUpdateBody upd).length
    let R := machine 0 1 updates queries
    let L := Real.logb 2 s
    let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
    let space := countingK18 C₀ * s * F * L ^ 4
    ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
      σ[i]? = some o →
      Invariant (finalUniformImage18 w k s σ ops η) σ k entry i v →
      (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (finalUniformImage18 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK18 C₀ * (F + queryCharge k σ i) * L ^ 4 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ)) := by
  dsimp only
  intro η i o v hop hInv ho u hhand
  obtain ⟨n, inv, B, top, t, old, names, pre, directory, slack, id,
    rawImage, hlive, hcells, hn, hpre, hdirSlack, preBody, rawBody,
    directoryBody, _⟩ := hactual η i o v hop hInv ho u hhand
  have hflagNat := Wave14Counting.reachableCountingImage_flag hInv.2.2.2
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using hflagNat
  have hmem := Wave9RouteA.handoff_high_mem ho hhand
  exact actual_combined_body18_at_nativeDirectoryEnvelope hk hseq hop ho hlive hcells
    hflag hmem hn hpre preBody rawBody directoryBody hdirSlack

/-- One actual-body certificate supplies both D10 branches. -/
theorem firstAndNonemptySlackBodyAt18_of_actualBodies {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hactual : DynApproxIdx.Main.Wave18Edit.ActualBodiesAt18 queries C₀ k s σ ops (w := w)) :
    FirstSlackBodyAt18 combinedUpdateBody queries C₀ k s σ ops (w := w) ∧
    NonemptySlackBodyAt18 combinedUpdateBody queries C₀ k s σ ops (w := w) := by
  constructor
  · dsimp [FirstSlackBodyAt18]
    intro η o v hop hInv ho _hes u hhand
    exact combinedBodyAt18_of_actualBodies hk hseq hactual
      η 0 o v hop hInv ho u hhand
  · dsimp [NonemptySlackBodyAt18]
    intro η i o v hop hInv ho _hes u hhand
    exact combinedBodyAt18_of_actualBodies hk hseq hactual
      η i o v hop hInv ho u hhand

/-- The edit half of `FinalHandlerRuns18` from actual native bodies and D09's
resource certificate.  This is the adapter direction 4 feeds. -/
theorem editSupport18_of_actualBodies {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : DynApproxIdx.Main.Wave18Edit.ActualBodiesAt18 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage18 w k s σ ops) := by
  obtain ⟨hfirst, hnonempty⟩ := firstAndNonemptySlackBodyAt18_of_actualBodies
    hk hseq hactual
  exact editSupport18_combinedUpdateBody_at_handlerWidth
    hk hseq hkind hw hfirst hnonempty

/-! ### Composition with the D02 residual at the same parameters -/

/-- The edit adapter and the query contract of the same program, schedule and image
give the per-scale contract `FinalHandlerRuns18` that the closing reduction consumes.
This is the type-checked interface between this file and `SolD02Assembly18At`. -/
theorem finalHandlerRuns18_of_actualBodies_and_query {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : DynApproxIdx.Main.Wave18Edit.ActualBodiesAt18 queries C₀ k s σ ops (w := w))
    (hquery : QuerySupport 2 4 0 1
      (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage18 w k s σ ops)) :
    FinalHandlerRuns18 C₀ ops (committedUpdates (startPc 0 1) combinedUpdateBody)
      queries k s σ (w := w) :=
  ⟨editSupport18_of_actualBodies hk hseq hkind hw hactual, hquery⟩

end DynApproxIdx.Main.EditSupport18At


namespace DynApproxIdx.Main.EditSupport18At

open DynApproxIdx.Main
open DynBrooks FixedScaleInterface

/-- The edit half of `FinalHandlerRuns18`: actual native bodies and D09's
resource certificate at exponent four give the installed `EditSupport`. -/
theorem solution {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt18 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage18 w k s σ ops) :=
  editSupport18_of_actualBodies hk hseq hkind hw hactual

end DynApproxIdx.Main.EditSupport18At


/- 19 layer: the split port.  The 18 layer is opened because its
    namespace was renamed when the base was flattened. -/
open DynApproxIdx.Main.EditSupport18At
open DynApproxIdx.Main
open DynBrooks FixedScaleInterface
open DynApproxIdx.Main.Wave16Edit DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.Wave24Edit

/-!
# Wave 24, m3 — the edit assembly against m1's published 19 certificate

m1's `Definitions.Def_DynApproxIdx_Main_ActualBodies19` (published this wave)
splits the body certificate into

* `Wave24Edit.FirstActualBodiesAt19` — `editHistory σ i = []`, no count, and
* `Wave24Edit.NonemptyActualBodiesAt19` — `editHistory σ i ≠ []` plus the 18
  count fields,

joined as `Wave24Edit.ActualBodiesAt19`, and replaces the defective
`directory + slack ≤ nativeDirectoryEnvelope17 s` by the two budget slots
`Wave24Edit.DirectoryReserve19`.

This file proves the edit half at that interface:

  `ActualBodiesAt19 → EditSupport 2 4 0 1 (committedUpdates (startPc 0 1)
     combinedUpdateBody) queries (countingK18 C₀) k s σ Set.univ
     (finalUniformImage19 w k s σ ops)`

by the same split the accepted 18 proof uses (`FirstSlackBodyAt18` /
`NonemptySlackBodyAt18`):

* the **nonempty** branch extracts `n` and `cellsIn ≤ n·growthBudget17` from
  `NonemptyActualBodiesAt19`, exactly as `EditAdapter18` does;
* the **first** branch has no count, so its room comes from the image: the
  empty-history component of `reachableCountingImage` is
  `FrameCellBound (initialCells 0 s)`, hence `usedCells v ≤ initialCells 0 s + 129`
  (`Wave6Cells.usedCells_le_of_frameCellBound`), and with `n := 0` the counting
  bound `initialCells + n·E + (2M+137)` holds.

The only new numerical work is `room_of_reserve` / `clock_of_reserve`, the two
consequences of `DirectoryReserve19` that the body needs; they are reproved here
from the slots so that this file depends only on m1's *definitions*.

Build (m1's two definition modules must be compiled, e.g. `m1/build.sh`):

```
LEAN_PATH="$REPO/.scratch/proj:$REPO/.ultramath/smxneop7n/m1/cold:$PWD:$LEAN_PATH" \
  lean -DautoImplicit=false -o PortM1.olean PortM1.lean
```
-/

namespace DynApproxIdx.Main.EditSupport19At

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleController (header arenaSize levels)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.Wave9RouteA (editOfOp)
open DynApproxIdx.Main.RangeTree.RAM (cap)
open DynApproxIdx.Main.OrderedNameTable MeasuredSequence SignatureArena
open DynApproxIdx.Main.Wave12Counting
open DynApproxIdx.Main.Wave12Counting.Arithmetic
open DynApproxIdx.Main.Wave12Edit
open DynApproxIdx.Main.Wave14Counting
open DynApproxIdx.Main.Wave16Edit
open DynApproxIdx.Main.Wave17Edit
open DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.EditSupport18At
open DynApproxIdx.Main.Wave24Edit

/-! ### The two consequences of the repaired reserve -/

theorem room_of_reserve {K : ℝ} {k s n : ℕ} {σ : List Op}
    {pre raw directory slack : ℕ}
    (hres : DirectoryReserve19 K directory slack k s σ)
    (hraw : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget17 0 1 k s σ)
    (hn : n < σ.length) :
    ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
        (2 * windowBound k σ + 137) + 128 +
        actualRoomLimit pre raw directory slack : ℕ) : ℝ) ≤ spaceBudget K 4 k s := by
  have hroom : actualRoomLimit pre raw directory slack ≤
      growthBudget17 0 1 k s σ + (directory + slack) := actualRoomLimit_le_add hraw
  have hmono : (n + 1) * growthBudget17 0 1 k s σ ≤
      σ.length * growthBudget17 0 1 k s σ :=
    Nat.mul_le_mul_right _ (by omega)
  have hnat : initialCells 0 s + n * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) + 128 + actualRoomLimit pre raw directory slack ≤
      allocation17 0 1 k s σ + (directory + slack) := by
    unfold allocation17
    have hsplit : (n + 1) * growthBudget17 0 1 k s σ =
        n * growthBudget17 0 1 k s σ + growthBudget17 0 1 k s σ := by ring
    omega
  have hcast : ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) + 128 + actualRoomLimit pre raw directory slack : ℕ) : ℝ) ≤
      ((allocation17 0 1 k s σ + (directory + slack) : ℕ) : ℝ) := by exact_mod_cast hnat
  exact hcast.trans hres.2

theorem clock_of_reserve {K : ℝ} {k s : ℕ} {σ : List Op}
    {pre raw directory slack : ℕ}
    (hres : DirectoryReserve19 K directory slack k s σ)
    (hraw : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget 0 1 k s σ) :
    ((actualClockLimit pre raw directory : ℕ) : ℝ) ≤ clockBudget K 4 k s - 640 := by
  obtain ⟨hclock, -⟩ := hres
  unfold directoryClockSlot at hclock
  have hlim : actualClockLimit pre raw directory ≤ growthBudget 0 1 k s σ + directory :=
    actualClockLimit_le_add hraw
  have hcast : ((actualClockLimit pre raw directory : ℕ) : ℝ) ≤
      ((growthBudget 0 1 k s σ + directory : ℕ) : ℝ) := by exact_mod_cast hlim
  have hcast2 : ((growthBudget 0 1 k s σ + directory + 640 : ℕ) : ℝ) =
      ((growthBudget 0 1 k s σ + directory : ℕ) : ℝ) + 640 := by push_cast; ring
  rw [hcast2] at hclock
  linarith

/-! ### One edit unit, from the reserve and a cells bound on `v` -/

theorem combinedBody_of_reserve
    {w k s n C₀ rawStart directoryStart exitPC : ℕ}
    {R : Program} {η : ℕ → BitVec w} {σ : List Op} {opIdx : ℕ} {o : Op}
    {v u : Config w} {inv B top : ℕ} {t old : Table} {L : List ParseSymbol}
    {pre directory slack id : ℕ} {rawImage image : Image w}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hlive : NativeRejectedLive.Live (cap (scaleBound k s σ))
      (arenaSize 0 1 s) inv B top t L old (textAt σ opIdx)
      (NativeGoodPairedImage.state (Function.update v.mem flagCell 1)))
    (hused : usedCells v ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
        (2 * windowBound k σ + 137) : ℕ) : ℕ∞))
    (hflag : v.mem flagCell = 0)
    (hmem : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hn : n < σ.length)
    (hpre : pre ≤ conditionalPrefixLimit)
    (preBody : EditPrefix R η u rawStart k (textAt σ opIdx).length opIdx pre)
    (rawBody : EditBody R η rawImage σ k directoryStart opIdx
      (run R η u preBody.cost)
      (bracketedEditLimit t old (editOfOp o) (FixedScaleInterface.updatePosition o) id))
    (directoryBody : EditBodySlack R η image σ k exitPC opIdx
      (run R η (run R η u preBody.cost) rawBody.cost) directory slack)
    (hres : DirectoryReserve19 (countingK18 C₀) directory slack k s σ) :
    ∃ limit slackOut : ℕ, ∃ body : EditBodySlack R η image σ k exitPC opIdx u limit slackOut,
      LeReal (usedCells u + (((limit + slackOut) +
        NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞))
        (countingK18 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4) ∧
      (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
        countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 4 -
          (overhead + 4 * FixedScaleDispatch.charge k
            (textAt σ opIdx).length o : ℝ)) := by
  let raw := bracketedEditLimit t old (editOfOp o)
    (FixedScaleInterface.updatePosition o) id
  have hfit : (textAt σ opIdx).length + (editOfOp o).newLength <
      windowBound k σ := edit_sum_lt_windowBound hk hσ hop ho
  have hraw0 := conditionalPrefix_bracketedEdit_cost_le_growthBudget
    hk hσ hlive hfit (FixedScaleInterface.updatePosition o) id
  have hrawOld : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget 0 1 k s σ := by
    dsimp only [raw]
    omega
  have hraw17 : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget17 0 1 k s σ :=
    hrawOld.trans (growthBudget_le_growthBudget17 0 1 k s σ)
  have hu : usedCells u ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) + 128 : ℕ) : ℕ∞) := by
    have h1 := NativeSimpleEdit.usedCells_le_of_frame hmem
    have h2 : usedCells v + (128 : ℕ∞) ≤
        ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
          (2 * windowBound k σ + 137) : ℕ) : ℕ∞) + (128 : ℕ∞) :=
      add_le_add hused le_rfl
    calc usedCells u ≤ usedCells v + (128 : ℕ∞) := h1
      _ ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
            (2 * windowBound k σ + 137) : ℕ) : ℕ∞) + (128 : ℕ∞) := h2
      _ = ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
            (2 * windowBound k σ + 137) + 128 : ℕ) : ℕ∞) := by norm_num [Nat.cast_add]
  refine ⟨actualBodyLimit pre raw directory, slack,
    NativeSimpleEdit.prependRawDirectoryBody preBody rawBody directoryBody, ?_, ?_⟩
  · apply DispatchBound.leReal_mono
      (y := ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
        (2 * windowBound k σ + 137) + 128 +
        actualRoomLimit pre raw directory slack : ℕ) : ℕ∞))
    · calc
        usedCells u + ((actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) ≤
            ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
              (2 * windowBound k σ + 137) + 128 : ℕ) : ℕ∞) +
              ((actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) :=
          add_le_add hu le_rfl
        _ = ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
              (2 * windowBound k σ + 137) + 128 +
              actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) := by
          norm_num [Nat.cast_add]
    · exact ⟨_, rfl, room_of_reserve hres hraw17 hn⟩
  · have hq : queryCharge k σ opIdx = 0 := by
      cases o with
      | ins p a => simp [queryCharge, hop]
      | del p => simp [queryCharge, hop]
      | qry κ pat => exact (ho κ pat rfl).elim
    have hc : (FixedScaleDispatch.charge k (textAt σ opIdx).length o : ℝ) = 0 := by
      cases o <;> simp_all [FixedScaleDispatch.charge]
    have hclk := clock_of_reserve hres hrawOld
    have hgoal : countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 4 -
          (overhead + 4 * FixedScaleDispatch.charge k (textAt σ opIdx).length o : ℝ) =
        countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4 - 640 := by
      rw [hq, hc, Wave6Cells.overhead_eq_640]
      ring
    rw [hgoal]
    simpa only [actualClockLimit, actualBodyLimit, raw, clockBudget, layerF, hq,
      add_zero] using hclk

/-! ### The two branches -/

theorem nonemptySlackBodyAt18_of_nonemptyActualBodies {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hnonempty : NonemptyActualBodiesAt19 queries C₀ k s σ ops (w := w)) :
    NonemptySlackBodyAt18 combinedUpdateBody queries C₀ k s σ ops (w := w) := by
  dsimp [NonemptySlackBodyAt18]
  intro η i o v hop hInv ho hes u hhand
  have hhand' : Handoff (startPc 0 1) (endPc (startPc 0 1))
      (endPc (startPc 0 1) +
        (committedUpdates (startPc 0 1) combinedUpdateBody (endPc (startPc 0 1))).length)
      k i o (textAt σ i) (spaceBudget (countingK18 C₀) 4 k s) v u := by
    simpa only [Wave24Edit.spaceBudget_explicit] using hhand
  have hInv' : Invariant (finalUniformImage19 w k s σ ops η) σ k (startPc 0 1) i v := by
    rw [DynApproxIdx.Main.Wave24Edit.finalUniformImage19_eq18]
    simpa only [DynApproxIdx.Main.Wave17Counting.finalUniformImage18_eq] using hInv
  obtain ⟨n, inv, B, top, t, old, names, pre, directory, slack, id, rawImage,
    hlive, hcells, hn, hpre, hres, preBody, rawBody, directoryBody, _⟩ :=
    hnonempty η i o v hop hInv' ho hes u hhand'
  have hflagNat := Wave14Counting.reachableCountingImage_flag hInv'.2.2.2
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using hflagNat
  have hmem := Wave9RouteA.handoff_high_mem ho hhand
  have hused : usedCells v ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) : ℕ) : ℕ∞) := by
    have hu := DispatchBound.nonzeroCells_le_update_flag v.mem hflag
    have hc := Wave12Counting.nonzeroCells_le_of_counted hcells
    exact hu.trans (hc.trans (by exact_mod_cast
      (show n * growthBudget17 0 1 k s σ + (2 * windowBound k σ + 137) ≤
        initialCells 0 s + n * growthBudget17 0 1 k s σ +
          (2 * windowBound k σ + 137) by omega)))
  exact combinedBody_of_reserve (C₀ := C₀) hk hseq hop ho hlive hused hflag hmem hn
    hpre preBody rawBody directoryBody hres

theorem firstSlackBodyAt18_of_firstActualBodies {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hfirst : FirstActualBodiesAt19 queries C₀ k s σ ops (w := w)) :
    FirstSlackBodyAt18 combinedUpdateBody queries C₀ k s σ ops (w := w) := by
  dsimp [FirstSlackBodyAt18]
  intro η o v hop hInv ho hes u hhand
  have hhand' : Handoff (startPc 0 1) (endPc (startPc 0 1))
      (endPc (startPc 0 1) +
        (committedUpdates (startPc 0 1) combinedUpdateBody (endPc (startPc 0 1))).length)
      k 0 o ([] : List ℕ) (spaceBudget (countingK18 C₀) 4 k s) v u := by
    simpa only [Wave24Edit.spaceBudget_explicit] using hhand
  have hInv' : Invariant (finalUniformImage19 w k s σ ops η) σ k (startPc 0 1) 0 v := by
    rw [DynApproxIdx.Main.Wave24Edit.finalUniformImage19_eq18]
    simpa only [DynApproxIdx.Main.Wave17Counting.finalUniformImage18_eq] using hInv
  obtain ⟨inv, B, top, t, old, names, pre, directory, slack, id, rawImage,
    hlive, hpre, hres, preBody, rawBody, directoryBody, _⟩ :=
    hfirst η 0 o v hop hInv' ho hes u hhand'
  have hframe : Wave6Cells.FrameCellBound (initialCells 0 s) v.mem := by
    have himg := hInv'.2.2.2
    rw [hes] at himg
    simp only [DynApproxIdx.Main.Wave24Edit.finalUniformImage19,
      DynApproxIdx.Main.Wave14Counting.reachableUniformImage] at himg
    exact himg.2.1 rfl
  have hused : usedCells v ≤ ((initialCells 0 s + 0 * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) : ℕ) : ℕ∞) := by
    have h1 := Wave6Cells.usedCells_le_of_frameCellBound hframe
    have h2 : (initialCells 0 s + 129 : ℕ) ≤
        initialCells 0 s + 0 * growthBudget17 0 1 k s σ +
          (2 * windowBound k σ + 137) := by
      have := Nat.zero_le (windowBound k σ)
      omega
    exact h1.trans (by exact_mod_cast h2)
  have hpos : 0 < σ.length := by
    cases σ with
    | nil => simp at hop
    | cons a s' => simp
  have hflagNat := Wave14Counting.reachableCountingImage_flag hInv'.2.2.2
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using hflagNat
  have hmem := Wave9RouteA.handoff_high_mem ho hhand
  have hres' := combinedBody_of_reserve (C₀ := C₀) (n := 0) (opIdx := 0)
    hk hseq hop ho hlive hused hflag hmem hpos hpre preBody rawBody directoryBody hres
  simpa only [Nat.zero_mul, List.length_nil, textAt, List.take_zero, List.foldl_nil,
    DynApproxIdx.Main.Wave24Edit.finalUniformImage19_eq18,
    DynApproxIdx.Main.Wave17Counting.finalUniformImage18_eq,
    Nat.add_assoc] using hres'

/-! ### The edit half at m1's 19 certificate -/

theorem editSupport19_of_actualBodies {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt19 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage19 w k s σ ops) := by
  obtain ⟨hfirst, hnonempty⟩ := hactual
  exact editSupport18_combinedUpdateBody_at_handlerWidth hk hseq hkind hw
    (firstSlackBodyAt18_of_firstActualBodies hk hseq hfirst)
    (nonemptySlackBodyAt18_of_nonemptyActualBodies hk hseq hnonempty)

/-- The edit half composed with a query contract gives the per-scale
`FinalHandlerRuns19` that m6's closing reduction consumes. -/
theorem finalHandlerRuns19_of_actualBodies_and_query {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt19 queries C₀ k s σ ops (w := w))
    (hquery : QuerySupport 2 4 0 1
      (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage19 w k s σ ops)) :
    FinalHandlerRuns19 C₀ ops (committedUpdates (startPc 0 1) combinedUpdateBody)
      queries k s σ (w := w) :=
  ⟨editSupport19_of_actualBodies hk hseq hkind hw hactual, hquery⟩

end DynApproxIdx.Main.EditSupport19At


namespace DynApproxIdx.Main.EditSupport19At

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleController (header arenaSize levels)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.Wave9RouteA (editOfOp)
open DynApproxIdx.Main.RangeTree.RAM (cap)
open DynApproxIdx.Main.OrderedNameTable MeasuredSequence SignatureArena
open DynApproxIdx.Main.Wave12Counting
open DynApproxIdx.Main.Wave12Counting.Arithmetic
open DynApproxIdx.Main.Wave12Edit
open DynApproxIdx.Main.Wave14Counting
open DynApproxIdx.Main.Wave16Edit
open DynApproxIdx.Main.Wave17Edit
open DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.EditSupport18At
open DynApproxIdx.Main.Wave24Edit

/-- The edit half of `FinalHandlerRuns19` at the repaired 19 certificate: the
split actual-body certificate gives the installed `EditSupport` at `c = 2`,
`e = 4`, `levels = 0`, `power = 1`, `K = countingK18 C₀`. -/
theorem solution {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt19 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1
      (committedUpdates (DynApproxIdx.Main.FixedScaleDispatch.startPc 0 1)
        combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage19 w k s σ ops) :=
  editSupport19_of_actualBodies hk hseq hkind hw hactual

end DynApproxIdx.Main.EditSupport19At

#print axioms DynApproxIdx.Main.EditSupport19At.solution
#print sorries DynApproxIdx.Main.EditSupport19At.solution
#print axioms DynApproxIdx.Main.EditSupport19At.editSupport19_of_actualBodies
#print sorries DynApproxIdx.Main.EditSupport19At.editSupport19_of_actualBodies
#print axioms DynApproxIdx.Main.EditSupport19At.combinedBody_of_reserve
#print sorries DynApproxIdx.Main.EditSupport19At.combinedBody_of_reserve

/-! Top-level mirror of the edit half at the repaired layer, for `/verify`. -/
open DynApproxIdx.Main
open DynBrooks FixedScaleInterface
open DynApproxIdx.Main.Wave16Edit DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.Wave24Edit

theorem solution19root {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt19 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (DynApproxIdx.Main.FixedScaleDispatch.startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (finalUniformImage19 w k s σ ops) :=
  DynApproxIdx.Main.EditSupport19At.solution hk hseq hkind hw hactual

#print axioms solution19root
#print sorries solution19root


/-! ## The E21 repair: the edit half at the pinned image with the fresh empty `Live`

The E19 split file above is reproduced verbatim (the accepted submission).  The E21 repair
below replaces the first branch's pre-edit `Live` conjunct (refuted in wave 27,
`results/FINDING-27.md`) by the fresh empty `Live` witness `exists_emptyLive_at_pinned20`,
constructed from the platform theorem `native_good_empty_live_seed`.  Everything else is
the E19 proof moved to the pinned image `pinnedFinalUniformImage20`. -/

namespace DynApproxIdx.Main.EditSupport21At

open DynBrooks
open DynApproxIdx.Main
open DynApproxIdx.Main.FixedScaleController (header arenaSize levels)
open DynApproxIdx.Main.FixedScaleDispatch (machine startPc endPc charge overhead)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (Image Stable Invariant editHistory)
open DynApproxIdx.Main.NativeAssembleCoinFixedScale (Handoff)
open DynApproxIdx.Main.NativeSimpleEdit (EditBody EditPrefix EditBodySlack)
open DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.Wave9RouteA (editOfOp)
open DynApproxIdx.Main.RangeTree.RAM (cap NatState)
open DynApproxIdx.Main.OrderedNameTable MeasuredSequence SignatureArena
open DynApproxIdx.Main.Wave12Counting
open DynApproxIdx.Main.Wave12Counting.Arithmetic
open DynApproxIdx.Main.Wave12Edit
open DynApproxIdx.Main.Wave14Counting
open DynApproxIdx.Main.Wave16Edit
open DynApproxIdx.Main.Wave17Edit
open DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.EditSupport18At
open DynApproxIdx.Main.Wave24Edit
open DynApproxIdx.Main.Wave25Pin
open DynApproxIdx.Main.Wave28Repair

/-! ### The fresh empty-history `Live` witness (port of wave 19's
`exists_emptyLive_at_pinnedFinalUniformImage17`) -/

/-- **The empty-history `Live` witness at the pinned E20 image and `countingK18`.**

At the empty history the pinned image contains the empty-history seed layout
(`HistoryStartLayout`, hence `256 ≤ U`, `160 < top`, `3 ≤ B`, directory `0`, length `0`
and the scratch bound) and the flagged memory is zero.  The platform theorem
`native_good_empty_live_seed` then installs the empty raw-text dictionary frame over
`observe u`, giving `Live` at a *fresh* `NatState` — not at the pre-edit memory. -/
theorem exists_emptyLive_at_pinned20
    {w k s C₀ entry upd hard : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    {η : ℕ → BitVec w} {pos a : ℕ} {v u : Config w}
    (hσ : RestrictedSeq k s σ)
    (hop : σ[0]? = some (.ins pos a))
    (hInv : Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry 0 v)
    (hhand : Handoff entry upd hard k 0 (.ins pos a) []
      (spaceBudget (countingK18 C₀) 4 k s) v u) :
    ∃ (inv B top : ℕ) (st : NatState),
      NativeRejectedLive.Live (cap (scaleBound k s σ)) (arenaSize 0 1 s)
        inv B top (none : Table) [] none [] st := by
  have ho : ∀ κ pat, Op.ins pos a ≠ .qry κ pat := by intro κ pat h; cases h
  have hmem := Wave9RouteA.handoff_high_mem ho hhand
  have hfinal := hInv.2.2.2.1
  have hpin := hInv.2.2.2.2
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using reachableCountingImage_flag hfinal
  have hstart : HistoryStartLayout (scaleBound k s σ) (windowBound k σ)
      (historyRoomBudget (windowBound k σ) σ.length) σ.length v.mem :=
    hfinal.2.2 (by simp [editHistory])
  have hstartU : HistoryStartLayout (scaleBound k s σ) (windowBound k σ)
      (historyRoomBudget (windowBound k σ) σ.length) σ.length u.mem :=
    historyStartLayout_frame hstart (fun j hj _ => hmem j hj)
  rcases hstartU with ⟨U, top, B, hU, htop, hBcell, hdir, hlen, hscale,
    hscratch, htop160, hB3, hNroom, hM, hroom⟩
  have hpinU : (u.mem (header + 7)).toNat = arenaSize 0 1 s := by
    rw [hmem (header + 7) (by norm_num [header])]
    exact hpin
  have hUstd : U = arenaSize 0 1 s := hU.symm.trans hpinU
  have hscale' : 256 ≤ arenaSize 0 1 s := by simpa only [hUstd] using hscale
  have hscratch' : NativeEnterRejectedMode.scratch (arenaSize 0 1 s)
      (69 * arenaSize 0 1 s + 22) + 28 < cap (scaleBound k s σ) := by
    simpa only [hUstd] using hscratch
  have hUcell : (FixedScaleController.observe u).mem (header + 7) = arenaSize 0 1 s := by
    exact hpinU
  have huflag : (FixedScaleController.observe u).mem flagCell = 0 := by
    change (u.mem flagCell).toNat = 0
    rw [hmem flagCell (by norm_num [flagCell, header])]
    exact congrArg BitVec.toNat hflag
  have hdesc : NativeEnterRejectedMode.descriptor (arenaSize 0 1 s) + 6 ≤
      69 * arenaSize 0 1 s + 22 := by
    simp only [NativeEnterRejectedMode.descriptor]
    omega
  have hR2 : 2 < cap (scaleBound k s σ) := by omega
  have hinvR : 69 * arenaSize 0 1 s + 22 + 2 < cap (scaleBound k s σ) := by
    simp only [NativeEnterRejectedMode.scratch] at hscratch'
    omega
  have hgood := native_good_empty_live_seed (cap (scaleBound k s σ))
    (arenaSize 0 1 s) (69 * arenaSize 0 1 s + 22) B top
    (FixedScaleController.observe u) hscale' hdesc hscratch' htop160 hB3
    (by omega) hR2 hinvR hdir hlen hUcell huflag
  exact ⟨69 * arenaSize 0 1 s + 22, B, top, _, hgood.2⟩

/-! ### One edit unit, from a fresh empty `Live` witness -/

/-- `EditSupport19At.combinedBody_of_reserve` with its `Live` hypothesis replaced by the
fresh empty witness `Live … (none : Table) [] none [] st` and the raw limit at
`bracketedEditLimit (none : Table) (none : Table) …` (the wave-19 first-branch shape).
The `Live` witness is consumed only in
`Wave17Edit.conditionalPrefix_bracketedEdit_cost_le_growthBudget`. -/
theorem combinedBody_of_reserve_fresh
    {w k s n C₀ rawStart directoryStart exitPC : ℕ}
    {R : Program} {η : ℕ → BitVec w} {σ : List Op} {opIdx : ℕ} {o : Op}
    {v u : Config w} {inv B top : ℕ} {st : NatState}
    {pre directory slack id : ℕ} {rawImage image : Image w}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ)
    (hop : σ[opIdx]? = some o) (ho : ∀ κ pat, o ≠ .qry κ pat)
    (hlive : NativeRejectedLive.Live (cap (scaleBound k s σ))
      (arenaSize 0 1 s) inv B top (none : Table) [] none [] st)
    (hfit : ([] : List ℕ).length + (editOfOp o).newLength < windowBound k σ)
    (hused : usedCells v ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
        (2 * windowBound k σ + 137) : ℕ) : ℕ∞))
    (hflag : v.mem flagCell = 0)
    (hmem : ∀ j, 128 ≤ j → u.mem j = v.mem j)
    (hn : n < σ.length)
    (hpre : pre ≤ conditionalPrefixLimit)
    (preBody : EditPrefix R η u rawStart k (textAt σ opIdx).length opIdx pre)
    (rawBody : EditBody R η rawImage σ k directoryStart opIdx
      (run R η u preBody.cost)
      (bracketedEditLimit (none : Table) (none : Table) (editOfOp o)
        (FixedScaleInterface.updatePosition o) id))
    (directoryBody : EditBodySlack R η image σ k exitPC opIdx
      (run R η (run R η u preBody.cost) rawBody.cost) directory slack)
    (hres : DirectoryReserve19 (countingK18 C₀) directory slack k s σ) :
    ∃ limit slackOut : ℕ, ∃ body : EditBodySlack R η image σ k exitPC opIdx u limit slackOut,
      LeReal (usedCells u + (((limit + slackOut) +
        NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞))
        (countingK18 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4) ∧
      (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
        countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 4 -
          (overhead + 4 * FixedScaleDispatch.charge k
            (textAt σ opIdx).length o : ℝ)) := by
  let raw := bracketedEditLimit (none : Table) (none : Table) (editOfOp o)
    (FixedScaleInterface.updatePosition o) id
  have hraw0 := conditionalPrefix_bracketedEdit_cost_le_growthBudget
    hk hσ hlive hfit (FixedScaleInterface.updatePosition o) id
  have hrawOld : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget 0 1 k s σ := by
    dsimp only [raw]
    omega
  have hraw17 : pre + raw + NativeCommitFixedScaleOperation.allowance ≤
      growthBudget17 0 1 k s σ :=
    hrawOld.trans (growthBudget_le_growthBudget17 0 1 k s σ)
  have hu : usedCells u ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) + 128 : ℕ) : ℕ∞) := by
    have h1 := NativeSimpleEdit.usedCells_le_of_frame hmem
    have h2 : usedCells v + (128 : ℕ∞) ≤
        ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
          (2 * windowBound k σ + 137) : ℕ) : ℕ∞) + (128 : ℕ∞) :=
      add_le_add hused le_rfl
    calc usedCells u ≤ usedCells v + (128 : ℕ∞) := h1
      _ ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
            (2 * windowBound k σ + 137) : ℕ) : ℕ∞) + (128 : ℕ∞) := h2
      _ = ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
            (2 * windowBound k σ + 137) + 128 : ℕ) : ℕ∞) := by norm_num [Nat.cast_add]
  refine ⟨actualBodyLimit pre raw directory, slack,
    NativeSimpleEdit.prependRawDirectoryBody preBody rawBody directoryBody, ?_, ?_⟩
  · apply DispatchBound.leReal_mono
      (y := ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
        (2 * windowBound k σ + 137) + 128 +
        actualRoomLimit pre raw directory slack : ℕ) : ℕ∞))
    · calc
        usedCells u + ((actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) ≤
            ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
              (2 * windowBound k σ + 137) + 128 : ℕ) : ℕ∞) +
              ((actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) :=
          add_le_add hu le_rfl
        _ = ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
              (2 * windowBound k σ + 137) + 128 +
              actualRoomLimit pre raw directory slack : ℕ) : ℕ∞) := by
          norm_num [Nat.cast_add]
    · exact ⟨_, rfl, EditSupport19At.room_of_reserve hres hraw17 hn⟩
  · have hq : queryCharge k σ opIdx = 0 := by
      cases o with
      | ins p a => simp [queryCharge, hop]
      | del p => simp [queryCharge, hop]
      | qry κ pat => exact (ho κ pat rfl).elim
    have hc : (FixedScaleDispatch.charge k (textAt σ opIdx).length o : ℝ) = 0 := by
      cases o <;> simp_all [FixedScaleDispatch.charge]
    have hclk := EditSupport19At.clock_of_reserve hres hrawOld
    have hgoal : countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ) + queryCharge k σ opIdx) * (Real.logb 2 s) ^ 4 -
          (overhead + 4 * FixedScaleDispatch.charge k (textAt σ opIdx).length o : ℝ) =
        countingK18 C₀ * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
          (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 4 - 640 := by
      rw [hq, hc, Wave6Cells.overhead_eq_640]
      ring
    rw [hgoal]
    simpa only [actualClockLimit, actualBodyLimit, raw, clockBudget, layerF, hq,
      add_zero] using hclk

/-! ### The two branches at the pinned image -/

/-- A final-image pinned directory suffix after an ordinary nonempty raw body, at
`countingK18`, `L^4` and the pinned E20 image. -/
def NonemptySlackBodyAt21 (body queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry body
  let hard := upd + (updates upd).length
  let commit := upd + (body upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK18 C₀ * s * F * L ^ 4
  ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
    σ[i]? = some o →
    Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry i v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ i ≠ [] → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (pinnedFinalUniformImage20 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK18 C₀ * (F + queryCharge k σ i) * L ^ 4 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ))

/-- The first-edit supplier at `countingK18` and the pinned E20 image. -/
def FirstSlackBodyAt21 (body queries : ℕ → Program) (C₀ : ℕ) {w : ℕ}
    (k s : ℕ) (σ : List Op) (ops : ℕ → FragmentPass) : Prop :=
  let entry := startPc 0 1
  let upd := endPc entry
  let updates := committedUpdates entry body
  let hard := upd + (updates upd).length
  let commit := upd + (body upd).length
  let R := machine 0 1 updates queries
  let L := Real.logb 2 s
  let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
  let space := countingK18 C₀ * s * F * L ^ 4
  ∀ (η : ℕ → BitVec w) (o : Op) (v : Config w),
    σ[0]? = some o →
    Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry 0 v →
    (∀ κ pat, o ≠ .qry κ pat) → editHistory σ 0 = [] → ∀ u,
      Handoff entry upd hard k 0 o [] space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (pinnedFinalUniformImage20 w k s σ ops η) σ k commit 0 u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK18 C₀ * (F + queryCharge k σ 0) * L ^ 4 -
            (overhead + 4 * charge k ([] : List ℕ).length o : ℝ))

/-- Nonempty branch: `NonemptyActualBodiesAt21` (whose `Live` conjunct is the ledger's)
supplies the slack body at the pinned image. -/
theorem nonemptySlackBodyAt21_of_nonemptyActualBodies
    {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hnonempty : NonemptyActualBodiesAt21 queries C₀ k s σ ops (w := w)) :
    NonemptySlackBodyAt21 combinedUpdateBody queries C₀ k s σ ops (w := w) := by
  dsimp [NonemptySlackBodyAt21]
  intro η i o v hop hInv ho hes u hhand
  have hhand' : Handoff (startPc 0 1) (endPc (startPc 0 1))
      (endPc (startPc 0 1) +
        (committedUpdates (startPc 0 1) combinedUpdateBody (endPc (startPc 0 1))).length)
      k i o (textAt σ i) (spaceBudget (countingK18 C₀) 4 k s) v u := by
    simpa only [Wave24Edit.spaceBudget_explicit] using hhand
  obtain ⟨n, inv, B, top, t, old, names, pre, directory, slack, id, rawImage,
    hlive, hcells, hn, hpre, hres, preBody, rawBody, directoryBody, _⟩ :=
    hnonempty η i o v hop hInv ho hes u hhand'
  have hflagNat := Wave14Counting.reachableCountingImage_flag hInv.2.2.2.1
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using hflagNat
  have hmem := Wave9RouteA.handoff_high_mem ho hhand
  have hused : usedCells v ≤ ((initialCells 0 s + n * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) : ℕ) : ℕ∞) := by
    have hu := DispatchBound.nonzeroCells_le_update_flag v.mem hflag
    have hc := Wave12Counting.nonzeroCells_le_of_counted hcells
    exact hu.trans (hc.trans (by exact_mod_cast
      (show n * growthBudget17 0 1 k s σ + (2 * windowBound k σ + 137) ≤
        initialCells 0 s + n * growthBudget17 0 1 k s σ +
          (2 * windowBound k σ + 137) by omega)))
  exact EditSupport19At.combinedBody_of_reserve (C₀ := C₀) hk hseq hop ho hlive hused hflag hmem hn
    hpre preBody rawBody directoryBody hres

/-- First branch: `FirstActualBodiesAt21` carries no pre-edit `Live`; the witness needed
for the raw-cost arithmetic is produced fresh by `exists_emptyLive_at_pinned20`. -/
theorem firstSlackBodyAt21_of_firstActualBodies {queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hfirst : FirstActualBodiesAt21 queries C₀ k s σ ops (w := w)) :
    FirstSlackBodyAt21 combinedUpdateBody queries C₀ k s σ ops (w := w) := by
  dsimp [FirstSlackBodyAt21]
  intro η o v hop hInv ho hes u hhand
  have hhand' : Handoff (startPc 0 1) (endPc (startPc 0 1))
      (endPc (startPc 0 1) +
        (committedUpdates (startPc 0 1) combinedUpdateBody (endPc (startPc 0 1))).length)
      k 0 o ([] : List ℕ) (spaceBudget (countingK18 C₀) 4 k s) v u := by
    simpa only [Wave24Edit.spaceBudget_explicit] using hhand
  obtain ⟨pre, directory, slack, id, rawImage, hpre, hres, preBody, rawBody,
    directoryBody, _⟩ :=
    hfirst η 0 o v hop hInv ho hes u hhand'
  have hs0 : 0 < min s σ.length := by
    have hs : 2 ≤ s := by
      have h2 : 2 ≤ 2 ^ k := by
        calc
          2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      exact h2.trans hseq.2.1
    have hN : 0 < σ.length := by
      by_contra h
      have hnone : σ[0]? = none := List.getElem?_eq_none (by omega)
      rw [hnone] at hop
      contradiction
    omega
  obtain ⟨pos, a, hopIns⟩ := hseq.2.2.2.1 0 hs0
  have hoe : o = .ins pos a := Option.some.inj (hop.symm.trans hopIns)
  subst hoe
  obtain ⟨inv, B, top, st, hlive⟩ := exists_emptyLive_at_pinned20
    (C₀ := C₀) hseq hopIns hInv hhand
  have hfit : ([] : List ℕ).length + (NativeLetterIngress.Edit.insertion a).newLength <
      windowBound k σ := by
    have hf := edit_sum_lt_windowBound hk hseq hopIns ho
    simpa [textAt, editOfOp, NativeLetterIngress.Edit.newLength] using hf
  have hframe : Wave6Cells.FrameCellBound (initialCells 0 s) v.mem := by
    have himg := hInv.2.2.2.1
    rw [hes] at himg
    simp only [Wave24Edit.finalUniformImage19,
      Wave14Counting.reachableUniformImage] at himg
    exact himg.2.1 rfl
  have hused : usedCells v ≤ ((initialCells 0 s + 0 * growthBudget17 0 1 k s σ +
      (2 * windowBound k σ + 137) : ℕ) : ℕ∞) := by
    have h1 := Wave6Cells.usedCells_le_of_frameCellBound hframe
    have h2 : (initialCells 0 s + 129 : ℕ) ≤
        initialCells 0 s + 0 * growthBudget17 0 1 k s σ +
          (2 * windowBound k σ + 137) := by
      have := Nat.zero_le (windowBound k σ)
      omega
    exact h1.trans (by exact_mod_cast h2)
  have hpos : 0 < σ.length := by
    cases σ with
    | nil => simp at hopIns
    | cons a s' => simp
  have hflagNat := Wave14Counting.reachableCountingImage_flag hInv.2.2.2.1
  have hflag : v.mem flagCell = 0 := by
    apply BitVec.toNat_injective
    simpa using hflagNat
  have hmem := Wave9RouteA.handoff_high_mem ho hhand
  have hres' := combinedBody_of_reserve_fresh (C₀ := C₀) (n := 0) (opIdx := 0)
    hk hseq hopIns ho hlive hfit hused hflag hmem hpos hpre preBody rawBody directoryBody hres
  simpa only [Nat.zero_mul, List.length_nil, textAt, List.take_zero, List.foldl_nil,
    Nat.add_assoc] using hres'

/-! ### The installed edit contract at the pinned image -/

/-- Sequence validity splits every nonquery operation into the two E21 suppliers. -/
theorem slackBodyAt21_of_first_and_nonempty {body queries : ℕ → Program}
    {C₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hseq : RestrictedSeq k s σ)
    (hfirst : FirstSlackBodyAt21 body queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt21 body queries C₀ k s σ ops (w := w)) :
    let entry := startPc 0 1
    let upd := endPc entry
    let updates := committedUpdates entry body
    let hard := upd + (updates upd).length
    let commit := upd + (body upd).length
    let R := machine 0 1 updates queries
    let L := Real.logb 2 s
    let F := (2 : ℝ) ^ k * L ^ k / (Nat.factorial k : ℝ)
    let space := countingK18 C₀ * s * F * L ^ 4
    ∀ (η : ℕ → BitVec w) (i : ℕ) (o : Op) (v : Config w),
      σ[i]? = some o →
      Invariant (pinnedFinalUniformImage20 w k s σ ops η) σ k entry i v →
      (∀ κ pat, o ≠ .qry κ pat) → ∀ u,
      Handoff entry upd hard k i o (textAt σ i) space v u →
      ∃ limit slack : ℕ, ∃ _body : EditBodySlack R η
        (pinnedFinalUniformImage20 w k s σ ops η) σ k commit i u limit slack,
        LeReal (usedCells u + (((limit + slack) +
          NativeCommitFixedScaleOperation.allowance : ℕ) : ℕ∞)) space ∧
        (((limit + NativeCommitFixedScaleOperation.allowance : ℕ) : ℝ) ≤
          countingK18 C₀ * (F + queryCharge k σ i) * L ^ 4 -
            (overhead + 4 * charge k (textAt σ i).length o : ℝ)) := by
  dsimp only
  intro η i o v hop hInv ho u hhand
  by_cases hes : editHistory σ i = []
  · have hi : i = 0 := Wave14FirstEdit.eq_zero_of_restricted_of_editHistory_eq_nil
      hseq hop hes
    subst i
    exact hfirst η o v hop hInv ho hes u hhand
  · exact hnonempty η i o v hop hInv ho hes u hhand

/-- D10's installed-program adapter at the pinned E20 image. -/
theorem editSupport21_of_first_and_nonempty_slackBodies {body : ℕ → Program}
    {queries : ℕ → Program} {C₀ d w k s : ℕ} {σ : List Op}
    {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hd : NativeFallbackFits.fallbackWidth ≤ d)
    (hw : d * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hfirst : FirstSlackBodyAt21 body queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt21 body queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) body) queries
      (countingK18 C₀) k s σ Set.univ (pinnedFinalUniformImage20 w k s σ ops) := by
  dsimp [EditSupport]
  intro η i o v hop hInv ho u hhand
  have hfi := native_fallback_fits k s σ w d hk hseq hd hw i o hop
  have hcapHeader : header + 3 < cap (scaleBound k s σ) := by
    change 131 < (scaleBound k s σ + 3) ^ 8
    have h3 : 3 ≤ scaleBound k s σ + 3 := by omega
    have hp := Nat.pow_le_pow_left h3 8
    norm_num at hp
    omega
  have hcapCount : i + 1 < cap (scaleBound k s σ) := by
    have hi := hfi.index.2.1
    have hN : σ.length + 1 < cap (scaleBound k s σ) := by
      simpa [scaleBound] using hfi.index.2.2
    omega
  have hwide : (8 * (FixedScaleDispatch.increment.degree + 1)) *
      Nat.clog 2 (scaleBound k s σ + 3) ≤ w := by
    simpa [scaleBound] using hfi.width.1.2
  have hstable : Stable (pinnedFinalUniformImage20 w k s σ ops η) :=
    arenaPin_stable ((finalUniformImage17_persistent hk hseq ops hkind).1 η)
  have hlayout := committedUpdates_layout 0 1 body queries
  dsimp only at hlayout
  obtain ⟨limit, slack, combined, hroom, htime⟩ :=
    slackBodyAt21_of_first_and_nonempty hseq hfirst hnonempty
      η i o v hop hInv ho u hhand
  exact NativeSimpleEdit.runHandler_of_editBodySlack combined hstable ho
    hlayout.1 hlayout.2 hcapHeader hcapCount hwide hroom (fun _ => htime)

/-- The concrete global program at the E21 parameters. -/
theorem editSupport21_combinedUpdateBody_at_handlerWidth {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hfirst : FirstSlackBodyAt21 combinedUpdateBody queries C₀ k s σ ops (w := w))
    (hnonempty : NonemptySlackBodyAt21 combinedUpdateBody queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (pinnedFinalUniformImage20 w k s σ ops) :=
  editSupport21_of_first_and_nonempty_slackBodies hk hseq hkind
    (fallbackWidth_le_handlerWidth d₀) hw hfirst hnonempty

/-- **The E21 edit port**: the repaired actual-body certificate at the pinned E20 image
gives the installed edit contract at `c = 2`, `e = 4`, `levels = 0`, `power = 1`,
`K = countingK18 C₀`. -/
theorem editSupport21_of_actualBodies21 {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt21 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (pinnedFinalUniformImage20 w k s σ ops) := by
  obtain ⟨hfirst, hnonempty⟩ := hactual
  exact editSupport21_combinedUpdateBody_at_handlerWidth hk hseq hkind hw
    (firstSlackBodyAt21_of_firstActualBodies hk hseq hfirst)
    (nonemptySlackBodyAt21_of_nonemptyActualBodies hk hseq hnonempty)

/-- The edit half composed with a query contract gives the E21 per-scale handler run
`FinalHandlerRuns21`. -/
theorem finalHandlerRuns21_of_actualBodies_and_query {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt21 queries C₀ k s σ ops (w := w))
    (hquery : QuerySupport 2 4 0 1
      (committedUpdates (startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (pinnedFinalUniformImage20 w k s σ ops)) :
    FinalHandlerRuns21 C₀ ops (committedUpdates (startPc 0 1) combinedUpdateBody)
      queries k s σ (w := w) :=
  ⟨editSupport21_of_actualBodies21 hk hseq hkind hw hactual, hquery⟩

end DynApproxIdx.Main.EditSupport21At

/-! Top-level mirror of the E21 edit port, for `/verify`. -/
open DynApproxIdx.Main
open DynBrooks FixedScaleInterface
open DynApproxIdx.Main.Wave16Edit DynApproxIdx.Main.Wave17Counting
open DynApproxIdx.Main.Wave24Edit
open DynApproxIdx.Main.Wave25Pin
open DynApproxIdx.Main.Wave28Repair

theorem solution {queries : ℕ → Program}
    {C₀ d₀ w k s : ℕ} {σ : List Op} {ops : ℕ → FragmentPass}
    (hk : 1 ≤ k) (hseq : RestrictedSeq k s σ)
    (hkind : ∀ j, NativeParseInfo.kind (ops j) =
      if j % 2 = 0 then .runs else .pairs)
    (hw : handlerWidth d₀ * Nat.clog 2 (s + maxLen k σ + maxWord σ + 3) ≤ w)
    (hactual : ActualBodiesAt21 queries C₀ k s σ ops (w := w)) :
    EditSupport 2 4 0 1 (committedUpdates (DynApproxIdx.Main.FixedScaleDispatch.startPc 0 1) combinedUpdateBody) queries
      (countingK18 C₀) k s σ Set.univ (pinnedFinalUniformImage20 w k s σ ops) :=
  DynApproxIdx.Main.EditSupport21At.editSupport21_of_actualBodies21 hk hseq hkind hw hactual

#print axioms DynApproxIdx.Main.EditSupport21At.exists_emptyLive_at_pinned20
#print sorries DynApproxIdx.Main.EditSupport21At.exists_emptyLive_at_pinned20
#print axioms DynApproxIdx.Main.EditSupport21At.editSupport21_of_actualBodies21
#print sorries DynApproxIdx.Main.EditSupport21At.editSupport21_of_actualBodies21
#print axioms solution
#print sorries solution
