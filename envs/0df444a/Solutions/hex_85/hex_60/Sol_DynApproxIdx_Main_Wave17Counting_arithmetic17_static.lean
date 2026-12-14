-- Prove2me | solution 1 for DynApproxIdx.Main.Wave17Counting.arithmetic17_static
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T09:11:58.116661+00:00
-- url     : https://prove2.me/submissions/4f166375-0bf3-4037-af17-0f4bfbb386f5

import Definitions.hex_d4.hex_d3.Def_DynApproxIdx_Main_ReachableSplitLedgerImage
import Definitions.hex_51.hex_c6.Def_DynApproxIdx_Main_FixedScaleImageInterface
import Definitions.hex_5a.hex_c5.Def_DynApproxIdx_Main_GrowthBudget17
import Mathlib.Util.PrintSorries

/-!
Platform-only packaging of the wave-17 scale and cell arithmetic.

The enlarged cell allowance charges raw growth, relay storage, and the
34-word emitted footprint separately.  This file is deliberately independent
of the edit/query run development: all elementary bounds it needs are proved
below from the two published definition modules.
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


namespace DynApproxIdx.Main.Wave12Counting.Arithmetic

open DynBrooks
open FixedScaleController (arenaSize levels)
open FixedScaleInterface
open NativeFallbackImage (growth nameBound spliceBound)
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


namespace DynApproxIdx.Main.Wave6Cells


theorem overhead_eq_640 : FixedScaleDispatch.overhead = 640 := by
  simp [FixedScaleDispatch.overhead, FixedScaleDispatch.decode,
    FixedScaleDispatch.afterTag, FixedScaleDispatch.editInput,
    FixedScaleDispatch.increment, RangeTree.RAM.Cmd.emit,
    RangeTree.RAM.testCode, RangeTree.RAM.Expr.emit,
    RangeTree.RAM.Op.emit, RangeTree.RAM.constCode,
    RangeTree.RAM.Block.size, FixedScaleController.header]


end DynApproxIdx.Main.Wave6Cells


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


open DynApproxIdx.Main DynApproxIdx.Main.FixedScaleInterface
open DynApproxIdx.Main.Wave17Counting in
/-- Publication target: scale and enlarged-allocation arithmetic at E17. -/
theorem solution {k s : ℕ} {σ : List Op}
    (hk : 1 ≤ k) (hσ : RestrictedSeq k s σ) (C₀ : ℕ) :
    ScaleArithmetic 2 3 C₀ (countingK17 C₀) k s ∧
    ((allocation17 0 1 k s σ : ℕ) : ℝ) ≤
      countingK17 C₀ * s * ((2 : ℝ) ^ k * (Real.logb 2 s) ^ k /
        (Nat.factorial k : ℝ)) * (Real.logb 2 s) ^ 3 :=
  arithmetic17_package hk hσ C₀


namespace DynApproxIdx.Main.Wave17ArithmeticPublication

open DynBrooks FixedScaleInterface Wave17Counting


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


theorem probe_arithmetic17_package :
    ScaleArithmetic 2 3 1 (countingK17 1) 1 2 ∧
    ((allocation17 0 1 1 2 probeSeq : ℕ) : ℝ) ≤
      countingK17 1 * 2 *
        ((2 : ℝ) ^ 1 * (Real.logb 2 2) ^ 1 / (Nat.factorial 1 : ℝ)) *
          (Real.logb 2 2) ^ 3 := by
  exact solution (by decide) probeSeq_restricted 1

end DynApproxIdx.Main.Wave17ArithmeticPublication

#print axioms DynApproxIdx.Main.Wave17Counting.scaleArithmetic17_e_three
#print sorries DynApproxIdx.Main.Wave17Counting.scaleArithmetic17_e_three
#print axioms DynApproxIdx.Main.Wave17Counting.counting_space17_e_three
#print sorries DynApproxIdx.Main.Wave17Counting.counting_space17_e_three
#print axioms solution
#print sorries solution
#print axioms DynApproxIdx.Main.Wave17ArithmeticPublication.probe_arithmetic17_package
#print sorries DynApproxIdx.Main.Wave17ArithmeticPublication.probe_arithmetic17_package
