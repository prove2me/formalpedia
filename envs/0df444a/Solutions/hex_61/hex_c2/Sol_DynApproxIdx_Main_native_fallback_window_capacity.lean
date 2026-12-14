-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_window_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:32:11.736614+00:00
-- url     : https://prove2.me/submissions/ae35ac38-d101-4f5f-b095-8a75192d7774

import Definitions.hex_fc.hex_9c.Def_DynApproxIdx_Main_NativeFallbackWindowCapacity

open DynApproxIdx.Main DynApproxIdx.Main.NativeFallbackWindowCapacity
open DynApproxIdx.Main.NativeEnterRejectedMode (width middle descriptor pattern snapshot scratch)
open DynApproxIdx.Main.NativeFallbackImage (growth nameBound spliceBound)
open DynApproxIdx.Main.RangeTree.RAM (cap)

private theorem textBound (σ : List Op) (i : ℕ) : (textAt σ i).length ≤ σ.length := by
  have fold (ops : List Op) (T : List ℕ) :
      (ops.foldl (fun t o => o.apply t) T).length ≤ T.length + ops.length := by
    induction ops generalizing T with
    | nil => simp
    | cons o ops ih =>
      have step : (o.apply T).length ≤ T.length+1 := by
        cases o with
        | ins i x => simp [Op.apply]; omega
        | del i => exact (List.length_eraseIdx_le T i).trans (by omega)
        | qry _ _ => simp [Op.apply]
      have recBound := ih (o.apply T)
      simp only [List.foldl_cons, List.length_cons]
      omega
  exact (fold (σ.take i) []).trans (by simp)

private theorem maxBounds (k s : ℕ) (σ : List Op) (pow : 2^k ≤ s) (count : σ.length ≤ 4*s) :
    2^k ≤ maxLen k σ ∧ maxLen k σ ≤ 4*s := by
  have fold (xs : List ℕ) (a : ℕ) (ha : a ≤ 4*s) (h : ∀ x ∈ xs, x ≤ 4*s) :
      a ≤ xs.foldl max a ∧ xs.foldl max a ≤ 4*s := by
    induction xs generalizing a with
    | nil => exact ⟨le_rfl, ha⟩
    | cons x xs ih =>
      have next := ih (max a x) (max_le ha (h x (by simp)))
        (fun y hy => h y (List.mem_cons_of_mem _ hy))
      exact ⟨(le_max_left _ _).trans next.1, next.2⟩
  refine fold _ (2^k) (by omega) ?_
  intro x hx
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
  exact (textBound σ i).trans count

private theorem logBounds (s M : ℕ) (small : 2 ≤ s) (bound : M ≤ 5*s) :
    nameBound (arena s) ≤ 16 + 2 * Nat.log 2 s ∧ spliceBound M ≤ 5 + Nat.log 2 s := by
  let j := Nat.log 2 s
  have hs : s < 2 * 2^j := by simpa [pow_succ', j] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  constructor
  · have h : arena s + 2 < 2^(16 + 2*j) := by
      rw [pow_add, Nat.mul_comm 2 j, pow_mul]
      have sq := Nat.pow_le_pow_left (show s+1 ≤ 2*2^j from hs) 2
      norm_num [arena]
      nlinarith only [sq, Nat.zero_le s]
    exact Nat.log_lt_of_lt_pow (by omega) h
  · have h : M+2 < 2^(5+j) := by
      rw [pow_add]
      norm_num
      omega
    exact Nat.log_lt_of_lt_pow (by omega) h

private theorem coarseGrowth (j : ℕ) (hj : 1 ≤ j) :
    1120*(16+2*j)^2+13+1100*(5+j)^2+18 ≤ 210000*2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ 2 j]
    nlinarith only [ih, Nat.zero_le j, Nat.zero_le (j^2)]

private theorem cursorRoom (s M N : ℕ) (small : 2 ≤ s) (count : N ≤ 4*s)
    (names : nameBound (arena s) ≤ 16 + 2 * Nat.log 2 s)
    (splice : spliceBound M ≤ 5 + Nat.log 2 s) :
    ∀ n top, n ≤ N → top ≤ initialTop s + n * perEdit s M →
      top + (N-n) * perEdit s M ≤ width (arena s) := by
  have linear : perEdit s M ≤ 210000*s := calc
    _ ≤ 1120*(16+2*Nat.log 2 s)^2+13+1100*(5+Nat.log 2 s)^2+18 := by
      unfold perEdit growth
      gcongr
    _ ≤ 210000*2^Nat.log 2 s := coarseGrowth _ (Nat.log_pos (by decide) small)
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  intro n top within allotted
  calc
    _ ≤ initialTop s + n * perEdit s M + (N-n) * perEdit s M := Nat.add_le_add_right allotted _
    _ = initialTop s + N * perEdit s M := by
      rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le within]
    _ ≤ initialTop s + 4*s * (210000*s) := Nat.add_le_add_left (Nat.mul_le_mul count linear) _
    _ ≤ width (arena s) := by
      unfold initialTop width arena
      ring_nf
      omega

private theorem scratchRoom (s sc : ℕ) (small : 2 ≤ s) (lower : s+2 ≤ sc) :
    scratch (arena s) (inverse s) + 28 < cap sc := by
  have quartic : 1100*s ≤ (s+5)^4 := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le small
    ring_nf
    omega
  calc
    _ < (1100*s)^2 := by
      have sq : 4 ≤ s^2 := Nat.pow_le_pow_left small 2
      unfold scratch arena inverse
      unfold arena
      ring_nf
      omega
    _ ≤ ((s+5)^4)^2 := Nat.pow_le_pow_left quartic 2
    _ = (s+5)^8 := by rw [← pow_mul]
    _ ≤ cap sc := Nat.pow_le_pow_left (by omega) _

theorem solution : NativeFallbackWindowCapacity.Spec := by
  intro k s σ hk seq
  let M := maxLen k σ + k + 1
  let sc := s + maxLen k σ + maxWord σ
  have pow := seq.2.1
  have count := seq.2.2.1
  have klt : k < 2^k := Nat.lt_two_pow_self
  obtain ⟨lenLo, lenHi⟩ := maxBounds k s σ pow count
  have small : 2 ≤ s := by omega
  have lower : s+2 ≤ sc := by unfold sc; omega
  have bound : M ≤ 5*s := by unfold M; omega
  have sq : s ≤ s^2 := Nat.le_self_pow (by decide) _
  have size : 256 ≤ arena s := by unfold arena; omega
  have names : σ.length + 9 ≤ arena s := by unfold arena; omega
  have windows : M ≤ arena s := by unfold arena; omega
  have radix : (sc+1)^3 < cap sc := calc
    _ < (sc+3)^3 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  obtain ⟨nameLog, spliceLog⟩ := logBounds s M small bound
  change Room s sc M σ.length
  exact {
    scale := small
    bound := bound
    count := count
    size := size
    cursor := by unfold initialTop; omega
    names := names
    windows := windows
    widthEnd := by unfold width middle; omega
    middleEnd := by unfold middle descriptor; omega
    descriptorEnd := by unfold descriptor inverse; omega
    inverseEnd := by unfold pattern; omega
    patternEnd := by unfold pattern snapshot; omega
    snapshotEnd := by unfold snapshot scratch; omega
    scratchEnd := scratchRoom s sc small lower
    radix := ⟨by omega, radix⟩
    remaining := cursorRoom s M _ small count nameLog spliceLog
    nameLog := nameLog
    spliceLog := spliceLog
    dispatch := le_max_left _ _
    edit := (le_max_left _ _).trans (le_max_right _ _)
    query := (le_max_right _ _).trans (le_max_right _ _)
  }
