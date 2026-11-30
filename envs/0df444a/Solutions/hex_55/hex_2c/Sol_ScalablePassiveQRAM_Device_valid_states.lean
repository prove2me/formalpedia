-- Prove2me | solution 1 for ScalablePassiveQRAM.Device.valid_states
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:58:09.401434+00:00
-- url     : https://prove2.me/submissions/89850892-4e3e-416f-9c60-ca0af909cd3b

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section

namespace ScalablePassiveQRAM.Device
namespace HIST

def exP (p : ExchangePort) (i : Bool) : Operation → Bool := fun op => match op with
  | .exchange r b _ => r == p && b == i
  | _ => false

def rtP (d : ℕ) : Operation → Bool := fun op => match op with
  | .route e _ _ => e == d
  | _ => false

theorem exchanged_eq (n j : ℕ) (p : ExchangePort) (i : Bool) :
    exchanged n j p i = ((schedule n).take j).any (exP p i) := rfl
theorem routeCount_eq (n j d : ℕ) :
    routeCount n j d = ((schedule n).take j).countP (rtP d) := rfl

@[simp] theorem exP_route (p i d dn bt) : exP p i (.route d dn bt) = false := rfl
@[simp] theorem exP_read (p i) : exP p i .read = false := rfl
@[simp] theorem rtP_route (d e dn bt) : rtP d (.route e dn bt) = (e == d) := rfl
@[simp] theorem rtP_read (d) : rtP d .read = false := rfl
@[simp] theorem rtP_ex (d r b e) : rtP d (.exchange r b e) = false := rfl

theorem exP_true {p : ExchangePort} {i : Bool} {op : Operation} :
    exP p i op = true ↔ ∃ d, op = .exchange p i d := by
  cases op with
  | exchange r b d => simp [exP]
  | route => simp
  | read => simp

theorem any_exP {p : ExchangePort} {i : Bool} {l : List Operation} :
    l.any (exP p i) = true ↔ ∃ d, Operation.exchange p i d ∈ l := by
  simp only [List.any_eq_true, exP_true]
  constructor
  · rintro ⟨op, h, d, rfl⟩; exact ⟨d, h⟩
  · rintro ⟨d, h⟩; exact ⟨_, h, d, rfl⟩

def LA (k : ℕ) : List Operation := (List.range k).flatMap load
def LU (n i : ℕ) : List Operation := (List.range i).flatMap (fun t => unload n (n-1-t))

theorem range_reverse_eq (n : ℕ) : (List.range n).reverse = (List.range n).map (fun t => n-1-t) := by
  rw [List.range_eq_range', List.reverse_range']
  simp [List.range_eq_range']

theorem schedule_eq (n : ℕ) : schedule n = LA n ++ query n ++ LU n n := by
  unfold schedule LA LU
  rw [range_reverse_eq, List.flatMap_map]

theorem LA_succ (k : ℕ) : LA (k+1) = LA k ++ load k := by
  simp [LA, List.range_succ, List.flatMap_append]

theorem LU_succ (n i : ℕ) : LU n (i+1) = LU n i ++ unload n (n-1-i) := by
  simp [LU, List.range_succ, List.flatMap_append]

theorem load_len (k : ℕ) : (load k).length = 2*k+2 := by simp [load]; omega
theorem query_len (n : ℕ) : (query n).length = 2*n+3 := by simp [query]; omega
theorem unload_len (n k : ℕ) : (unload n k).length = 2*k+2 := by simp [unload]; omega

theorem mem_load {k : ℕ} {op : Operation} : op ∈ load k ↔
    op = .exchange (.address k) true 0 ∨ (∃ d < k, op = .route d true true) ∨
    op = .exchange (.switch k 0) false k ∨ (∃ d < k, op = .route d false false) := by
  simp [load]; aesop

theorem mem_query {n : ℕ} {op : Operation} : op ∈ query n ↔
    op = .exchange .bus true 0 ∨ (∃ d < n, op = .route d true true) ∨ op = .read ∨
    (∃ d < n, op = .route d false true) ∨ op = .exchange .bus false 0 := by
  simp [query]; aesop

theorem mem_unload {n k : ℕ} {op : Operation} : op ∈ unload n k ↔
    (∃ d < k, op = .route d true false) ∨ op = .exchange (.switch k (visits n k)) true k ∨
    (∃ d < k, op = .route d false true) ∨ op = .exchange (.address k) false 0 := by
  simp [unload]; aesop

theorem mem_LA {k : ℕ} {op : Operation} : op ∈ LA k ↔ ∃ k' < k, op ∈ load k' := by
  simp [LA]

theorem mem_LU {n i : ℕ} {op : Operation} : op ∈ LU n i ↔ ∃ t < i, op ∈ unload n (n-1-t) := by
  simp [LU]

@[simp] theorem mem_LA_addr {k k' d : ℕ} {i : Bool} :
    Operation.exchange (.address k') i d ∈ LA k ↔ i = true ∧ k' < k ∧ d = 0 := by
  simp only [mem_LA, mem_load]; constructor
  · rintro ⟨k'', hk, h⟩; aesop
  · rintro ⟨rfl, h, rfl⟩; exact ⟨k', h, by simp⟩

@[simp] theorem mem_LA_bus {k d : ℕ} {i : Bool} : Operation.exchange .bus i d ∈ LA k ↔ False := by
  simp only [mem_LA, mem_load, iff_false]; aesop

@[simp] theorem mem_LA_sw {k d' r dd : ℕ} {i : Bool} :
    Operation.exchange (.switch d' r) i dd ∈ LA k ↔ i = false ∧ d' < k ∧ r = 0 ∧ dd = d' := by
  simp only [mem_LA, mem_load]; constructor
  · rintro ⟨k'', hk, h⟩; aesop
  · rintro ⟨rfl, h, rfl, rfl⟩; exact ⟨_, h, by simp⟩

@[simp] theorem mem_query_ex {n d : ℕ} {p : ExchangePort} {i : Bool} :
    Operation.exchange p i d ∈ query n ↔ p = .bus ∧ d = 0 := by
  simp only [mem_query]; constructor
  · intro h; aesop
  · rintro ⟨rfl, rfl⟩; cases i <;> simp

@[simp] theorem mem_LU_addr {n t k' d : ℕ} {i : Bool} (ht : t ≤ n) :
    Operation.exchange (.address k') i d ∈ LU n t ↔ i = false ∧ d = 0 ∧ n - t ≤ k' ∧ k' < n := by
  simp only [mem_LU, mem_unload]; constructor
  · rintro ⟨t', ht', h⟩
    rcases h with ⟨_, _, h⟩ | h | ⟨_, _, h⟩ | h <;> simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h; refine ⟨rfl, rfl, ?_, ?_⟩ <;> omega
  · rintro ⟨rfl, rfl, h1, h2⟩
    refine ⟨n-1-k', by omega, ?_⟩
    right; right; right; simp; omega

@[simp] theorem mem_LU_bus {n t d : ℕ} {i : Bool} : Operation.exchange .bus i d ∈ LU n t ↔ False := by
  simp only [mem_LU, mem_unload, iff_false]; aesop

@[simp] theorem mem_LU_sw {n t d' r dd : ℕ} {i : Bool} (ht : t ≤ n) :
    Operation.exchange (.switch d' r) i dd ∈ LU n t ↔
      i = true ∧ r = visits n d' ∧ dd = d' ∧ n - t ≤ d' ∧ d' < n := by
  simp only [mem_LU, mem_unload]; constructor
  · rintro ⟨t', ht', h⟩
    rcases h with ⟨_, _, h⟩ | h | ⟨_, _, h⟩ | h <;> simp at h
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := h; refine ⟨rfl, rfl, rfl, ?_, ?_⟩ <;> omega
  · rintro ⟨rfl, rfl, rfl, h1, h2⟩
    refine ⟨n-1-dd, by omega, ?_⟩
    right; left
    have e : n - 1 - (n - 1 - dd) = dd := by omega
    simp [e]

theorem countP_rt_range_map (d m : ℕ) (dn bt : Bool) :
    ((List.range m).map (fun e => Operation.route e dn bt)).countP (rtP d) =
      if d < m then 1 else 0 := by
  rw [List.countP_map]
  have : (rtP d ∘ fun e => Operation.route e dn bt) = (· == d) := by
    funext e; simp
  rw [this, ← List.count, List.count_range]

theorem countP_rt_range_rev_map (d m : ℕ) (dn bt : Bool) :
    ((List.range m).reverse.map (fun e => Operation.route e dn bt)).countP (rtP d) =
      if d < m then 1 else 0 := by
  rw [List.countP_map, List.countP_reverse, ← List.countP_map, countP_rt_range_map]

theorem countP_rt_load (d k : ℕ) : (load k).countP (rtP d) = if d < k then 2 else 0 := by
  simp only [load, List.countP_append, List.countP_singleton, rtP_ex, countP_rt_range_rev_map, countP_rt_range_map]
  split_ifs <;> simp_all

theorem countP_rt_query (d n : ℕ) : (query n).countP (rtP d) = if d < n then 2 else 0 := by
  simp only [query, List.countP_append, List.countP_singleton, rtP_ex, rtP_read, countP_rt_range_rev_map, countP_rt_range_map]
  split_ifs <;> simp_all

theorem countP_rt_unload (d n k : ℕ) : (unload n k).countP (rtP d) = if d < k then 2 else 0 := by
  simp only [unload, List.countP_append, List.countP_singleton, rtP_ex, countP_rt_range_rev_map, countP_rt_range_map]
  split_ifs <;> simp_all

theorem countP_rt_LA (d k : ℕ) : (LA k).countP (rtP d) = 2 * (k - (d+1)) := by
  induction k with
  | zero => simp [LA]
  | succ k ih =>
    rw [LA_succ, List.countP_append, ih, countP_rt_load]
    split_ifs <;> omega

theorem countP_rt_LU (d n t : ℕ) (ht : t ≤ n) : (LU n t).countP (rtP d) = 2 * min t (n - (d+1)) := by
  induction t with
  | zero => simp [LU]
  | succ t ih =>
    rw [LU_succ, List.countP_append, ih (by omega), countP_rt_unload]
    split_ifs <;> omega

theorem load_eq (k : ℕ) : load k = Operation.exchange (.address k) true 0 ::
    ((List.range k).map (fun e => Operation.route e true true) ++
    Operation.exchange (.switch k 0) false k ::
    (List.range k).map (fun t => Operation.route (k-1-t) false false)) := by
  simp [load, range_reverse_eq]

theorem load_pos (k i : ℕ) (hi : i < 2*k+2) :
  (i = 0 ∧ (load k).take i = [] ∧ (load k)[i]? = some (.exchange (.address k) true 0)) ∨
  (∃ d < k, i = 1+d ∧ (load k).take i = .exchange (.address k) true 0 ::
      (List.range d).map (fun e => .route e true true) ∧ (load k)[i]? = some (.route d true true)) ∨
  (i = k+1 ∧ (load k).take i = .exchange (.address k) true 0 ::
      (List.range k).map (fun e => .route e true true) ∧
      (load k)[i]? = some (.exchange (.switch k 0) false k)) ∨
  (∃ t < k, i = k+2+t ∧ (load k).take i = .exchange (.address k) true 0 ::
      ((List.range k).map (fun e => .route e true true) ++ .exchange (.switch k 0) false k ::
      (List.range t).map (fun t' => .route (k-1-t') false false)) ∧
      (load k)[i]? = some (.route (k-1-t) false false)) := by
  rw [load_eq]
  rcases Nat.lt_or_ge i 1 with h | h
  · left; refine ⟨by omega, ?_⟩; obtain rfl : i = 0 := by omega
    simp
  rcases Nat.lt_or_ge i (k+1) with h' | h'
  · right; left
    obtain ⟨d, rfl⟩ : ∃ d, i = 1 + d := ⟨i - 1, by omega⟩
    refine ⟨d, by omega, rfl, ?_, ?_⟩
    · rw [Nat.add_comm, List.take_succ_cons, List.take_append_of_le_length (by simp; omega)]
      simp only [List.cons.injEq, true_and]
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : d < k)]
  rcases Nat.lt_or_ge i (k+2) with h'' | h''
  · right; right; left
    obtain rfl : i = k + 1 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_succ_cons, List.take_append_of_le_length (by simp)]
      simp
    · rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
      simp
  · right; right; right
    obtain ⟨t, rfl⟩ : ∃ t, i = k + 2 + t := ⟨i - (k+2), by omega⟩
    refine ⟨t, by omega, rfl, ?_, ?_⟩
    · rw [show k + 2 + t = (k + 1 + t) + 1 by omega, List.take_succ_cons,
        List.take_append]
      simp only [List.cons.injEq, true_and, List.length_map, List.length_range]
      rw [show k+1+t-k = t+1 by omega, List.take_succ_cons, List.take_of_length_le (by simp; omega),
        ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [show k + 2 + t = (k + 1 + t) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show k+1+t-k = t+1 by omega, List.getElem?_cons_succ]
      simp [List.getElem?_range (by omega : t < k)]

theorem query_eq (n : ℕ) : query n = Operation.exchange .bus true 0 ::
    ((List.range n).map (fun e => Operation.route e true true) ++ Operation.read ::
    ((List.range n).map (fun t => Operation.route (n-1-t) false true) ++
      [Operation.exchange .bus false 0])) := by
  simp [query, range_reverse_eq]

theorem query_pos (n i : ℕ) (hi : i < 2*n+3) :
  (i = 0 ∧ (query n).take i = [] ∧ (query n)[i]? = some (.exchange .bus true 0)) ∨
  (∃ d < n, i = 1+d ∧ (query n).take i = .exchange .bus true 0 ::
      (List.range d).map (fun e => .route e true true) ∧ (query n)[i]? = some (.route d true true)) ∨
  (i = n+1 ∧ (query n).take i = .exchange .bus true 0 ::
      (List.range n).map (fun e => .route e true true) ∧ (query n)[i]? = some .read) ∨
  (∃ t < n, i = n+2+t ∧ (query n).take i = .exchange .bus true 0 ::
      ((List.range n).map (fun e => .route e true true) ++ .read ::
      (List.range t).map (fun t' => .route (n-1-t') false true)) ∧
      (query n)[i]? = some (.route (n-1-t) false true)) ∨
  (i = 2*n+2 ∧ (query n).take i = .exchange .bus true 0 ::
      ((List.range n).map (fun e => .route e true true) ++ .read ::
      (List.range n).map (fun t' => .route (n-1-t') false true)) ∧
      (query n)[i]? = some (.exchange .bus false 0)) := by
  rw [query_eq]
  rcases Nat.lt_or_ge i 1 with h | h
  · left; refine ⟨by omega, ?_⟩; obtain rfl : i = 0 := by omega
    simp
  rcases Nat.lt_or_ge i (n+1) with h' | h'
  · right; left
    obtain ⟨d, rfl⟩ : ∃ d, i = 1 + d := ⟨i - 1, by omega⟩
    refine ⟨d, by omega, rfl, ?_, ?_⟩
    · rw [Nat.add_comm, List.take_succ_cons, List.take_append_of_le_length (by simp; omega)]
      simp only [List.cons.injEq, true_and]
      rw [← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : d < n)]
  rcases Nat.lt_or_ge i (n+2) with h'' | h''
  · right; right; left
    obtain rfl : i = n + 1 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_succ_cons, List.take_append_of_le_length (by simp)]
      simp
    · rw [List.getElem?_cons_succ, List.getElem?_append_right (by simp)]
      simp
  rcases Nat.lt_or_ge i (2*n+2) with h3 | h3
  · right; right; right; left
    obtain ⟨t, rfl⟩ : ∃ t, i = n + 2 + t := ⟨i - (n+2), by omega⟩
    refine ⟨t, by omega, rfl, ?_, ?_⟩
    · rw [show n + 2 + t = (n + 1 + t) + 1 by omega, List.take_succ_cons, List.take_append]
      simp only [List.cons.injEq, true_and, List.length_map, List.length_range]
      rw [show n+1+t-n = t+1 by omega, List.take_succ_cons, List.take_of_length_le (by simp; omega),
        List.take_append_of_le_length (by simp; omega),
        ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [show n + 2 + t = (n + 1 + t) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show n+1+t-n = t+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : t < n)]
  · right; right; right; right
    obtain rfl : i = 2 * n + 2 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [show 2 * n + 2 = (n + 1 + n) + 1 by omega, List.take_succ_cons, List.take_append]
      simp only [List.cons.injEq, true_and, List.length_map, List.length_range]
      rw [show n+1+n-n = n+1 by omega, List.take_succ_cons, List.take_of_length_le (by simp),
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [show 2 * n + 2 = (n + 1 + n) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp)]
      simp only [List.length_map, List.length_range]
      rw [show n+1+n-n = n+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp)]
      simp

theorem unload_eq (n k : ℕ) : unload n k =
    (List.range k).map (fun e => Operation.route e true false) ++
    Operation.exchange (.switch k (visits n k)) true k ::
    ((List.range k).map (fun t => Operation.route (k-1-t) false true) ++
      [Operation.exchange (.address k) false 0]) := by
  simp [unload, range_reverse_eq]

theorem unload_pos (n k i : ℕ) (hi : i < 2*k+2) :
  (∃ d < k, i = d ∧ (unload n k).take i = (List.range d).map (fun e => .route e true false) ∧
      (unload n k)[i]? = some (.route d true false)) ∨
  (i = k ∧ (unload n k).take i = (List.range k).map (fun e => .route e true false) ∧
      (unload n k)[i]? = some (.exchange (.switch k (visits n k)) true k)) ∨
  (∃ t < k, i = k+1+t ∧ (unload n k).take i = (List.range k).map (fun e => .route e true false) ++
      .exchange (.switch k (visits n k)) true k ::
      (List.range t).map (fun t' => .route (k-1-t') false true) ∧
      (unload n k)[i]? = some (.route (k-1-t) false true)) ∨
  (i = 2*k+1 ∧ (unload n k).take i = (List.range k).map (fun e => .route e true false) ++
      .exchange (.switch k (visits n k)) true k ::
      (List.range k).map (fun t' => .route (k-1-t') false true) ∧
      (unload n k)[i]? = some (.exchange (.address k) false 0)) := by
  rw [unload_eq]
  rcases Nat.lt_or_ge i k with h | h
  · left
    refine ⟨i, h, rfl, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by simp; omega), ← List.map_take, List.take_range,
        Nat.min_eq_left (by omega)]
    · rw [List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range h]
  rcases Nat.lt_or_ge i (k+1) with h' | h'
  · right; left
    obtain rfl : i = k := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [List.getElem?_append_right (by simp)]
      simp
  rcases Nat.lt_or_ge i (2*k+1) with h3 | h3
  · right; right; left
    obtain ⟨t, rfl⟩ : ∃ t, i = k + 1 + t := ⟨i - (k+1), by omega⟩
    refine ⟨t, by omega, rfl, ?_, ?_⟩
    · rw [List.take_append]
      simp only [List.length_map, List.length_range]
      rw [List.take_of_length_le (by simp; omega), show k+1+t-k = t+1 by omega, List.take_succ_cons,
        List.take_append_of_le_length (by simp; omega),
        ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show k+1+t-k = t+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by simp; omega)]
      simp [List.getElem?_range (by omega : t < k)]
  · right; right; right
    obtain rfl : i = 2 * k + 1 := by omega
    refine ⟨rfl, ?_, ?_⟩
    · rw [List.take_append]
      simp only [List.length_map, List.length_range]
      rw [List.take_of_length_le (by simp; omega), show 2*k+1-k = k+1 by omega, List.take_succ_cons,
        List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      rw [show 2*k+1-k = k+1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_right (by simp)]
      simp

theorem flatMap_index {α : Type} (f : ℕ → List α) (m j : ℕ)
    (hj : j < ((List.range m).flatMap f).length) :
    ∃ k < m, ∃ i < (f k).length,
      ((List.range m).flatMap f).take j = (List.range k).flatMap f ++ (f k).take i ∧
      ((List.range m).flatMap f)[j]? = (f k)[i]? := by
  induction m with
  | zero => simp at hj
  | succ m ih =>
    have e : (List.range (m+1)).flatMap f = (List.range m).flatMap f ++ f m := by
      simp [List.range_succ, List.flatMap_append]
    rw [e] at hj ⊢
    rcases Nat.lt_or_ge j ((List.range m).flatMap f).length with h | h
    · obtain ⟨k, hk, i, hi, h1, h2⟩ := ih h
      refine ⟨k, by omega, i, hi, ?_, ?_⟩
      · rw [List.take_append_of_le_length h.le, h1]
      · rw [List.getElem?_append_left h, h2]
    · refine ⟨m, by omega, j - ((List.range m).flatMap f).length, ?_, ?_, ?_⟩
      · rw [List.length_append] at hj; omega
      · rw [List.take_append, List.take_of_length_le h]
      · rw [List.getElem?_append_right h]

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

def bitOf (n : ℕ) (x : Address n) (b : Bool) : ExchangePort → Bool
  | .address k => bits n x k
  | .bus => b
  | .switch d _ => bits n x d

def fStep (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (s : Fin 3) (op : Operation) : Fin 3 :=
  match op with
  | .exchange r into _ => if into then bitFlavor (bitOf n x b r) else 0
  | .route _ _ _ => s
  | .read => bitFlavor (xor (s == 2) (D x))

def flavL (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (l : List Operation) : Fin 3 :=
  l.foldl (fStep n x b D) 0

def depL (n : ℕ) (l : List Operation) : ℕ := (l.getLast?.map (Operation.targetDepth n)).getD 0

theorem foldl_fStep_route_map (n : ℕ) (x : Address n) (b : Bool) (D : Database n)
    (l : List ℕ) (g : ℕ → ℕ) (dn bt : Bool) (s : Fin 3) :
    (l.map fun e => Operation.route (g e) dn bt).foldl (fStep n x b D) s = s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.foldl_cons]; rw [ih]; rfl

theorem foldl_fStep_route_map' (n : ℕ) (x : Address n) (b : Bool) (D : Database n)
    (l : List ℕ) (dn bt : Bool) (s : Fin 3) :
    (l.map fun e => Operation.route e dn bt).foldl (fStep n x b D) s = s :=
  foldl_fStep_route_map n x b D l id dn bt s

theorem flavL_append (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (l1 l2 : List Operation) :
    flavL n x b D (l1 ++ l2) = l2.foldl (fStep n x b D) (flavL n x b D l1) := by
  simp [flavL, List.foldl_append]

theorem foldl_fStep_load (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (k : ℕ) (s : Fin 3) :
    (load k).foldl (fStep n x b D) s = 0 := by
  rw [load_eq]
  simp only [List.foldl_cons, List.foldl_append, foldl_fStep_route_map', foldl_fStep_route_map]
  rfl

theorem foldl_fStep_unload (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (k : ℕ) (s : Fin 3) :
    (unload n k).foldl (fStep n x b D) s = 0 := by
  rw [unload_eq]
  simp only [List.foldl_cons, List.foldl_append, foldl_fStep_route_map', foldl_fStep_route_map,
    List.foldl_nil]
  rfl

theorem foldl_fStep_query (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (s : Fin 3) :
    (query n).foldl (fStep n x b D) s = 0 := by
  rw [query_eq]
  simp only [List.foldl_cons, List.foldl_append, foldl_fStep_route_map', foldl_fStep_route_map,
    List.foldl_nil]
  rfl

theorem flavL_LA (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (k : ℕ) :
    flavL n x b D (LA k) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [LA_succ, flavL_append, foldl_fStep_load]

theorem flavL_LU (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (t : ℕ) :
    flavL n x b D (LA n ++ query n ++ LU n t) = 0 := by
  induction t with
  | zero => simp [LU, flavL_append, foldl_fStep_query]
  | succ t ih => rw [LU_succ, ← List.append_assoc, flavL_append, foldl_fStep_unload]

theorem depL_append_ne_nil (n : ℕ) (l1 l2 : List Operation) (h : l2 ≠ []) :
    depL n (l1 ++ l2) = depL n l2 := by
  obtain ⟨a, ha⟩ : ∃ a, l2.getLast? = some a := by
    cases h' : l2.getLast? with
    | none => simp at h'; exact absurd h' h
    | some a => exact ⟨a, rfl⟩
  simp [depL, List.getLast?_append, ha]

theorem depL_append_singleton (n : ℕ) (l : List Operation) (a : Operation) :
    depL n (l ++ [a]) = a.targetDepth n := by
  simp [depL]

theorem depL_cons (n : ℕ) (a : Operation) (l : List Operation) :
    depL n (a :: l) = if l = [] then a.targetDepth n else depL n l := by
  split_ifs with h
  · subst h; simp [depL]
  · rw [show a :: l = [a] ++ l from rfl, depL_append_ne_nil n _ _ h]

theorem depL_append_map_range (n : ℕ) (l : List Operation) (f : ℕ → Operation) (m : ℕ) :
    depL n (l ++ (List.range m).map f) = if m = 0 then depL n l else (f (m-1)).targetDepth n := by
  split_ifs with h
  · subst h; simp
  · rw [depL_append_ne_nil n _ _ (by simp; omega)]
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simp [depL, List.range_succ]

theorem depL_cons_map_range (n : ℕ) (a : Operation) (f : ℕ → Operation) (m : ℕ) :
    depL n (a :: (List.range m).map f) = if m = 0 then a.targetDepth n else (f (m-1)).targetDepth n := by
  rw [show a :: (List.range m).map f = [a] ++ (List.range m).map f from rfl, depL_append_map_range]
  simp [depL]

theorem depL_LA (n k : ℕ) : depL n (LA k) = 0 := by
  cases k with
  | zero => simp [LA, depL]
  | succ k =>
    rw [LA_succ, depL_append_ne_nil n _ _ (by simp [load])]
    rw [load_eq, depL_cons, if_neg (by simp)]
    rw [depL_append_ne_nil n _ _ (by simp), depL_cons_map_range]
    split_ifs with h <;> simp [Operation.targetDepth, h]

theorem depL_LU (n t : ℕ) : depL n (LA n ++ query n ++ LU n t) = 0 := by
  cases t with
  | zero =>
    simp only [LU, List.range_zero, List.flatMap_nil, List.append_nil]
    rw [depL_append_ne_nil n _ _ (by simp [query])]
    simp only [query]; rw [depL_append_singleton]; rfl
  | succ t =>
    rw [LU_succ, ← List.append_assoc, depL_append_ne_nil n _ _ (by simp [unload])]
    simp only [unload]; rw [depL_append_singleton]; rfl

theorem depL_LU' (n t : ℕ) : depL n (LA n ++ (query n ++ LU n t)) = 0 := by
  rw [← List.append_assoc]; exact depL_LU n t

theorem countP_rt_up (d k t : ℕ) (dn bt : Bool) (ht : t ≤ k) :
    ((List.range t).map (fun t' => Operation.route (k-1-t') dn bt)).countP (rtP d) =
      if k - t ≤ d ∧ d < k then 1 else 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.countP_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.countP_cons, List.countP_nil, rtP_route]
    by_cases h : k - 1 - t = d
    · simp [h]; split_ifs <;> omega
    · simp [h]; split_ifs <;> omega

theorem advance_fst (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (st : Fin 3 × Basis n)
    (op : Operation) (hop : (schedule n)[j]? = some op) :
    (advance n j x b D st).1 = fStep n x b D st.1 op := by
  unfold advance
  simp only [hop]
  cases op with
  | exchange r into d => cases r <;> cases into <;> rfl
  | route d dn bt => rfl
  | read => rfl

def OK (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (pre : List Operation) :
    Operation → Prop
  | .exchange (.address k) true d => k < n ∧ (∀ e, Operation.exchange (.address k) true e ∉ pre) ∧
      (∀ e, Operation.exchange (.address k) false e ∉ pre) ∧ flavL n x b D pre = 0 ∧ depL n pre = d
  | .exchange (.address k) false d => k < n ∧ (∃ e, Operation.exchange (.address k) true e ∈ pre) ∧
      (∀ e, Operation.exchange (.address k) false e ∉ pre) ∧
      flavL n x b D pre = bitFlavor (bits n x k) ∧ depL n pre = d
  | .exchange .bus true d => (∀ e, Operation.exchange .bus true e ∉ pre) ∧
      (∀ e, Operation.exchange .bus false e ∉ pre) ∧ flavL n x b D pre = 0 ∧ depL n pre = d
  | .exchange .bus false d => (∃ e, Operation.exchange .bus true e ∈ pre) ∧
      (∀ e, Operation.exchange .bus false e ∉ pre) ∧
      flavL n x b D pre = bitFlavor (xor b (D x)) ∧ depL n pre = d
  | .exchange (.switch k r) false d => k < n ∧ r = 0 ∧ d = k ∧
      (∀ e, Operation.exchange (.switch k 0) false e ∉ pre) ∧
      (∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ pre) ∧
      pre.countP (rtP k) = 0 ∧ flavL n x b D pre = bitFlavor (bits n x k) ∧ depL n pre = d
  | .exchange (.switch k r) true d => k < n ∧ r = visits n k ∧ d = k ∧
      (∃ e, Operation.exchange (.switch k 0) false e ∈ pre) ∧
      (∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ pre) ∧
      pre.countP (rtP k) = visits n k ∧ flavL n x b D pre = 0 ∧ depL n pre = d
  | .route d down bit => d < n ∧ (∃ e, Operation.exchange (.switch d 0) false e ∈ pre) ∧
      (∀ e, Operation.exchange (.switch d (visits n d)) true e ∉ pre) ∧
      pre.countP (rtP d) < visits n d ∧ flavL n x b D pre ∈ flavors bit ∧
      depL n pre = (if down then d else d+1)
  | .read => flavL n x b D pre = bitFlavor b ∧ depL n pre = n

theorem bitFlavor_mem (c : Bool) : bitFlavor c ∈ flavors true := by
  cases c <;> simp [bitFlavor, flavors]

theorem bitFlavor_beq_two (c : Bool) : (bitFlavor c == 2) = c := by
  cases c <;> rfl

theorem ok_all (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) :
    ∃ op, (schedule n)[j]? = some op ∧ OK n x b D ((schedule n).take j) op := by
  unfold length at hj
  rw [schedule_eq] at hj ⊢
  rcases Nat.lt_or_ge j (LA n).length with h | h
  · rw [List.append_assoc, List.getElem?_append_left h, List.take_append_of_le_length h.le]
    obtain ⟨k, hk, i, hi, ht, hg⟩ := flatMap_index load n j h
    change (LA n).take j = LA k ++ (load k).take i at ht
    change (LA n)[j]? = (load k)[i]? at hg
    rw [ht, hg]
    rw [load_len] at hi
    rcases load_pos k i hi with ⟨rfl, h1, h2⟩ | ⟨d, hd, rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ |
      ⟨t, ht', rfl, h1, h2⟩ <;> rw [h1, h2] <;> refine ⟨_, rfl, ?_⟩ <;> simp only [OK]
    · simp [flavL_LA, depL_LA, hk]
    · refine ⟨by omega, ⟨d, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map]
        simp [visits]; omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨hk, by simp, by simp, by simp, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map]
        simp
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']; rfl
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨by omega, ⟨k-1-t, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map,
          countP_rt_up _ _ _ _ _ ht'.le]
        simp only [visits]; split_ifs <;> omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        simp [fStep, flavors]
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons, if_neg (by simp),
          depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
  rcases Nat.lt_or_ge j ((LA n).length + (query n).length) with h' | h'
  · rw [List.append_assoc, List.getElem?_append_right h, List.getElem?_append_left (by omega),
      List.take_append, List.take_of_length_le h, List.take_append_of_le_length (by omega)]
    have hi : j - (LA n).length < 2*n+3 := by rw [← query_len]; omega
    rcases query_pos n _ hi with ⟨h0, h1, h2⟩ | ⟨d, hd, h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨t, ht', h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h1, h2] <;> refine ⟨_, rfl, ?_⟩ <;> simp only [OK]
    · simp [flavL_LA, depL_LA]
    · refine ⟨hd, ⟨d, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_range_map]
        simp [visits]; omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨?_, ?_⟩
      · simp only [flavL_append, flavL_LA, List.foldl_cons, foldl_fStep_route_map']; rfl
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨by omega, ⟨n-1-t, by simp; omega⟩, by simp, ?_, ?_, ?_⟩
      · simp only [List.countP_append, List.countP_cons, rtP_ex, rtP_read, countP_rt_LA,
          countP_rt_range_map, countP_rt_up _ _ _ _ _ ht'.le]
        simp only [visits, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; split_ifs <;> omega
      · simp only [flavL_append, flavL_LA, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons, if_neg (by simp),
          depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨⟨0, by simp⟩, by simp, ?_, ?_⟩
      · simp only [flavL_append, flavL_LA, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        simp [fStep, bitOf, bitFlavor_beq_two]
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_cons, if_neg (by simp),
          depL_append_ne_nil _ _ _ (by simp), depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
  · have h'' : (LA n ++ query n).length ≤ j := by simp; omega
    rw [List.getElem?_append_right h'', List.take_append, List.take_of_length_le h'']
    obtain ⟨t, ht, i, hi, ht2, hg⟩ := flatMap_index (fun t => unload n (n-1-t)) n
      (j - (LA n ++ query n).length) (by
        have : j - (LA n ++ query n).length < (LU n n).length := by
          simp only [List.length_append] at hj ⊢; omega
        exact this)
    change (LU n n).take _ = LU n t ++ (unload n (n-1-t)).take i at ht2
    change (LU n n)[_]? = (unload n (n-1-t))[i]? at hg
    rw [ht2, hg, ← List.append_assoc]
    rw [unload_len] at hi
    have htn : t ≤ n := ht.le
    rcases unload_pos n (n-1-t) i hi with ⟨d, hd, h0, h1, h2⟩ | ⟨h0, h1, h2⟩ |
      ⟨t', ht', h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> rw [h1, h2] <;> refine ⟨_, rfl, ?_⟩ <;> simp only [OK]
    · refine ⟨by omega, ⟨d, by simp; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_sw htn]; omega
      · simp only [List.countP_append, countP_rt_LA, countP_rt_query, countP_rt_LU _ _ _ htn,
          countP_rt_range_map]
        rw [Nat.min_eq_left (by omega)]
        simp only [visits]; split_ifs <;> omega
      · rw [flavL_append, foldl_fStep_route_map', flavL_LU]; simp [flavors]
      · rw [depL_append_map_range]
        split_ifs <;> simp [Operation.targetDepth, depL_LU'] <;> omega
    · refine ⟨by omega, by simp, by simp, ⟨n-1-t, by simp; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_sw htn]; omega
      · simp only [List.countP_append, countP_rt_LA, countP_rt_query, countP_rt_LU _ _ _ htn,
          countP_rt_range_map]
        rw [Nat.min_eq_left (by omega)]
        simp only [visits]; split_ifs <;> omega
      · rw [flavL_append, foldl_fStep_route_map', flavL_LU]
      · rw [depL_append_map_range]
        split_ifs <;> simp [Operation.targetDepth, depL_LU'] <;> omega
    · refine ⟨by omega, ⟨n-1-t-1-t', by simp; omega⟩, ?_, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_sw htn]; omega
      · simp only [List.countP_append, List.countP_cons, rtP_ex, countP_rt_LA, countP_rt_query,
          countP_rt_LU _ _ _ htn, countP_rt_range_map, countP_rt_up _ _ _ _ _ ht'.le]
        rw [Nat.min_eq_left (by omega)]
        simp only [visits, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; split_ifs <;> omega
      · simp only [flavL_append, flavL_LU, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        exact bitFlavor_mem _
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_append_ne_nil _ _ _ (by simp),
          depL_cons_map_range]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> simp [Operation.targetDepth] <;> omega
    · refine ⟨by omega, ⟨0, by simp; omega⟩, ?_, ?_, ?_⟩
      · intro e; simp [mem_LU_addr htn]; omega
      · simp only [flavL_append, flavL_LU, List.foldl_cons, List.foldl_append,
          foldl_fStep_route_map', foldl_fStep_route_map]
        rfl
      · rw [depL_append_ne_nil _ _ _ (by simp), depL_append_ne_nil _ _ _ (by simp),
          depL_cons_map_range]
        split_ifs <;> simp [Operation.targetDepth] <;> omega

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histCfgDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histCfgDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def V (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (s : Fin 3) : Basis n := fun q =>
  match q with
  | .inl pc => portContents n j x b D pc
  | .inr (.inl (.inl ⟨k, v, c⟩)) => decide (k.val = j ∧ v = (fun i => bits n x i.val) ∧ c = s)
  | .inr (.inl (.inr sw)) => switchContents n j x sw
  | .inr (.inr a) => D a

theorem carrierQ_eq {n j : ℕ} (hj : j ≤ length n) (p : ℕ → Bool) (s : Fin 3) :
    carrierQ n j p s = Sum.inr (Sum.inl (Sum.inl ⟨⟨j, by omega⟩, (fun i => p i.val, s)⟩)) := by
  have key : ∀ (a c : ℕ) (ha : a < length n + 1) (hc : c < length n + 1), a = c →
      (Sum.inr (Sum.inl (Sum.inl ⟨⟨a,ha⟩, (fun i => p i.val, s)⟩)) : Qubit n) =
      Sum.inr (Sum.inl (Sum.inl ⟨⟨c,hc⟩, (fun i => p i.val, s)⟩)) := by
    rintro a c ha hc rfl; rfl
  exact key _ _ _ _ (Nat.mod_eq_of_lt (by omega))

theorem carrier_eq_iff {n j : ℕ} (hj : j ≤ length n) (p : ℕ → Bool) (s : Fin 3)
    (k : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (c : Fin 3) :
    (Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n j p s ↔
      k.val = j ∧ v = (fun i => p i.val) ∧ c = s := by
  rw [carrierQ_eq hj]
  rcases k with ⟨k, hk⟩
  simp only [Sum.inr.injEq, Sum.inl.injEq]
  constructor
  · intro h
    rw [Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Fin.mk.injEq] at h1
    subst h1
    have h3 := Prod.ext_iff.mp (eq_of_heq h2)
    exact ⟨rfl, h3.1, h3.2⟩
  · rintro ⟨h1, h2, h3⟩
    subst h1 h2 h3
    rfl

theorem portQ_eq_iff {n k : ℕ} (hk : k ≤ n) (c : Bool) (k' : Fin (n+1)) (c' : Bool) :
    (Sum.inl (k', c') : Qubit n) = portQ n k c ↔ k'.val = k ∧ c' = c := by
  unfold portQ
  simp [Fin.ext_iff, Nat.mod_eq_of_lt (show k < n + 1 by omega)]

theorem switchQ_some {n d : ℕ} (hd : d < n) (r : ℕ) (hr : r ≤ visits n d) (p : ℕ → Bool) (c : Bool) :
    switchQ n d r p c = some (Sum.inr (Sum.inl (Sum.inr ⟨⟨d, hd⟩, (fun i => p i.val, ⟨r, Nat.lt_succ_of_le hr⟩, c)⟩))) := by
  unfold switchQ
  rw [dif_pos hd]
  simp [Nat.mod_eq_of_lt (show r < visits n d + 1 by omega)]

theorem switch_eq_iff {n d : ℕ} (hd : d < n) (r : ℕ) (hr : r ≤ visits n d) (p : ℕ → Bool) (c : Bool)
    (d' : Fin n) (v : Fin d' → Bool) (r' : Fin (visits n d' + 1)) (c' : Bool) :
    (Sum.inr (Sum.inl (Sum.inr ⟨d', (v, r', c')⟩)) : Qubit n) =
      Sum.inr (Sum.inl (Sum.inr ⟨⟨d, hd⟩, (fun i => p i.val, ⟨r, Nat.lt_succ_of_le hr⟩, c)⟩)) ↔
      d'.val = d ∧ v = (fun i => p i.val) ∧ r'.val = r ∧ c' = c := by
  rcases d' with ⟨d', hd'⟩
  simp only [Sum.inr.injEq, Sum.inl.injEq]
  constructor
  · intro h
    rw [Sigma.mk.inj_iff] at h
    obtain ⟨h1, h2⟩ := h
    simp only [Fin.mk.injEq] at h1
    subst h1
    have h3 := Prod.ext_iff.mp (eq_of_heq h2)
    have h4 := Prod.ext_iff.mp h3.2
    exact ⟨rfl, h3.1, by simpa using congrArg Fin.val h4.1, h4.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    subst h1 h2 h4
    have : r' = ⟨r, Nat.lt_succ_of_le hr⟩ := Fin.ext h3
    subst this
    rfl

@[simp] theorem inl_ne_carrierQ {n j : ℕ} (pc : Ports n) (p : ℕ → Bool) (s : Fin 3) :
    (Sum.inl pc : Qubit n) ≠ carrierQ n j p s := by simp [carrierQ]
@[simp] theorem mem_ne_carrierQ {n j : ℕ} (a : Address n) (p : ℕ → Bool) (s : Fin 3) :
    (Sum.inr (Sum.inr a) : Qubit n) ≠ carrierQ n j p s := by simp [carrierQ]
@[simp] theorem sw_ne_carrierQ {n j : ℕ} (w : Switch n) (p : ℕ → Bool) (s : Fin 3) :
    (Sum.inr (Sum.inl (Sum.inr w)) : Qubit n) ≠ carrierQ n j p s := by simp [carrierQ]
@[simp] theorem inr_ne_portQ {n k : ℕ} (q : Auxiliary n ⊕ Address n) (c : Bool) :
    (Sum.inr q : Qubit n) ≠ portQ n k c := by simp [portQ]

@[simp] theorem beq_port_switch (a r a' r' : ℕ) :
    (ExchangePort.switch a r == ExchangePort.switch a' r') = (decide (a = a') && decide (r = r')) := by
  rw [Bool.eq_iff_iff]; simp [beq_iff_eq]
@[simp] theorem beq_port_address (a a' : ℕ) :
    (ExchangePort.address a == ExchangePort.address a') = decide (a = a') := by
  rw [Bool.eq_iff_iff]; simp [beq_iff_eq]

theorem take_succ_op {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op) :
    (schedule n).take (j+1) = (schedule n).take j ++ [op] := by
  rw [List.take_add_one, hop]; rfl

theorem exchanged_succ {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op)
    (p : ExchangePort) (i : Bool) :
    exchanged n (j+1) p i = (exchanged n j p i || exP p i op) := by
  rw [exchanged_eq, exchanged_eq, take_succ_op hop, List.any_append]; simp

theorem routeCount_succ {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op) (d : ℕ) :
    routeCount n (j+1) d = routeCount n j d + if rtP d op then 1 else 0 := by
  rw [routeCount_eq, routeCount_eq, take_succ_op hop, List.countP_append]; simp

theorem exchanged_iff (n j : ℕ) (p : ExchangePort) (i : Bool) :
    exchanged n j p i = true ↔ ∃ d, Operation.exchange p i d ∈ (schedule n).take j := by
  rw [exchanged_eq, any_exP]

theorem portContents_succ_of {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op)
    (h1 : ∀ k i, exP (.address k) i op = false) (h2 : ∀ i, exP .bus i op = false)
    (x : Address n) (b : Bool) (D : Database n) :
    portContents n (j+1) x b D = portContents n j x b D := by
  funext pc
  unfold portContents
  simp only [exchanged_succ hop]
  split_ifs <;> simp_all

theorem switchContents_succ_of {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op)
    (h1 : ∀ d r i, exP (.switch d r) i op = false) (h2 : ∀ d, rtP d op = false) (x : Address n) :
    switchContents n (j+1) x = switchContents n j x := by
  funext w
  rcases w with ⟨d, v, r, c⟩
  unfold switchContents
  simp only [exchanged_succ hop, routeCount_succ hop, h1, h2]
  simp

theorem carrier_step {n j : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (s s' : Fin 3) (k : Fin (length n + 1)) (v : Fin (layerDepth n k) → Bool) (c : Fin 3)
    (i1 : Decidable ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n (j+1) (bits n x) s'))
    (i2 : Decidable ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n j (bits n x) s)) :
    (@ite _ ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n (j+1) (bits n x) s') i1 true
     (@ite _ ((Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)) : Qubit n) = carrierQ n j (bits n x) s) i2 false
     (V n j x b D s (Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩)))))) =
    V n (j+1) x b D s' (Sum.inr (Sum.inl (Sum.inl ⟨k, (v, c)⟩))) := by
  simp only [carrier_eq_iff (show j+1 ≤ length n by omega), carrier_eq_iff (show j ≤ length n by omega)]
  simp only [V]
  by_cases h1 : k.val = j + 1
  · by_cases h2 : v = (fun i => bits n x i.val) ∧ c = s'
    · simp [h1, h2]
    · simp only [h1, true_and, if_neg h2]
      rw [if_neg (by omega)]
      simp [h2]
  · simp only [h1, false_and, ↓reduceIte, decide_false]
    by_cases h3 : k.val = j
    · by_cases h4 : v = (fun i => bits n x i.val) ∧ c = s
      · simp [h3, h4]
      · simp [h3, h4]
    · simp [h3]

theorem not_exchanged {n j : ℕ} {p : ExchangePort} {i : Bool}
    (h : ∀ e, Operation.exchange p i e ∉ (schedule n).take j) : exchanged n j p i = false := by
  rw [Bool.eq_false_iff]; intro h'; rw [exchanged_iff] at h'; obtain ⟨e, he⟩ := h'; exact h e he

theorem yes_exchanged {n j : ℕ} {p : ExchangePort} {i : Bool}
    (h : ∃ e, Operation.exchange p i e ∈ (schedule n).take j) : exchanged n j p i = true := by
  rw [exchanged_iff]; exact h

theorem step_addr_in (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.address k) true d))
    (hk : k < n) (h1 : ∀ e, Operation.exchange (.address k) true e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.address k) false e ∉ (schedule n).take j) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D (bitFlavor (bits n x k)) := by
  unfold advance
  simp only [hop, if_true, exchangeQ, Bool.not_true]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff hk.le]
    have e1 := not_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = k
    · subst hk'
      simp [e1, e2, hk, exP]
      rcases Bool.eq_false_or_eq_true (x ⟨k'.val, hk⟩) with h | h <;> cases c' <;> simp [bits, hk, h]
    · have hx : ∀ i, exP (if k'.val < n then ExchangePort.address k'.val else .bus) i
          (.exchange (.address k) true d) = false := by
        intro i; split_ifs <;> simp [exP]; omega
      simp only [hx, Bool.or_false]
      simp [hk', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_addr_out (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.address k) false d))
    (hk : k < n) (h1 : ∃ e, Operation.exchange (.address k) true e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.address k) false e ∉ (schedule n).take j)
    (hs : s = bitFlavor (bits n x k)) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D 0 := by
  unfold advance
  simp only [hop, if_false, exchangeQ, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff hk.le]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = k
    · subst hk'
      simp [e1, e2, hk, exP, hs, bitFlavor_beq_two]
      rcases Bool.eq_false_or_eq_true (x ⟨k'.val, hk⟩) with h | h <;> cases c' <;> simp [bits, hk, h]
    · have hx : ∀ i, exP (if k'.val < n then ExchangePort.address k'.val else .bus) i
          (.exchange (.address k) false d) = false := by
        intro i; split_ifs <;> simp [exP]; omega
      simp only [hx, Bool.or_false]
      simp [hk', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_bus_in (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange .bus true d))
    (h1 : ∀ e, Operation.exchange .bus true e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange .bus false e ∉ (schedule n).take j) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D (bitFlavor b) := by
  unfold advance
  simp only [hop, if_true, exchangeQ, Bool.not_true]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff (le_refl n)]
    have e1 := not_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = n
    · have hk'' : ¬ k'.val < n := by omega
      simp [e1, e2, hk', exP]
    · have hk'' : k'.val < n := by omega
      simp [hk', hk'', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_bus_out (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (d : ℕ)
    (hop : (schedule n)[j]? = some (.exchange .bus false d))
    (h1 : ∃ e, Operation.exchange .bus true e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange .bus false e ∉ (schedule n).take j)
    (hs : s = bitFlavor (xor b (D x))) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D 0 := by
  unfold advance
  simp only [hop, if_false, exchangeQ, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, portQ_eq_iff (le_refl n)]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    simp only [V]
    unfold portContents
    simp only [exchanged_succ hop]
    by_cases hk' : k'.val = n
    · have hk'' : ¬ k'.val < n := by omega
      simp [e1, e2, hk', exP, hs, bitFlavor_beq_two]
      cases c' <;> cases (xor b (D x)) <;> simp
    · have hk'' : k'.val < n := by omega
      simp [hk', hk'', exP]
  · simp only [inr_ne_portQ, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, inr_ne_portQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, inr_ne_portQ, if_false, V]

theorem step_sw_out (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.switch k 0) false k))
    (hk : k < n) (h1 : ∀ e, Operation.exchange (.switch k 0) false e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j k = 0)
    (hs : s = bitFlavor (bits n x k)) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D 0 := by
  unfold advance
  simp only [hop, exchangeQ, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
    switchQ_some hk 0 (Nat.zero_le _)]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    simp only [Sum.inl.injEq, reduceCtorEq, if_false]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rcases w with ⟨d', v, r', c'⟩
    simp only [switch_eq_iff hk 0 (Nat.zero_le _)]
    have e1 := not_exchanged h1
    unfold switchContents
    simp only [exchanged_succ hop, routeCount_succ hop]
    by_cases hd : d'.val = k
    · have e3 : d' = ⟨k, hk⟩ := Fin.ext hd
      subst e3
      simp [e1, not_exchanged h2, exP, hrc, hs, bitFlavor_beq_two]
      rcases Bool.eq_false_or_eq_true (bits n x k) with h | h <;> cases c' <;> simp [h]
    · have hd' : ¬ k = d'.val := fun h => hd h.symm
      simp [hd, hd', exP]
  · simp only [mem_ne_carrierQ, Sum.inr.injEq, reduceCtorEq, if_false, V]

theorem step_sw_in (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (k : ℕ)
    (hop : (schedule n)[j]? = some (.exchange (.switch k (visits n k)) true k))
    (hk : k < n) (h1 : ∃ e, Operation.exchange (.switch k 0) false e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j k = visits n k) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D (bitFlavor (bits n x k)) := by
  unfold advance
  simp only [hop, exchangeQ, Bool.not_true, ↓reduceIte, switchQ_some hk (visits n k) le_rfl]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    simp only [reduceCtorEq, if_false]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rcases w with ⟨d', v, r', c'⟩
    simp only [switch_eq_iff hk (visits n k) le_rfl]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    unfold switchContents
    simp only [exchanged_succ hop, routeCount_succ hop]
    by_cases hd : d'.val = k
    · have e3 : d' = ⟨k, hk⟩ := Fin.ext hd
      subst e3
      simp [e1, e2, exP, hrc]
      by_cases hv : v = fun i => bits n x i.val
      · rcases Bool.eq_false_or_eq_true (bits n x k) with hb | hb <;> cases c' <;>
          by_cases hr : r'.val = visits n k <;> simp_all
      · simp [hv]
    · have hd' : ¬ k = d'.val := fun h => hd h.symm
      simp [hd, hd', exP]
  · simp only [mem_ne_carrierQ, Sum.inr.injEq, reduceCtorEq, if_false, V]

theorem step_route (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3) (dd : ℕ) (dn bt : Bool)
    (hop : (schedule n)[j]? = some (.route dd dn bt))
    (hd : dd < n) (h1 : ∃ e, Operation.exchange (.switch dd 0) false e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch dd (visits n dd)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j dd < visits n dd) :
    (advance n j x b D (s, V n j x b D s)).2 = V n (j+1) x b D s := by
  unfold advance
  simp only [hop, switchQ_some hd (routeCount n j dd) hrc.le, switchQ_some hd (routeCount n j dd + 1) hrc]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    simp only [reduceCtorEq, if_false]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, if_false]
    exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rcases w with ⟨d', v, r', c'⟩
    simp only [switch_eq_iff hd (routeCount n j dd) hrc.le, switch_eq_iff hd (routeCount n j dd + 1) hrc]
    have e1 := yes_exchanged h1
    have e2 := not_exchanged h2
    unfold switchContents
    simp only [exchanged_succ hop, routeCount_succ hop]
    by_cases hd2 : d'.val = dd
    · have e3 : d' = ⟨dd, hd⟩ := Fin.ext hd2
      subst e3
      simp [e1, e2, exP]
      by_cases hv : v = fun i => bits n x i.val
      · rcases Bool.eq_false_or_eq_true (bits n x dd) with hb | hb <;> cases c' <;>
          by_cases hr : r'.val = routeCount n j dd + 1 <;>
          by_cases hr' : r'.val = routeCount n j dd <;> simp_all <;> omega
      · simp [hv]
    · have hd' : ¬ dd = d'.val := fun h => hd2 h.symm
      simp [hd2, hd', exP]
  · simp only [mem_ne_carrierQ, Sum.inr.injEq, reduceCtorEq, if_false, V]

theorem step_read (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) (s : Fin 3)
    (hop : (schedule n)[j]? = some .read) :
    (advance n j x b D (s, V n j x b D s)).2 =
      V n (j+1) x b D (bitFlavor (xor (s == 2) (D x))) := by
  unfold advance
  simp only [hop]
  funext q
  simp only [Function.update_apply]
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [inl_ne_carrierQ, if_false, V]
    rw [portContents_succ_of hop (by simp [exP]) (by simp [exP])]
  · exact carrier_step hj x b D s _ kk v c _ _
  · simp only [sw_ne_carrierQ, if_false, V]
    rw [switchContents_succ_of hop (by simp [exP]) (by simp [rtP])]
  · simp only [mem_ne_carrierQ, if_false, V]

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histMainDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histMainDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem step (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ) (hj : j < length n)
    (op : Operation) (hop : (schedule n)[j]? = some op)
    (hok : OK n x b D ((schedule n).take j) op) :
    advance n j x b D (flavL n x b D ((schedule n).take j), V n j x b D (flavL n x b D ((schedule n).take j))) =
      (fStep n x b D (flavL n x b D ((schedule n).take j)) op,
       V n (j+1) x b D (fStep n x b D (flavL n x b D ((schedule n).take j)) op)) := by
  refine Prod.ext (advance_fst n j x b D _ op hop) ?_
  simp only
  rcases op with ⟨(k | _ | ⟨k, r⟩), (_ | _), d⟩ | ⟨dd, dn, bt⟩ | _
  · obtain ⟨hk, h1, h2, hfl, -⟩ := hok
    exact step_addr_out n x b D j hj _ k d hop hk h1 h2 hfl
  · obtain ⟨hk, h1, h2, -, -⟩ := hok
    exact step_addr_in n x b D j hj _ k d hop hk h1 h2
  · obtain ⟨h1, h2, hfl, -⟩ := hok
    exact step_bus_out n x b D j hj _ d hop h1 h2 hfl
  · obtain ⟨h1, h2, -, -⟩ := hok
    exact step_bus_in n x b D j hj _ d hop h1 h2
  · obtain ⟨hk, rfl, rfl, h1, h2, hrc, hfl, -⟩ := hok
    exact step_sw_out n x b D j hj _ _ hop hk h1 h2 hrc hfl
  · obtain ⟨hk, rfl, rfl, h1, h2, hrc, -, -⟩ := hok
    exact step_sw_in n x b D j hj _ _ hop hk h1 h2 hrc
  · obtain ⟨hd, h1, h2, hrc, -, -⟩ := hok
    exact step_route n x b D j hj _ dd dn bt hop hd h1 h2 hrc
  · exact step_read n x b D j hj _ hop

def histState (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) : Fin 3 × Basis n :=
  (List.range j).foldl (fun st k => advance n k x b D st) (0, endpoint n 0 x b D)

theorem historyConfig_eq (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    historyConfig n j x b D = (histState n j x b D).2 := rfl

theorem exchanged_zero (n : ℕ) (p : ExchangePort) (i : Bool) : exchanged n 0 p i = false := by
  simp [exchanged_eq]

theorem routeCount_zero (n d : ℕ) : routeCount n 0 d = 0 := by
  simp [routeCount_eq]

theorem layerDepth_zero (n : ℕ) : layerDepth n 0 = 0 := rfl

theorem endpoint_car (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (c : Carrier n) :
    endpoint n j x b D (Sum.inr (Sum.inl (Sum.inl c))) = true ↔
      (Sum.inr (Sum.inl (Sum.inl c)) : Qubit n) = carrierQ n j (fun _ => false) 0 := by
  unfold endpoint carrierQ
  show (c == _) = true ↔ _
  rw [beq_iff_eq]; simp

theorem endpoint_sw (n j : ℕ) (x : Address n) (b : Bool) (D : Database n) (w : Switch n) :
    endpoint n j x b D (Sum.inr (Sum.inl (Sum.inr w))) = false := by
  unfold endpoint carrierQ; rfl

theorem V_zero (n : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    V n 0 x b D 0 = endpoint n 0 x b D := by
  funext q
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [V]
    unfold portContents endpoint
    simp [exchanged_zero]
  · simp only [V]
    rw [Bool.eq_iff_iff, endpoint_car]
    simp only [decide_eq_true_eq, carrier_eq_iff (Nat.zero_le _)]
    rcases kk with ⟨kk, hkk⟩
    constructor
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_zero])
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_zero])
  · simp only [V]
    rw [endpoint_sw]
    rcases w with ⟨d, v, r, c⟩
    unfold switchContents
    simp [exchanged_zero]
  · rfl

theorem hist_state (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    ∀ j, j ≤ length n → histState n j x b D =
      (flavL n x b D ((schedule n).take j), V n j x b D (flavL n x b D ((schedule n).take j))) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [histState, List.range_zero, List.foldl_nil, List.take_zero]
    rw [show flavL n x b D [] = 0 from rfl, V_zero]
  | succ j ih =>
    intro hj
    have e : histState n (j+1) x b D = advance n j x b D (histState n j x b D) := by
      simp [histState, List.range_succ, List.foldl_append]
    rw [e, ih (by omega)]
    obtain ⟨op, hop, hok⟩ := ok_all n hn x b D j (by omega)
    rw [step n x b D j (by omega) op hop hok, take_succ_op hop, flavL_append]
    rfl

theorem take_length_sched (n : ℕ) : (schedule n).take (length n) = schedule n := by
  simp [length]

theorem layerDepth_eq_depL (n : ℕ) (j : ℕ) (hj : j ≤ length n) :
    layerDepth n j = depL n ((schedule n).take j) := by
  cases j with
  | zero => rfl
  | succ k =>
    obtain ⟨op, hop⟩ : ∃ op, (schedule n)[k]? = some op := by
      rw [List.getElem?_eq_getElem (by unfold length at hj; omega)]; exact ⟨_, rfl⟩
    rw [take_succ_op hop, depL_append_singleton]
    simp [layerDepth, hop]

theorem layerDepth_length (n : ℕ) : layerDepth n (length n) = 0 := by
  rw [layerDepth_eq_depL n _ le_rfl, take_length_sched, schedule_eq, depL_LU]

theorem flavL_sched (n : ℕ) (x : Address n) (b : Bool) (D : Database n) :
    flavL n x b D (schedule n) = 0 := by
  rw [schedule_eq, flavL_LU]

theorem V_final (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    V n (length n) x b D 0 = endpoint n (length n) x (xor b (D x)) D := by
  have hL : ∀ p i, exchanged n (length n) p i = (schedule n).any (exP p i) := by
    intro p i; rw [exchanged_eq, take_length_sched]
  funext q
  rcases q with ⟨k', c'⟩ | ((⟨kk, v, c⟩) | w) | a
  · simp only [V]
    unfold portContents endpoint
    have h1 : ∀ k, k < n → exchanged n (length n) (.address k) true = true := by
      intro k hk; rw [hL, any_exP, schedule_eq]; exact ⟨0, by simp [hk]⟩
    have h2 : ∀ k, k < n → exchanged n (length n) (.address k) false = true := by
      intro k hk; rw [hL, any_exP, schedule_eq]
      exact ⟨0, by simp [mem_LU_addr (le_refl n)]; omega⟩
    have h3 : exchanged n (length n) .bus false = true := by
      rw [hL, any_exP, schedule_eq]; exact ⟨0, by simp⟩
    by_cases hk : k'.val < n
    · simp [hk, h1 _ hk, h2 _ hk]
    · have hb1 : exchanged n (length n) .bus true = true := by
        rw [hL, any_exP, schedule_eq]; exact ⟨0, by simp⟩
      simp [hk, hb1, h3]
  · simp only [V]
    rw [Bool.eq_iff_iff, endpoint_car]
    simp only [decide_eq_true_eq, carrier_eq_iff (le_refl _)]
    rcases kk with ⟨kk, hkk⟩
    constructor
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_length])
    · rintro ⟨h1, -, h3⟩
      refine ⟨h1, ?_, h3⟩
      simp only at h1; subst h1
      funext i; exact absurd i.isLt (by simp [layerDepth_length])
  · simp only [V]
    rw [endpoint_sw]
    rcases w with ⟨d, v, r, c⟩
    unfold switchContents
    have h4 : exchanged n (length n) (.switch d (visits n d)) true = true := by
      rw [hL, any_exP, schedule_eq]
      exact ⟨d, by simp [mem_LU_sw (le_refl n)]⟩
    simp [h4]
  · rfl

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histFockDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histFockDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem ket_congr {a : Type} (i1 i2 : DecidableEq a) (u : a) : @ket a i1 u = @ket a i2 u := by
  congr; exact Subsingleton.elim _ _

theorem mulVec_ket {n : ℕ} (M : Op (Basis n)) (u : Basis n) :
    M *ᵥ ket u = fun w => M w u := by
  funext w
  simp [Matrix.mulVec, dotProduct, ket]

theorem ket_ne_zero {n : ℕ} (u : Basis n) : (ket u : Vector (Basis n)) ≠ 0 := by
  intro h
  have := congrFun h u
  simp [ket] at this

theorem ket_inj {n : ℕ} {u w : Basis n} : (ket u : Vector (Basis n)) = ket w ↔ u = w := by
  constructor
  · intro h
    have := congrFun h u
    by_contra hne
    simp [ket, hne] at this
  · rintro rfl; rfl

theorem raising_apply {n : ℕ} (q : Qubit n) (w u : Basis n) :
    raising q w u = if w = Function.update u q true ∧ u q = false then 1 else 0 := by
  unfold raising onQubit outer ket
  simp only [Function.eq_update_iff]
  by_cases h1 : ∀ r, r ≠ q → w r = u r
  · rw [if_pos h1]
    have e : ((w q = true ∧ ∀ x, x ≠ q → w x = u x) ∧ u q = false) ↔ (w q = true ∧ u q = false) :=
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h1⟩, h.2⟩⟩
    simp only [e]
    rcases Bool.eq_false_or_eq_true (w q) with hw | hw <;>
    rcases Bool.eq_false_or_eq_true (u q) with hu | hu <;> simp [hw, hu]
  · rw [if_neg h1]
    have : ¬ ((w q = true ∧ ∀ x, x ≠ q → w x = u x) ∧ u q = false) := by
      rintro ⟨⟨-, h⟩, -⟩; exact h1 h
    rw [if_neg this]

theorem update_flip_iff {n : ℕ} (q : Qubit n) (w u : Basis n) :
    (u = Function.update w q true ∧ w q = false) ↔ (w = Function.update u q false ∧ u q = true) := by
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨?_, by simp⟩
    funext r; by_cases hr : r = q
    · subst hr; simp [h]
    · simp [hr]
  · rintro ⟨rfl, h⟩
    refine ⟨?_, by simp⟩
    funext r; by_cases hr : r = q
    · subst hr; simp [h]
    · simp [hr]

theorem lowering_apply {n : ℕ} (q : Qubit n) (w u : Basis n) :
    lowering q w u = if w = Function.update u q false ∧ u q = true then 1 else 0 := by
  unfold lowering
  rw [Matrix.conjTranspose_apply, raising_apply]
  simp only [update_flip_iff]
  split_ifs <;> simp

theorem proj_apply {n : ℕ} {ib : DecidableEq Bool} (q : Qubit n) (c : Bool) (w u : Basis n) :
    onQubit q (outer (@ket Bool ib c) (@ket Bool ib c)) w u = if w = u ∧ u q = c then 1 else 0 := by
  unfold onQubit outer ket
  by_cases hwu : w = u
  · subst hwu; by_cases h3 : w q = c <;> simp [h3]
  · rw [if_neg (show ¬ (w = u ∧ u q = c) from fun h => hwu h.1)]
    by_cases h1 : ∀ r, r ≠ q → w r = u r
    · have hne : w q ≠ u q := by
        intro h; apply hwu; funext r
        by_cases hr : r = q
        · subst hr; exact h
        · exact h1 r hr
      rw [if_pos h1]
      by_cases h2 : w q = c
      · have h3 : u q ≠ c := fun h => hne (h2.trans h.symm)
        simp [h2, h3]
      · simp [h2]
    · rw [if_neg h1]

def flipq {n : ℕ} (q : Qubit n) (up : Bool) (u : Basis n) : Option (Basis n) :=
  if u q = !up then some (Function.update u q up) else none

def act {n : ℕ} : Option (Basis n) → Vector (Basis n)
  | none => 0
  | some w => ket w

theorem raising_act {n : ℕ} (q : Qubit n) (o : Option (Basis n)) :
    raising q *ᵥ act o = act (o.bind (flipq q true)) := by
  cases o with
  | none => simp [act]
  | some u =>
    simp only [act, Option.bind_some, flipq, Bool.not_true]
    rw [mulVec_ket]
    funext w
    rw [raising_apply]
    split_ifs with h1 h2 h2 <;> simp_all [act, ket]

theorem lowering_act {n : ℕ} (q : Qubit n) (o : Option (Basis n)) :
    lowering q *ᵥ act o = act (o.bind (flipq q false)) := by
  cases o with
  | none => simp [act]
  | some u =>
    simp only [act, Option.bind_some, flipq, Bool.not_false]
    rw [mulVec_ket]
    funext w
    rw [lowering_apply]
    split_ifs with h1 h2 h2 <;> simp_all [act, ket]

theorem proj_act {n : ℕ} {ib : DecidableEq Bool} (q : Qubit n) (c : Bool) (o : Option (Basis n)) :
    onQubit q (outer (@ket Bool ib c) (@ket Bool ib c)) *ᵥ act o =
      act (o.bind (fun u => if u q = c then some u else none)) := by
  cases o with
  | none => simp [act]
  | some u =>
    simp only [act, Option.bind_some]
    rw [mulVec_ket]
    funext w
    rw [proj_apply]
    split_ifs with h1 h2 h2 <;> simp_all [act, ket]

theorem proj_conjTranspose {n : ℕ} {ib : DecidableEq Bool} (q : Qubit n) (c : Bool) :
    (onQubit q (outer (@ket Bool ib c) (@ket Bool ib c)))ᴴ = onQubit q (outer (@ket Bool ib c) (@ket Bool ib c)) := by
  ext w u
  rw [Matrix.conjTranspose_apply, proj_apply, proj_apply]
  by_cases h : w = u
  · subst h; split_ifs <;> simp
  · rw [if_neg (fun h' => h h'.1.symm), if_neg (fun h' => h h'.1)]; simp

def fock {n : ℕ} : List (Qubit n × Bool) → Basis n → Option (Basis n)
  | [], u => some u
  | (q, up) :: qs, u => (fock qs u).bind (flipq q up)

def fockAdj {n : ℕ} : List (Qubit n × Bool) → Basis n → Option (Basis n)
  | [], u => some u
  | (q, up) :: qs, u => (flipq q (!up) u).bind (fockAdj qs)

theorem monomial_cons_true {n : ℕ} (q : Qubit n) (qs : List (Qubit n × Bool)) :
    (monomial ((q, true) :: qs)).operator = raising q * (monomial qs).operator := by
  simp [monomial]

theorem monomial_cons_false {n : ℕ} (q : Qubit n) (qs : List (Qubit n × Bool)) :
    (monomial ((q, false) :: qs)).operator = lowering q * (monomial qs).operator := by
  simp [monomial]

theorem monomial_nil {n : ℕ} : (monomial ([] : List (Qubit n × Bool))).operator = 1 := by
  simp [monomial]

theorem monomial_act {n : ℕ} (qs : List (Qubit n × Bool)) (o : Option (Basis n)) :
    (monomial qs).operator *ᵥ act o = act (o.bind (fock qs)) := by
  induction qs generalizing o with
  | nil => rw [monomial_nil, Matrix.one_mulVec]; cases o <;> rfl
  | cons a qs ih =>
    rcases a with ⟨q, up⟩
    cases up
    · rw [monomial_cons_false, ← Matrix.mulVec_mulVec, ih, lowering_act]
      cases o <;> rfl
    · rw [monomial_cons_true, ← Matrix.mulVec_mulVec, ih, raising_act]
      cases o <;> rfl

theorem monomial_adj_act {n : ℕ} (qs : List (Qubit n × Bool)) (o : Option (Basis n)) :
    (monomial qs).operatorᴴ *ᵥ act o = act (o.bind (fockAdj qs)) := by
  induction qs generalizing o with
  | nil => rw [monomial_nil, Matrix.conjTranspose_one, Matrix.one_mulVec]; cases o <;> rfl
  | cons a qs ih =>
    rcases a with ⟨q, up⟩
    cases up
    · rw [monomial_cons_false, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
      unfold lowering
      rw [Matrix.conjTranspose_conjTranspose, raising_act, ih]
      cases o <;> rfl
    · rw [monomial_cons_true, Matrix.conjTranspose_mul, ← Matrix.mulVec_mulVec]
      rw [show (raising q)ᴴ = lowering q from rfl, lowering_act, ih]
      cases o <;> rfl

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histTransDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histTransDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem exists_unique_index {α : Type} (l : List α) (p : α → Bool) (h : l.countP p = 1) :
    ∃ t : Fin l.length, p l[t] = true ∧ ∀ u : Fin l.length, u ≠ t → p l[u] = false := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.countP_cons] at h
    by_cases ha : p a = true
    · rw [if_pos ha] at h
      have h0 : l.countP p = 0 := by omega
      rw [List.countP_eq_zero] at h0
      refine ⟨⟨0, by simp⟩, by simpa using ha, ?_⟩
      intro u hu
      rcases u with ⟨u, hu'⟩
      cases u with
      | zero => exact absurd rfl hu
      | succ u =>
        have := h0 _ (List.getElem_mem (show u < l.length by simp at hu'; omega))
        simpa using this
    · rw [if_neg ha, Nat.add_zero] at h
      obtain ⟨t, ht, hu⟩ := ih h
      refine ⟨⟨t.val + 1, by simp⟩, by simpa using ht, ?_⟩
      intro u hu'
      rcases u with ⟨u, hu''⟩
      cases u with
      | zero => simpa using ha
      | succ u =>
        have := hu ⟨u, by simp at hu''; omega⟩ (fun h => hu' (by simp [Fin.ext_iff] at h ⊢; omega))
        simpa using this

theorem countP_univ_flatMap {ι α : Type} [Fintype ι] (G : ι → List α) (p : α → Bool) (i0 : ι)
    (h0 : (G i0).countP p = 1) (h1 : ∀ i, i ≠ i0 → ∀ T ∈ G i, p T = false) :
    ((Finset.univ : Finset ι).toList.flatMap G).countP p = 1 := by
  rw [List.countP_flatMap, Finset.sum_map_toList, Finset.sum_eq_single i0]
  · exact h0
  · intro i _ hi
    show (G i).countP p = 0
    rw [List.countP_eq_zero]; intro T hT; simp [h1 i hi T hT]
  · simp

theorem mem_univ_flatMap {ι α : Type} [Fintype ι] (G : ι → List α) (T : α) :
    T ∈ (Finset.univ : Finset ι).toList.flatMap G ↔ ∃ i, T ∈ G i := by
  simp

theorem V_carrierQ {n j k : ℕ} (hk : k ≤ length n) (x : Address n) (b : Bool) (D : Database n)
    (s : Fin 3) (p : ℕ → Bool) (c : Fin 3) :
    V n j x b D s (carrierQ n k p c) =
      decide (k = j ∧ (∀ i, i < layerDepth n k → p i = bits n x i) ∧ c = s) := by
  rw [carrierQ_eq hk]
  simp only [V]
  congr 1
  apply propext
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i hi => ?_, h3⟩
    have := congrFun h2 ⟨i, hi⟩
    simpa using this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    funext i; exact h2 i i.isLt

theorem carrierQ_congr {n k : ℕ} (hk : k ≤ length n) (p p' : ℕ → Bool) (c : Fin 3)
    (h : ∀ i, i < layerDepth n k → p i = p' i) : carrierQ n k p c = carrierQ n k p' c := by
  rw [carrierQ_eq hk, carrierQ_eq hk]
  congr 4
  exact Prod.ext (funext fun i => h i i.isLt) rfl

theorem carrierQ_ne_layer {n k k' : ℕ} (hk : k ≤ length n) (hk' : k' ≤ length n) (hne : k ≠ k')
    (p p' : ℕ → Bool) (c c' : Fin 3) : carrierQ n k p c ≠ carrierQ n k' p' c' := by
  intro h
  rw [carrierQ_eq hk'] at h
  have h2 := (carrier_eq_iff hk p c _ _ _).mp h.symm
  exact hne h2.1.symm

theorem carrierQ_eq_iff_same {n k : ℕ} (hk : k ≤ length n) (p p' : ℕ → Bool) (c c' : Fin 3) :
    carrierQ n k p c = carrierQ n k p' c' ↔ (∀ i, i < layerDepth n k → p i = p' i) ∧ c = c' := by
  constructor
  · intro h
    rw [carrierQ_eq hk] at h
    have h' := (carrier_eq_iff hk p' c' _ _ _).mp h
    refine ⟨fun i hi => ?_, h'.2.2⟩
    have := congrFun h'.2.1 ⟨i, hi⟩
    simpa using this
  · rintro ⟨h1, rfl⟩; exact carrierQ_congr hk p p' c h1

theorem prefix_iff {n d : ℕ} (hd : d ≤ n) (x : Address n) (v : Address d) :
    (∀ i, i < d → bits d v i = bits n x i) ↔ v = fun i => bits n x i.val := by
  constructor
  · intro h; funext i
    have := h i.val i.isLt
    simpa [bits] using this
  · rintro rfl i hi
    simp [bits, hi]

theorem fock3 {n : ℕ} (a b c : Qubit n) (ua ub uc : Bool) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u : Basis n) :
    fock [(a,ua),(b,ub),(c,uc)] u =
      if u c = !uc ∧ u b = !ub ∧ u a = !ua then
        some (Function.update (Function.update (Function.update u c uc) b ub) a ua) else none := by
  simp only [fock]
  unfold flipq
  by_cases h1 : u c = !uc
  · simp only [h1, if_true, Option.bind_some, Function.update_apply, if_neg hbc]
    by_cases h2 : u b = !ub
    · simp only [h2, if_true, Option.bind_some, Function.update_apply, if_neg hab, if_neg hac]
      by_cases h3 : u a = !ua <;> simp [h3, h1, h2]
    · simp [h2]
  · simp [h1]

theorem fockAdj3 {n : ℕ} (a b c : Qubit n) (ua ub uc : Bool) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (u : Basis n) :
    fockAdj [(a,ua),(b,ub),(c,uc)] u =
      if u a = ua ∧ u b = ub ∧ u c = uc then
        some (Function.update (Function.update (Function.update u a (!ua)) b (!ub)) c (!uc)) else none := by
  simp only [fockAdj]
  unfold flipq
  simp only [Bool.not_not]
  by_cases h1 : u a = ua
  · simp only [h1, if_true, Option.bind_some, Function.update_apply, if_neg hab.symm]
    by_cases h2 : u b = ub
    · simp only [h2, if_true, Option.bind_some, Function.update_apply, if_neg hbc.symm, if_neg hac.symm]
      by_cases h3 : u c = uc <;> simp [h3, h1, h2]
    · simp [h2, h1]
  · simp [h1]

theorem fock4 {n : ℕ} (a b c e : Qubit n) (ua ub uc ue : Bool) (hab : a ≠ b) (hac : a ≠ c)
    (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (u : Basis n) :
    fock [(a,ua),(b,ub),(c,uc),(e,ue)] u =
      if u e = !ue ∧ u c = !uc ∧ u b = !ub ∧ u a = !ua then
        some (Function.update (Function.update (Function.update (Function.update u e ue) c uc) b ub) a ua)
      else none := by
  simp only [fock]
  unfold flipq
  by_cases h0 : u e = !ue
  · simp only [h0, if_true, Option.bind_some, Function.update_apply, if_neg hce]
    by_cases h1 : u c = !uc
    · simp only [h1, if_true, Option.bind_some, Function.update_apply, if_neg hbc, if_neg hbe]
      by_cases h2 : u b = !ub
      · simp only [h2, if_true, Option.bind_some, Function.update_apply, if_neg hab, if_neg hac,
          if_neg hae]
        by_cases h3 : u a = !ua <;> simp [h3, h0, h1, h2]
      · simp [h2]
    · simp [h1]
  · simp [h0]

theorem fockAdj4 {n : ℕ} (a b c e : Qubit n) (ua ub uc ue : Bool) (hab : a ≠ b) (hac : a ≠ c)
    (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (u : Basis n) :
    fockAdj [(a,ua),(b,ub),(c,uc),(e,ue)] u =
      if u a = ua ∧ u b = ub ∧ u c = uc ∧ u e = ue then
        some (Function.update (Function.update (Function.update (Function.update u a (!ua)) b (!ub))
          c (!uc)) e (!ue))
      else none := by
  simp only [fockAdj]
  unfold flipq
  simp only [Bool.not_not]
  by_cases h1 : u a = ua
  · simp only [h1, if_true, Option.bind_some, Function.update_apply, if_neg hab.symm]
    by_cases h2 : u b = ub
    · simp only [h2, if_true, Option.bind_some, Function.update_apply, if_neg hbc.symm, if_neg hac.symm]
      by_cases h3 : u c = uc
      · simp only [h3, if_true, Option.bind_some, Function.update_apply, if_neg hce.symm,
          if_neg hbe.symm, if_neg hae.symm]
        by_cases h4 : u e = ue <;> simp [h4, h1, h2, h3]
      · simp [h3, h1, h2]
    · simp [h2, h1]
  · simp [h1]

theorem act_some {n : ℕ} (u : Basis n) : act (some u) = ket u := rfl

theorem bitFlavor_inj {c c' : Bool} : bitFlavor c = bitFlavor c' ↔ c = c' := by
  cases c <;> cases c' <;> simp [bitFlavor]

theorem bitFlavor_ne_zero (c : Bool) : bitFlavor c ≠ 0 := by
  cases c <;> simp [bitFlavor]

theorem bits_prefix {n d : ℕ} (hdn : d ≤ n) (x : Address n) :
    ∀ i, i < d → bits d (fun i => bits n x i.val) i = bits n x i := by
  intro i hi; simp [bits, hi]

theorem undo3 {n : ℕ} (a b c : Qubit n) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (u : Basis n)
    (x1 x2 x3 : Bool) :
    Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update u c x3) b x2) a x1) a (u a)) b (u b)) c (u c) = u := by
  funext r
  simp only [Function.update_apply]
  by_cases h1 : r = c
  · subst h1; simp
  · by_cases h2 : r = b
    · subst h2; simp [h1]
    · by_cases h3 : r = a
      · subst h3; simp [h1, h2]
      · simp [h1, h2, h3]

theorem anal_exin {n j d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hd : layerDepth n j = d) (hd1 : layerDepth n (j+1) = d) (hdn : d ≤ n)
    (qr : (ℕ → Bool) → Bool → Qubit n) (c0 : Bool)
    (hqr_car : ∀ p c k p' s, qr p c ≠ carrierQ n k p' s)
    (hqr_congr : ∀ p p' c, (∀ i, i < d → p i = p' i) → qr p c = qr p' c)
    (hu_q : ∀ c, V n j x b D 0 (qr (bits n x) c) = decide (c = c0))
    (hu'_q : ∀ c, V n (j+1) x b D (bitFlavor c0) (qr (bits n x) c) = false)
    (hres : Function.update (Function.update (Function.update (V n j x b D 0) (qr (bits n x) c0) false)
        (carrierQ n j (bits n x) 0) false) (carrierQ n (j+1) (bits n x) (bitFlavor c0)) true =
        V n (j+1) x b D (bitFlavor c0)) (v : Address d) (c : Bool) :
    (monomial [(carrierQ n (j+1) (bits d v) (bitFlavor c), true),
        (carrierQ n j (bits d v) 0, false), (qr (bits d v) c, false)]).operator *ᵥ ket (V n j x b D 0) =
        (if v = (fun i => bits n x i.val) ∧ c = c0 then ket (V n (j+1) x b D (bitFlavor c0)) else 0) ∧
    (monomial [(carrierQ n (j+1) (bits d v) (bitFlavor c), true),
        (carrierQ n j (bits d v) 0, false), (qr (bits d v) c, false)]).operatorᴴ *ᵥ
        ket (V n (j+1) x b D (bitFlavor c0)) =
        (if v = (fun i => bits n x i.val) ∧ c = c0 then ket (V n j x b D 0) else 0) := by
  have hC10 : carrierQ n (j+1) (bits d v) (bitFlavor c) ≠ carrierQ n j (bits d v) 0 :=
    carrierQ_ne_layer (by omega) (by omega) (by omega) _ _ _ _
  have hC1q : carrierQ n (j+1) (bits d v) (bitFlavor c) ≠ qr (bits d v) c :=
    fun h => hqr_car _ _ _ _ _ h.symm
  have hC0q : carrierQ n j (bits d v) 0 ≠ qr (bits d v) c := fun h => hqr_car _ _ _ _ _ h.symm
  have hpre : (∀ i, i < d → bits d v i = bits n x i) ↔ v = fun i => bits n x i.val := prefix_iff hdn x v
  constructor
  · rw [← act_some, monomial_act, Option.bind_some, fock3 _ _ _ _ _ _ hC10 hC1q hC0q,
      V_carrierQ (by omega), V_carrierQ (by omega)]
    simp only [hd, hd1]
    by_cases hv : v = fun i => bits n x i.val
    · have hq : qr (bits d v) c = qr (bits n x) c := hqr_congr _ _ _ (by rw [hv]; exact bits_prefix hdn x)
      have hpv : ∀ i, i < d → bits d v i = bits n x i := hpre.mpr hv
      rw [hq, hu_q]
      by_cases hc : c = c0
      · subst hc
        simp only [hv, true_and, decide_true, Bool.not_false, Bool.not_true, if_true]
        simp only [show (j + 1 = j) = False by simp, false_and, decide_false, and_true]
        rw [if_pos (by simpa [hv] using hpv)]
        rw [act_some, ket_inj, ← hres]
        rw [carrierQ_congr (show j+1 ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd1]; exact bits_prefix hdn x),
          carrierQ_congr (show j ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd]; exact bits_prefix hdn x)]
      · simp [hc, act]
    · have : ¬ (∀ i, i < d → bits d v i = bits n x i) := fun h => hv (hpre.mp h)
      simp [this, hv, act]
  · rw [← act_some, monomial_adj_act, Option.bind_some, fockAdj3 _ _ _ _ _ _ hC10 hC1q hC0q,
      V_carrierQ (by omega), V_carrierQ (by omega)]
    simp only [hd, hd1]
    by_cases hv : v = fun i => bits n x i.val
    · have hq : qr (bits d v) c = qr (bits n x) c := hqr_congr _ _ _ (by rw [hv]; exact bits_prefix hdn x)
      have hpv : ∀ i, i < d → bits d v i = bits n x i := hpre.mpr hv
      rw [hq, hu'_q]
      by_cases hc : c = c0
      · subst hc
        simp only [hv, true_and, if_true, decide_true]
        simp only [show (j = j + 1) = False by simp, false_and, decide_false, and_true]
        rw [if_pos (by simpa [hv] using hpv)]
        rw [act_some, ket_inj]
        rw [carrierQ_congr (show j+1 ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd1]; exact bits_prefix hdn x),
          carrierQ_congr (show j ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd]; exact bits_prefix hdn x)]
        have hc1' := carrierQ_ne_layer (n := n) (show j+1 ≤ length n by omega) (show j ≤ length n by omega)
          (by omega) (bits n x) (bits n x) (bitFlavor c) 0
        have hc1q' : carrierQ n (j+1) (bits n x) (bitFlavor c) ≠ qr (bits n x) c :=
          fun h => hqr_car _ _ _ _ _ h.symm
        have hc0q' : carrierQ n j (bits n x) 0 ≠ qr (bits n x) c := fun h => hqr_car _ _ _ _ _ h.symm
        rw [← hres]
        have e1 : V n j x b D 0 (carrierQ n (j+1) (bits n x) (bitFlavor c)) = false := by
          rw [V_carrierQ (by omega)]; simp
        have e2 : V n j x b D 0 (carrierQ n j (bits n x) 0) = true := by
          rw [V_carrierQ (by omega)]; simp
        have e3 : V n j x b D 0 (qr (bits n x) c) = true := by rw [hu_q]; simp
        simp only [Bool.not_true, Bool.not_false]
        conv_rhs => rw [← undo3 _ _ _ hc1' hc1q' hc0q' (V n j x b D 0) true false false]
        rw [e1, e2, e3]
      · simp [hc, act, bitFlavor_inj]
    · have : ¬ (∀ i, i < d → bits d v i = bits n x i) := fun h => hv (hpre.mp h)
      simp [this, hv, act]

theorem anal_exout {n j d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hd : layerDepth n j = d) (hd1 : layerDepth n (j+1) = d) (hdn : d ≤ n)
    (qr : (ℕ → Bool) → Bool → Qubit n) (c0 : Bool)
    (hqr_car : ∀ p c k p' s, qr p c ≠ carrierQ n k p' s)
    (hqr_congr : ∀ p p' c, (∀ i, i < d → p i = p' i) → qr p c = qr p' c)
    (hu_q : V n j x b D (bitFlavor c0) (qr (bits n x) c0) = false)
    (hu'_q : ∀ c, V n (j+1) x b D 0 (qr (bits n x) c) = decide (c = c0))
    (hres : Function.update (Function.update (Function.update (V n j x b D (bitFlavor c0))
        (qr (bits n x) c0) true) (carrierQ n j (bits n x) (bitFlavor c0)) false)
        (carrierQ n (j+1) (bits n x) 0) true = V n (j+1) x b D 0) (v : Address d) (c : Bool) :
    (monomial [(carrierQ n (j+1) (bits d v) 0, true),
        (carrierQ n j (bits d v) (bitFlavor c), false), (qr (bits d v) c, true)]).operator *ᵥ
        ket (V n j x b D (bitFlavor c0)) =
        (if v = (fun i => bits n x i.val) ∧ c = c0 then ket (V n (j+1) x b D 0) else 0) ∧
    (monomial [(carrierQ n (j+1) (bits d v) 0, true),
        (carrierQ n j (bits d v) (bitFlavor c), false), (qr (bits d v) c, true)]).operatorᴴ *ᵥ
        ket (V n (j+1) x b D 0) =
        (if v = (fun i => bits n x i.val) ∧ c = c0 then ket (V n j x b D (bitFlavor c0)) else 0) := by
  have hC10 : carrierQ n (j+1) (bits d v) 0 ≠ carrierQ n j (bits d v) (bitFlavor c) :=
    carrierQ_ne_layer (by omega) (by omega) (by omega) _ _ _ _
  have hC1q : carrierQ n (j+1) (bits d v) 0 ≠ qr (bits d v) c :=
    fun h => hqr_car _ _ _ _ _ h.symm
  have hC0q : carrierQ n j (bits d v) (bitFlavor c) ≠ qr (bits d v) c :=
    fun h => hqr_car _ _ _ _ _ h.symm
  have hpre : (∀ i, i < d → bits d v i = bits n x i) ↔ v = fun i => bits n x i.val := prefix_iff hdn x v
  constructor
  · rw [← act_some, monomial_act, Option.bind_some, fock3 _ _ _ _ _ _ hC10 hC1q hC0q,
      V_carrierQ (by omega), V_carrierQ (by omega)]
    simp only [hd, hd1]
    by_cases hv : v = fun i => bits n x i.val
    · have hq : qr (bits d v) c = qr (bits n x) c := hqr_congr _ _ _ (by rw [hv]; exact bits_prefix hdn x)
      have hpv : ∀ i, i < d → bits d v i = bits n x i := hpre.mpr hv
      rw [hq]
      by_cases hc : c = c0
      · subst hc
        rw [hu_q]
        simp only [hv, true_and, Bool.not_false, Bool.not_true, if_true]
        simp only [show (j + 1 = j) = False by simp, false_and, decide_false, and_true]
        rw [if_pos (by simpa [hv] using hpv)]
        rw [act_some, ket_inj, ← hres]
        rw [carrierQ_congr (show j+1 ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd1]; exact bits_prefix hdn x),
          carrierQ_congr (show j ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd]; exact bits_prefix hdn x)]
      · simp [hc, act, bitFlavor_inj]
    · have : ¬ (∀ i, i < d → bits d v i = bits n x i) := fun h => hv (hpre.mp h)
      simp [this, hv, act]
  · rw [← act_some, monomial_adj_act, Option.bind_some, fockAdj3 _ _ _ _ _ _ hC10 hC1q hC0q,
      V_carrierQ (by omega), V_carrierQ (by omega)]
    simp only [hd, hd1]
    by_cases hv : v = fun i => bits n x i.val
    · have hq : qr (bits d v) c = qr (bits n x) c := hqr_congr _ _ _ (by rw [hv]; exact bits_prefix hdn x)
      have hpv : ∀ i, i < d → bits d v i = bits n x i := hpre.mpr hv
      rw [hq, hu'_q]
      by_cases hc : c = c0
      · subst hc
        simp only [hv, true_and, if_true, decide_true]
        simp only [show (j = j + 1) = False by simp, false_and, decide_false, and_true]
        rw [if_pos (by simpa [hv] using hpv)]
        rw [act_some, ket_inj]
        rw [carrierQ_congr (show j+1 ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd1]; exact bits_prefix hdn x),
          carrierQ_congr (show j ≤ length n by omega) (bits d (fun i => bits n x i.val)) (bits n x) _
            (by rw [hd]; exact bits_prefix hdn x)]
        have hc1' := carrierQ_ne_layer (n := n) (show j+1 ≤ length n by omega) (show j ≤ length n by omega)
          (by omega) (bits n x) (bits n x) 0 (bitFlavor c)
        have hc1q' : carrierQ n (j+1) (bits n x) 0 ≠ qr (bits n x) c :=
          fun h => hqr_car _ _ _ _ _ h.symm
        have hc0q' : carrierQ n j (bits n x) (bitFlavor c) ≠ qr (bits n x) c :=
          fun h => hqr_car _ _ _ _ _ h.symm
        rw [← hres]
        have e1 : V n j x b D (bitFlavor c) (carrierQ n (j+1) (bits n x) 0) = false := by
          rw [V_carrierQ (by omega)]; simp
        have e2 : V n j x b D (bitFlavor c) (carrierQ n j (bits n x) (bitFlavor c)) = true := by
          rw [V_carrierQ (by omega)]; simp
        simp only [Bool.not_true, Bool.not_false]
        conv_rhs => rw [← undo3 _ _ _ hc1' hc1q' hc0q' (V n j x b D (bitFlavor c)) true false true]
        rw [e1, e2, hu_q]
      · simp [hc, act, bitFlavor_inj]
    · have : ¬ (∀ i, i < d → bits d v i = bits n x i) := fun h => hv (hpre.mp h)
      simp [this, hv, act]

theorem undo4 {n : ℕ} (a b c e : Qubit n) (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c)
    (hbe : b ≠ e) (hce : c ≠ e) (u : Basis n) (x1 x2 x3 x4 : Bool) :
    Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update u e x4) c x3) b x2) a x1)
        a (u a)) b (u b)) c (u c)) e (u e) = u := by
  funext r
  simp only [Function.update_apply]
  by_cases h1 : r = e
  · subst h1; simp
  · by_cases h2 : r = c
    · subst h2; simp [h1]
    · by_cases h3 : r = b
      · subst h3; simp [h1, h2]
      · by_cases h4 : r = a
        · subst h4; simp [h1, h2, h3]
        · simp [h1, h2, h3, h4]

theorem anal_route {n j d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (dn : Bool) (hdn : d < n) (s : Fin 3)
    (hd : layerDepth n j = if dn then d else d+1) (hd1 : layerDepth n (j+1) = if dn then d+1 else d)
    (oldQ newQ : (ℕ → Bool) → Bool → Qubit n)
    (hsw : ∀ p c k p' s', oldQ p c ≠ carrierQ n k p' s' ∧ newQ p c ≠ carrierQ n k p' s')
    (hon : ∀ p c, oldQ p c ≠ newQ p c)
    (hcongr : ∀ p p' c, (∀ i, i < d → p i = p' i) → oldQ p c = oldQ p' c ∧ newQ p c = newQ p' c)
    (hold : ∀ (v : Address d) c, V n j x b D s (oldQ (bits d v) c) =
      decide (v = (fun i => bits n x i.val) ∧ c = bits n x d))
    (hnew : ∀ (v : Address d) c, V n j x b D s (newQ (bits d v) c) = false)
    (hold' : ∀ (v : Address d) c, V n (j+1) x b D s (oldQ (bits d v) c) = false)
    (hnew' : ∀ (v : Address d) c, V n (j+1) x b D s (newQ (bits d v) c) =
      decide (v = (fun i => bits n x i.val) ∧ c = bits n x d))
    (hres : Function.update (Function.update (Function.update (Function.update (V n j x b D s)
        (newQ (bits n x) (bits n x d)) true) (oldQ (bits n x) (bits n x d)) false)
        (carrierQ n j (bits n x) s) false) (carrierQ n (j+1) (bits n x) s) true = V n (j+1) x b D s)
    (v : Address d) (c : Bool) (s'' : Fin 3) :
    let p := bits d v
    let child := fun i => if i = d then c else p i
    (monomial [(carrierQ n (j+1) (if dn then child else p) s'', true),
        (carrierQ n j (if dn then p else child) s'', false), (oldQ p c, false), (newQ p c, true)]).operator
        *ᵥ ket (V n j x b D s) =
        (if v = (fun i => bits n x i.val) ∧ c = bits n x d ∧ s'' = s then ket (V n (j+1) x b D s) else 0) ∧
    (monomial [(carrierQ n (j+1) (if dn then child else p) s'', true),
        (carrierQ n j (if dn then p else child) s'', false), (oldQ p c, false), (newQ p c, true)]).operatorᴴ
        *ᵥ ket (V n (j+1) x b D s) =
        (if v = (fun i => bits n x i.val) ∧ c = bits n x d ∧ s'' = s then ket (V n j x b D s) else 0) := by
  intro p child
  have hpre : (∀ i, i < d → bits d v i = bits n x i) ↔ v = fun i => bits n x i.val :=
    prefix_iff hdn.le x v
  have hC10 : carrierQ n (j+1) (if dn then child else p) s'' ≠ carrierQ n j (if dn then p else child) s'' :=
    carrierQ_ne_layer (by omega) (by omega) (by omega) _ _ _ _
  have h1o : carrierQ n (j+1) (if dn then child else p) s'' ≠ oldQ p c := fun h => (hsw _ _ _ _ _).1 h.symm
  have h1n : carrierQ n (j+1) (if dn then child else p) s'' ≠ newQ p c := fun h => (hsw _ _ _ _ _).2 h.symm
  have h0o : carrierQ n j (if dn then p else child) s'' ≠ oldQ p c := fun h => (hsw _ _ _ _ _).1 h.symm
  have h0n : carrierQ n j (if dn then p else child) s'' ≠ newQ p c := fun h => (hsw _ _ _ _ _).2 h.symm

  have hgood : v = (fun i => bits n x i.val) → c = bits n x d →
      (∀ i, i < layerDepth n j → (if dn then p else child) i = bits n x i) ∧
      (∀ i, i < layerDepth n (j+1) → (if dn then child else p) i = bits n x i) := by
    intro hv hc
    have hp : ∀ i, i < d → p i = bits n x i := hpre.mpr hv
    have hch : ∀ i, i < d + 1 → child i = bits n x i := by
      intro i hi; simp only [child]; split_ifs with h
      · rw [h, hc]
      · exact hp i (by omega)
    rw [hd, hd1]; cases dn
    · exact ⟨fun i hi => hch i (by simpa using hi), fun i hi => hp i (by simpa using hi)⟩
    · exact ⟨fun i hi => hp i (by simpa using hi), fun i hi => hch i (by simpa using hi)⟩
  have hbad1 : ¬ (v = (fun i => bits n x i.val) ∧ c = bits n x d) →
      ¬ ((∀ i, i < layerDepth n (j+1) → (if dn then child else p) i = bits n x i) ∧
         (v = (fun i => bits n x i.val) ∧ c = bits n x d)) := fun h h' => h h'.2
  constructor
  · rw [← act_some, monomial_act, Option.bind_some, fock4 _ _ _ _ _ _ _ _ hC10 h1o h1n h0o h0n (hon p c),
      V_carrierQ (by omega), V_carrierQ (by omega), hnew, hold]
    by_cases hg : v = (fun i => bits n x i.val) ∧ c = bits n x d
    · obtain ⟨hg0, hg1⟩ := hgood hg.1 hg.2
      by_cases hs : s'' = s
      · subst hs
        simp only [hg, and_self, decide_true, Bool.not_true, Bool.not_false, true_and, hg0,
          show (j + 1 = j) = False by simp, false_and, decide_false, and_true, if_true]
        rw [if_pos (by simpa using hg0)]
        rw [act_some, ket_inj, ← hres]
        obtain ⟨hv, hc⟩ := hg
        have hp : ∀ i, i < d → p i = bits n x i := hpre.mpr hv
        rw [carrierQ_congr (show j+1 ≤ length n by omega) _ (bits n x) _ hg1,
          carrierQ_congr (show j ≤ length n by omega) _ (bits n x) _ hg0,
          (hcongr p (bits n x) _ hp).1, (hcongr p (bits n x) _ hp).2]
      · simp [hg, hs, act]
    · have hdec : decide (v = (fun i => bits n x i.val) ∧ c = bits n x d) = false := by
        simp only [decide_eq_false_iff_not]; exact hg
      rw [hdec, if_neg (show ¬ (v = (fun i => bits n x i.val) ∧ c = bits n x d ∧ s'' = s) from
        fun h => hg ⟨h.1, h.2.1⟩)]
      simp [act]
  · rw [← act_some, monomial_adj_act, Option.bind_some,
      fockAdj4 _ _ _ _ _ _ _ _ hC10 h1o h1n h0o h0n (hon p c),
      V_carrierQ (by omega), V_carrierQ (by omega), hnew', hold']
    by_cases hg : v = (fun i => bits n x i.val) ∧ c = bits n x d
    · obtain ⟨hg0, hg1⟩ := hgood hg.1 hg.2
      by_cases hs : s'' = s
      · subst hs
        simp only [hg, and_self, decide_true, true_and, hg1,
          show (j = j + 1) = False by simp, false_and, decide_false, and_true, if_true]
        rw [if_pos (by simpa using hg1)]
        rw [act_some, ket_inj]
        obtain ⟨hv, hc⟩ := hg
        have hp : ∀ i, i < d → p i = bits n x i := hpre.mpr hv
        rw [carrierQ_congr (show j+1 ≤ length n by omega) _ (bits n x) _ hg1,
          carrierQ_congr (show j ≤ length n by omega) _ (bits n x) _ hg0,
          (hcongr p (bits n x) _ hp).1, (hcongr p (bits n x) _ hp).2]
        have hC10' := carrierQ_ne_layer (n := n) (show j+1 ≤ length n by omega) (show j ≤ length n by omega)
          (by omega) (bits n x) (bits n x) s'' s''
        have h1o' := fun h => (hsw (bits n x) (bits n x d) (j+1) (bits n x) s'').1 (Eq.symm h)
        have h1n' := fun h => (hsw (bits n x) (bits n x d) (j+1) (bits n x) s'').2 (Eq.symm h)
        have h0o' := fun h => (hsw (bits n x) (bits n x d) j (bits n x) s'').1 (Eq.symm h)
        have h0n' := fun h => (hsw (bits n x) (bits n x d) j (bits n x) s'').2 (Eq.symm h)
        rw [← hres]
        have e1 : V n j x b D s'' (carrierQ n (j+1) (bits n x) s'') = false := by
          rw [V_carrierQ (by omega)]; simp
        have e2 : V n j x b D s'' (carrierQ n j (bits n x) s'') = true := by
          rw [V_carrierQ (by omega)]; simp
        have e3 : V n j x b D s'' (oldQ (bits n x) (bits n x d)) = true := by
          have := hold (fun i => bits n x i.val) (bits n x d)
          rw [(hcongr _ _ _ (bits_prefix hdn.le x)).1] at this; simpa using this
        have e4 : V n j x b D s'' (newQ (bits n x) (bits n x d)) = false := by
          have := hnew (fun i => bits n x i.val) (bits n x d)
          rwa [(hcongr _ _ _ (bits_prefix hdn.le x)).2] at this
        simp only [Bool.not_true, Bool.not_false]
        conv_rhs => rw [← undo4 _ _ _ _ hC10' h1o' h1n' h0o' h0n' (hon _ _) (V n j x b D s'') true false false true]
        rw [e1, e2, e3, e4]
      · simp [hg, hs, act]
    · have hdec : decide (v = (fun i => bits n x i.val) ∧ c = bits n x d) = false := by
        simp only [decide_eq_false_iff_not]; exact hg
      rw [hdec, if_neg (show ¬ (v = (fun i => bits n x i.val) ∧ c = bits n x d ∧ s'' = s) from
        fun h => hg ⟨h.1, h.2.1⟩)]
      simp [act]

theorem prefix_iff_n {n : ℕ} (x x' : Address n) :
    (∀ i, i < n → bits n x' i = bits n x i) ↔ x' = x := by
  constructor
  · intro h; funext i; have := h i.val i.isLt; simpa [bits] using this
  · rintro rfl i _; rfl

theorem undo2 {n : ℕ} (a b : Qubit n) (hab : a ≠ b) (u : Basis n) (x1 x2 : Bool) :
    Function.update (Function.update (Function.update (Function.update u b x2) a x1) a (u a)) b (u b) = u := by
  funext r
  simp only [Function.update_apply]
  by_cases h1 : r = b
  · subst h1; simp
  · by_cases h2 : r = a
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem anal_read {n j : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hd : layerDepth n j = n) (hd1 : layerDepth n (j+1) = n)
    (hres : Function.update (Function.update (V n j x b D (bitFlavor b))
        (carrierQ n j (bits n x) (bitFlavor b)) false)
        (carrierQ n (j+1) (bits n x) (bitFlavor (xor b (D x)))) true = V n (j+1) x b D (bitFlavor (xor b (D x))))
    (x' : Address n) (c : Bool) :
    let A := raising (carrierQ n (j+1) (bits n x') (bitFlavor c)) * lowering (carrierQ n j (bits n x') (bitFlavor c)) *
          onQubit (memoryQ n x') (outer (@ket Bool instDecidableEqBool false) (@ket Bool instDecidableEqBool false)) +
        raising (carrierQ n (j+1) (bits n x') (bitFlavor (!c))) * lowering (carrierQ n j (bits n x') (bitFlavor c)) *
          onQubit (memoryQ n x') (outer (@ket Bool instDecidableEqBool true) (@ket Bool instDecidableEqBool true))
    A *ᵥ ket (V n j x b D (bitFlavor b)) =
        (if x' = x ∧ c = b then ket (V n (j+1) x b D (bitFlavor (xor b (D x)))) else 0) ∧
    Aᴴ *ᵥ ket (V n (j+1) x b D (bitFlavor (xor b (D x)))) =
        (if x' = x ∧ c = b then ket (V n j x b D (bitFlavor b)) else 0) := by
  intro A
  have hpre := prefix_iff_n x x'
  have hmC : ∀ k p s, memoryQ n x' ≠ carrierQ n k p s := fun k p s => mem_ne_carrierQ _ _ _
  have hC10 : ∀ c1 c2, carrierQ n (j+1) (bits n x') c1 ≠ carrierQ n j (bits n x') c2 :=
    fun c1 c2 => carrierQ_ne_layer (Nat.succ_le_of_lt hj) hj.le (Nat.succ_ne_self j) _ _ _ _
  have hmem : ∀ (w : Basis n), w = V n j x b D (bitFlavor b) ∨ w = V n (j+1) x b D (bitFlavor (xor b (D x))) →
      w (memoryQ n x') = D x' := by
    rintro w (rfl | rfl) <;> rfl
  have hVj : ∀ jj ss c', V n jj x b D ss (carrierQ n j (bits n x') c') = decide (j = jj ∧ x' = x ∧ c' = ss) := by
    intro jj ss c'
    rw [V_carrierQ hj.le]; simp only [hd, hpre]
  have hVj1 : ∀ jj ss c', V n jj x b D ss (carrierQ n (j+1) (bits n x') c') =
      decide (j + 1 = jj ∧ x' = x ∧ c' = ss) := by
    intro jj ss c'
    rw [V_carrierQ (Nat.succ_le_of_lt hj)]; simp only [hd1, hpre, Nat.succ_eq_add_one]
  have hC1C0 : ∀ c1 c2, carrierQ n j (bits n x') c2 ≠ carrierQ n (j+1) (bits n x') c1 :=
    fun c1 c2 h => hC10 c1 c2 h.symm
  constructor
  · simp only [A]
    rw [← act_some]
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, proj_act, Option.bind_some,
      lowering_act, raising_act]
    rw [hmem _ (Or.inl rfl)]
    by_cases hx : x' = x
    · subst hx
      by_cases hc : c = b
      · subst hc
        rcases Bool.eq_false_or_eq_true (D x') with hD | hD
        · simp only [hD, Bool.xor_false] at hres ⊢
          simp [flipq, hVj, hVj1, Function.update_apply, act]
          first
            | rw [show (c ^^ false) = c by cases c <;> rfl] at hres
            | rw [show (c ^^ true) = !c by cases c <;> rfl] at hres
          rw [hres]
        · simp only [hD, Bool.xor_true] at hres ⊢
          simp [flipq, hVj, hVj1, Function.update_apply, act]
          first
            | rw [show (c ^^ false) = c by cases c <;> rfl] at hres
            | rw [show (c ^^ true) = !c by cases c <;> rfl] at hres
          rw [hres]
      · rcases Bool.eq_false_or_eq_true (D x') with hD | hD <;>
          simp [hD, flipq, hVj, hc, bitFlavor_inj, act]
    · rcases Bool.eq_false_or_eq_true (D x') with hD | hD <;>
        simp [hD, flipq, hVj, hx, act]
  · simp only [A]
    rw [← act_some]
    have hMem : ∀ jj xx bb ss, V n jj xx bb D ss (memoryQ n x') = D x' := fun _ _ _ _ => rfl
    have hl : ∀ q : Qubit n, (lowering q)ᴴ = raising q := fun q => Matrix.conjTranspose_conjTranspose _
    have hr : ∀ q : Qubit n, (raising q)ᴴ = lowering q := fun q => rfl
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, proj_conjTranspose, hl, hr,
      Matrix.add_mulVec, ← Matrix.mulVec_mulVec, proj_act, Option.bind_some, lowering_act, raising_act]
    by_cases hx : x' = x
    · subst hx
      by_cases hc : c = b
      · subst hc
        have hU : Function.update (Function.update (V n (j+1) x' c D (bitFlavor (c ^^ D x')))
            (carrierQ n (j+1) (bits n x') (bitFlavor (c ^^ D x'))) false)
            (carrierQ n j (bits n x') (bitFlavor c)) true = V n j x' c D (bitFlavor c) := by
          rw [← hres]
          conv_rhs => rw [← undo2 _ _ (hC10 (bitFlavor (c ^^ D x')) (bitFlavor c)) (V n j x' c D (bitFlavor c)) true false]
          rw [hVj, hVj1]
          simp
        rcases Bool.eq_false_or_eq_true (D x') with hD | hD
        · rw [hD, show (c ^^ true) = !c by cases c <;> rfl] at hU
          simp only [hD, show (c ^^ true) = !c by cases c <;> rfl] at hres ⊢
          simp [flipq, hVj, hVj1, Function.update_apply, act, hmC, bitFlavor_inj, hD, hMem, hU]
        · rw [hD, show (c ^^ false) = c by cases c <;> rfl] at hU
          simp only [hD, show (c ^^ false) = c by cases c <;> rfl] at hres ⊢
          simp [flipq, hVj, hVj1, Function.update_apply, act, hmC, bitFlavor_inj, hD, hMem, hU]
      · have hcb : c = !b := by cases c <;> cases b <;> simp_all
        subst hcb
        rcases Bool.eq_false_or_eq_true (D x') with hD | hD <;>
          simp [hD, flipq, hVj, hVj1, bitFlavor_inj, act, Function.update_apply, hmC, hMem, hC1C0]
    · rcases Bool.eq_false_or_eq_true (D x') with hD | hD <;>
        simp [hD, flipq, hVj1, hx, act]

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histStepDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histStepDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

def Fam {n : ℕ} (l : List (Transition n)) (h h' : Vector (Basis n)) : Prop :=
  (∀ T ∈ l, (T.operator *ᵥ h = h' ∧ T.operatorᴴ *ᵥ h' = h) ∨
    (T.operator *ᵥ h = 0 ∧ T.operatorᴴ *ᵥ h' = 0)) ∧
  l.countP (fun T => decide (T.operator *ᵥ h ≠ 0)) = 1

theorem fam_unique {n : ℕ} (l : List (Transition n)) (h h' : Vector (Basis n)) (hh' : h' ≠ 0)
    (hF : Fam l h h') : ∃ t : Fin l.length, l[t].operator *ᵥ h = h' ∧ l[t].operatorᴴ *ᵥ h' = h ∧
      ∀ u : Fin l.length, u ≠ t → l[u].operator *ᵥ h = 0 ∧ l[u].operatorᴴ *ᵥ h' = 0 := by
  obtain ⟨hall, hc⟩ := hF
  obtain ⟨t, ht, hu⟩ := exists_unique_index l _ hc
  refine ⟨t, ?_, ?_, ?_⟩
  · rcases hall _ (List.getElem_mem t.isLt) with h1 | h1
    · exact h1.1
    · simp [h1.1] at ht
  · rcases hall _ (List.getElem_mem t.isLt) with h1 | h1
    · exact h1.2
    · simp [h1.1] at ht
  · intro u hut
    have := hu u hut
    rcases hall _ (List.getElem_mem u.isLt) with h1 | h1
    · simp [h1.1, hh'] at this
    · exact h1

theorem countP_flatMap_single {ι α : Type} (L : List ι) (hL : L.Nodup) (G : ι → List α) (p : α → Bool)
    (i0 : ι) (hi0 : i0 ∈ L) (h0 : (G i0).countP p = 1) (h1 : ∀ i, i ≠ i0 → ∀ T ∈ G i, p T = false) :
    (L.flatMap G).countP p = 1 := by
  induction L with
  | nil => simp at hi0
  | cons a L ih =>
    rw [List.flatMap_cons, List.countP_append]
    rw [List.nodup_cons] at hL
    by_cases ha : a = i0
    · subst ha
      rw [h0]
      have : (L.flatMap G).countP p = 0 := by
        rw [List.countP_eq_zero]
        intro T hT
        rw [List.mem_flatMap] at hT
        obtain ⟨i, hi, hT⟩ := hT
        simp [h1 i (fun h => hL.1 (h ▸ hi)) T hT]
      omega
    · have hi0' : i0 ∈ L := by
        rcases List.mem_cons.mp hi0 with h | h
        · exact absurd h.symm ha
        · exact h
      have : (G a).countP p = 0 := by
        rw [List.countP_eq_zero]; intro T hT; simp [h1 a ha T hT]
      rw [this, ih hL.2 hi0']

theorem countP_map_single {κ α : Type} (K : List κ) (hK : K.Nodup) (k0 : κ) (hk0 : k0 ∈ K) (f : κ → α)
    (p : α → Bool) (hp : ∀ k ∈ K, p (f k) = decide (k = k0)) : (K.map f).countP p = 1 := by
  rw [List.countP_map]
  have e : K.countP (p ∘ f) = K.countP (fun k => decide (k = k0)) :=
    List.countP_congr (fun k hk => by simp [hp k hk])
  rw [e]
  have := List.count_eq_one_of_mem hK hk0
  rw [List.count_eq_countP] at this
  rw [← this]
  apply List.countP_congr
  intro k _
  by_cases h : k = k0 <;> simp [h]

theorem nodes_nodup (d : ℕ) : (nodes d).Nodup := by
  unfold nodes; exact Finset.nodup_toList _

theorem mem_nodes {d : ℕ} (v : Address d) : v ∈ nodes d := by
  unfold nodes; exact Finset.mem_toList.mpr (Finset.mem_univ _)

theorem fam_of_formula {n d : ℕ} {κ : Type} (K : List κ) (hK : K.Nodup) (k0 : κ) (hk0 : k0 ∈ K)
    (v0 : Address d) (M : Address d → κ → Transition n) (h h' : Vector (Basis n)) (hh' : h' ≠ 0)
    (inst : ∀ v k, Decidable (v = v0 ∧ k = k0))
    (hM : ∀ v k, (M v k).operator *ᵥ h = (@ite _ (v = v0 ∧ k = k0) (inst v k) h' 0) ∧
      (M v k).operatorᴴ *ᵥ h' = (@ite _ (v = v0 ∧ k = k0) (inst v k) h 0)) :
    Fam ((nodes d).flatMap fun v => K.map (M v)) h h' := by
  constructor
  · intro T hT
    simp only [List.mem_flatMap, List.mem_map] at hT
    obtain ⟨v, -, k, -, rfl⟩ := hT
    obtain ⟨h1, h2⟩ := hM v k
    by_cases hc : v = v0 ∧ k = k0
    · left; rw [h1, h2, if_pos hc, if_pos hc]; exact ⟨rfl, rfl⟩
    · right; rw [h1, h2, if_neg hc, if_neg hc]; exact ⟨rfl, rfl⟩
  · apply countP_flatMap_single _ (nodes_nodup d) _ _ v0 (mem_nodes v0)
    · apply countP_map_single K hK k0 hk0
      intro k _
      rw [(hM v0 k).1]
      by_cases hk : k = k0 <;> simp [hk, hh']
    · intro v hv T hT
      simp only [List.mem_map] at hT
      obtain ⟨k, -, rfl⟩ := hT
      rw [(hM v k).1]; simp [hv]

theorem targetDepth_le {n : ℕ} {op : Operation} (h : op ∈ schedule n) : op.targetDepth n ≤ n := by
  rw [schedule_eq] at h
  simp only [List.mem_append, mem_LA, mem_LU] at h
  rcases h with (⟨k', hk', h⟩ | h) | ⟨t, ht, h⟩
  · rcases mem_load.mp h with rfl | ⟨d, hd, rfl⟩ | rfl | ⟨d, hd, rfl⟩ <;>
      simp [Operation.targetDepth] <;> omega
  · rcases mem_query.mp h with rfl | ⟨d, hd, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | rfl <;>
      simp [Operation.targetDepth] <;> omega
  · rcases mem_unload.mp h with ⟨d, hd, rfl⟩ | rfl | ⟨d, hd, rfl⟩ | rfl <;>
      simp [Operation.targetDepth] <;> omega

theorem layerDepth_le (n j : ℕ) : layerDepth n j ≤ n := by
  cases j with
  | zero => exact Nat.zero_le _
  | succ k =>
    simp only [layerDepth]
    rcases h : (schedule n)[k]? with _ | op
    · simp
    · simp only [Option.map_some, Option.getD_some]
      exact targetDepth_le (List.mem_of_getElem? h)

theorem layerDepth_succ {n j : ℕ} {op : Operation} (hop : (schedule n)[j]? = some op) :
    layerDepth n (j+1) = op.targetDepth n := by
  simp [layerDepth, hop]

theorem trans_addr_in {n j k d : ℕ} (hop : (schedule n)[j]? = some (.exchange (.address k) true d)) :
    transitions n j = (nodes d).flatMap fun v => [false, true].map fun c =>
      monomial [(carrierQ n (j+1) (bits d v) (bitFlavor c), true),
        (carrierQ n j (bits d v) 0, false), (portQ n k c, false)] := by
  simp [transitions, hop, exchangeQ]

theorem fam_addr_in {n j k d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hop : (schedule n)[j]? = some (.exchange (.address k) true d)) (hk : k < n)
    (h1 : ∀ e, Operation.exchange (.address k) true e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.address k) false e ∉ (schedule n).take j)
    (hdep : layerDepth n j = d) :
    Fam (transitions n j) (ket (V n j x b D 0)) (ket (V n (j+1) x b D (bitFlavor (bits n x k)))) := by
  rw [trans_addr_in hop]
  have hkm : k % (n+1) = k := Nat.mod_eq_of_lt (by omega)
  have e1 := not_exchanged h1
  have e2 := not_exchanged h2
  have hres := step_addr_in n x b D j hj 0 k d hop hk h1 h2
  apply fam_of_formula [false, true] (by simp) (bits n x k) (by cases bits n x k <;> simp)
    (fun i => bits n x i.val) _ _ _ (ket_ne_zero _) _
  intro v c
  refine anal_exin hj x b D hdep (by rw [layerDepth_succ hop]; rfl) (hdep ▸ layerDepth_le n j)
    (fun _ c => portQ n k c) (bits n x k) ?_ ?_ ?_ ?_ ?_ v c
  · intro p c k' p' s' h; exact inl_ne_carrierQ _ _ _ h
  · intro p p' c _; rfl
  · intro c
    simp only [portQ, V, portContents, hkm, hk, if_true, e1, e2]
    cases c <;> cases h : x ⟨k, hk⟩ <;> simp [bits, hk, h]
  · intro c
    simp only [portQ, V, portContents, hkm, hk, if_true, exchanged_succ hop, e1, e2]
    simp [exP]
  · rw [← hres]
    unfold advance
    simp only [hop, exchangeQ, if_true, Bool.not_true]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all

theorem portQ_ne_carrierQ {n k j : ℕ} (c : Bool) (p : ℕ → Bool) (s : Fin 3) :
    portQ n k c ≠ carrierQ n j p s := fun h => inl_ne_carrierQ _ _ _ h

theorem trans_addr_out {n j k d : ℕ} (hop : (schedule n)[j]? = some (.exchange (.address k) false d)) :
    transitions n j = (nodes d).flatMap fun v => [false, true].map fun c =>
      monomial [(carrierQ n (j+1) (bits d v) 0, true),
        (carrierQ n j (bits d v) (bitFlavor c), false), (portQ n k c, true)] := by
  simp [transitions, hop, exchangeQ]

theorem trans_bus_in {n j d : ℕ} (hop : (schedule n)[j]? = some (.exchange .bus true d)) :
    transitions n j = (nodes d).flatMap fun v => [false, true].map fun c =>
      monomial [(carrierQ n (j+1) (bits d v) (bitFlavor c), true),
        (carrierQ n j (bits d v) 0, false), (portQ n n c, false)] := by
  simp [transitions, hop, exchangeQ]

theorem trans_bus_out {n j d : ℕ} (hop : (schedule n)[j]? = some (.exchange .bus false d)) :
    transitions n j = (nodes d).flatMap fun v => [false, true].map fun c =>
      monomial [(carrierQ n (j+1) (bits d v) 0, true),
        (carrierQ n j (bits d v) (bitFlavor c), false), (portQ n n c, true)] := by
  simp [transitions, hop, exchangeQ]

theorem fam_addr_out {n j k d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hop : (schedule n)[j]? = some (.exchange (.address k) false d)) (hk : k < n)
    (h1 : ∃ e, Operation.exchange (.address k) true e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.address k) false e ∉ (schedule n).take j)
    (hdep : layerDepth n j = d) :
    Fam (transitions n j) (ket (V n j x b D (bitFlavor (bits n x k)))) (ket (V n (j+1) x b D 0)) := by
  rw [trans_addr_out hop]
  have hkm : k % (n+1) = k := Nat.mod_eq_of_lt (by omega)
  have e1 := yes_exchanged h1
  have e2 := not_exchanged h2
  have hres := step_addr_out n x b D j hj _ k d hop hk h1 h2 rfl
  apply fam_of_formula [false, true] (by simp) (bits n x k) (by cases bits n x k <;> simp)
    (fun i => bits n x i.val) _ _ _ (ket_ne_zero _) _
  intro v c
  refine anal_exout hj x b D hdep (by rw [layerDepth_succ hop]; rfl) (hdep ▸ layerDepth_le n j)
    (fun _ c => portQ n k c) (bits n x k) ?_ ?_ ?_ ?_ ?_ v c
  · intro p c k' p' s' h; exact inl_ne_carrierQ _ _ _ h
  · intro p p' c _; rfl
  · simp only [portQ, V, portContents, hkm, hk, if_true, e1, e2]
    simp
  · intro c
    simp only [portQ, V, portContents, hkm, hk, if_true, exchanged_succ hop, e1, e2]
    simp only [exP]
    cases c <;> cases h : x ⟨k, hk⟩ <;> simp [bits, hk, h]
  · rw [← hres]
    unfold advance
    simp only [hop, exchangeQ, if_false, Bool.not_false]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all [bitFlavor_beq_two, portQ_ne_carrierQ]

theorem fam_bus_in {n j d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hop : (schedule n)[j]? = some (.exchange .bus true d))
    (h1 : ∀ e, Operation.exchange .bus true e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange .bus false e ∉ (schedule n).take j)
    (hdep : layerDepth n j = d) :
    Fam (transitions n j) (ket (V n j x b D 0)) (ket (V n (j+1) x b D (bitFlavor b))) := by
  rw [trans_bus_in hop]
  have hkm : n % (n+1) = n := Nat.mod_eq_of_lt (by omega)
  have e1 := not_exchanged h1
  have e2 := not_exchanged h2
  have hres := step_bus_in n x b D j hj 0 d hop h1 h2
  apply fam_of_formula [false, true] (by simp) b (by cases b <;> simp)
    (fun i => bits n x i.val) _ _ _ (ket_ne_zero _) _
  intro v c
  refine anal_exin hj x b D hdep (by rw [layerDepth_succ hop]; rfl) (hdep ▸ layerDepth_le n j)
    (fun _ c => portQ n n c) b ?_ ?_ ?_ ?_ ?_ v c
  · intro p c k' p' s' h; exact inl_ne_carrierQ _ _ _ h
  · intro p p' c _; rfl
  · intro c
    simp only [portQ, V, portContents, hkm, lt_irrefl, if_false, e1, e2]
    cases c <;> cases b <;> simp
  · intro c
    simp only [portQ, V, portContents, hkm, lt_irrefl, if_false, exchanged_succ hop, e1, e2]
    simp [exP]
  · rw [← hres]
    unfold advance
    simp only [hop, exchangeQ, if_true, Bool.not_true]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all

theorem fam_bus_out {n j d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hop : (schedule n)[j]? = some (.exchange .bus false d))
    (h1 : ∃ e, Operation.exchange .bus true e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange .bus false e ∉ (schedule n).take j)
    (hdep : layerDepth n j = d) :
    Fam (transitions n j) (ket (V n j x b D (bitFlavor (xor b (D x))))) (ket (V n (j+1) x b D 0)) := by
  rw [trans_bus_out hop]
  have hkm : n % (n+1) = n := Nat.mod_eq_of_lt (by omega)
  have e1 := yes_exchanged h1
  have e2 := not_exchanged h2
  have hres := step_bus_out n x b D j hj _ d hop h1 h2 rfl
  apply fam_of_formula [false, true] (by simp) (xor b (D x)) (by cases xor b (D x) <;> simp)
    (fun i => bits n x i.val) _ _ _ (ket_ne_zero _) _
  intro v c
  refine anal_exout hj x b D hdep (by rw [layerDepth_succ hop]; rfl) (hdep ▸ layerDepth_le n j)
    (fun _ c => portQ n n c) (xor b (D x)) ?_ ?_ ?_ ?_ ?_ v c
  · intro p c k' p' s' h; exact inl_ne_carrierQ _ _ _ h
  · intro p p' c _; rfl
  · simp only [portQ, V, portContents, hkm, lt_irrefl, if_false, e1, e2]
    simp
  · intro c
    simp only [portQ, V, portContents, hkm, lt_irrefl, if_false, exchanged_succ hop, e1, e2]
    simp only [exP]
    cases c <;> cases xor b (D x) <;> simp
  · rw [← hres]
    unfold advance
    simp only [hop, exchangeQ, if_false, Bool.not_false]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all [bitFlavor_beq_two, portQ_ne_carrierQ]

def swq {n k : ℕ} (hk : k < n) (r : ℕ) (hr : r ≤ visits n k) (p : ℕ → Bool) (c : Bool) : Qubit n :=
  Sum.inr (Sum.inl (Sum.inr ⟨⟨k, hk⟩, (fun i => p i.val, ⟨r, Nat.lt_succ_of_le hr⟩, c)⟩))

theorem swq_congr {n k : ℕ} (hk : k < n) (r : ℕ) (hr : r ≤ visits n k) (p p' : ℕ → Bool) (c : Bool)
    (h : ∀ i, i < k → p i = p' i) : swq hk r hr p c = swq hk r hr p' c := by
  unfold swq
  have : (fun i : Fin k => p i.val) = (fun i => p' i.val) := funext fun i => h i i.isLt
  rw [this]

theorem trans_sw_out {n j k : ℕ} (hk : k < n) (hop : (schedule n)[j]? = some (.exchange (.switch k 0) false k)) :
    transitions n j = (nodes k).flatMap fun v => [false, true].map fun c =>
      monomial [(carrierQ n (j+1) (bits k v) 0, true),
        (carrierQ n j (bits k v) (bitFlavor c), false), (swq hk 0 (Nat.zero_le _) (bits k v) c, true)] := by
  simp [transitions, hop, exchangeQ, switchQ_some hk 0 (Nat.zero_le _), swq]

theorem trans_sw_in {n j k : ℕ} (hk : k < n)
    (hop : (schedule n)[j]? = some (.exchange (.switch k (visits n k)) true k)) :
    transitions n j = (nodes k).flatMap fun v => [false, true].map fun c =>
      monomial [(carrierQ n (j+1) (bits k v) (bitFlavor c), true),
        (carrierQ n j (bits k v) 0, false), (swq hk (visits n k) le_rfl (bits k v) c, false)] := by
  simp [transitions, hop, exchangeQ, switchQ_some hk (visits n k) le_rfl, swq]

theorem fam_sw_out {n j k : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hop : (schedule n)[j]? = some (.exchange (.switch k 0) false k)) (hk : k < n)
    (h1 : ∀ e, Operation.exchange (.switch k 0) false e ∉ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j k = 0) (hdep : layerDepth n j = k) :
    Fam (transitions n j) (ket (V n j x b D (bitFlavor (bits n x k)))) (ket (V n (j+1) x b D 0)) := by
  rw [trans_sw_out hk hop]
  have e1 := not_exchanged h1
  have e2 := not_exchanged h2
  have hres := step_sw_out n x b D j hj _ k hop hk h1 h2 hrc rfl
  apply fam_of_formula [false, true] (by simp) (bits n x k) (by cases bits n x k <;> simp)
    (fun i => bits n x i.val) _ _ _ (ket_ne_zero _) _
  intro v c
  refine anal_exout hj x b D hdep (by rw [layerDepth_succ hop]; rfl) hk.le
    (swq hk 0 (Nat.zero_le _)) (bits n x k) ?_ ?_ ?_ ?_ ?_ v c
  · intro p c k' p' s'; exact sw_ne_carrierQ _ _ _
  · intro p p' c h; exact swq_congr hk _ _ p p' c h
  · simp only [swq, V, switchContents, e1]
    simp
  · intro c
    simp only [swq, V, switchContents, exchanged_succ hop, routeCount_succ hop, e1, e2, hrc]
    simp only [exP, rtP]
    cases c <;> cases h : bits n x k <;> simp [h]
  · rw [← hres]
    unfold advance
    simp only [hop, exchangeQ, if_false, Bool.not_false, switchQ_some hk 0 (Nat.zero_le _)]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all [bitFlavor_beq_two, swq]

theorem fam_sw_in {n j k : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hop : (schedule n)[j]? = some (.exchange (.switch k (visits n k)) true k)) (hk : k < n)
    (h1 : ∃ e, Operation.exchange (.switch k 0) false e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch k (visits n k)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j k = visits n k) (hdep : layerDepth n j = k) :
    Fam (transitions n j) (ket (V n j x b D 0)) (ket (V n (j+1) x b D (bitFlavor (bits n x k)))) := by
  rw [trans_sw_in hk hop]
  have e1 := yes_exchanged h1
  have e2 := not_exchanged h2
  have hres := step_sw_in n x b D j hj 0 k hop hk h1 h2 hrc
  apply fam_of_formula [false, true] (by simp) (bits n x k) (by cases bits n x k <;> simp)
    (fun i => bits n x i.val) _ _ _ (ket_ne_zero _) _
  intro v c
  refine anal_exin hj x b D hdep (by rw [layerDepth_succ hop]; rfl) hk.le
    (swq hk (visits n k) le_rfl) (bits n x k) ?_ ?_ ?_ ?_ ?_ v c
  · intro p c k' p' s'; exact sw_ne_carrierQ _ _ _
  · intro p p' c h; exact swq_congr hk _ _ p p' c h
  · intro c
    simp only [swq, V, switchContents, e1, e2, hrc]
    cases c <;> cases h : bits n x k <;> simp [h]
  · intro c
    simp only [swq, V, switchContents, exchanged_succ hop, e1, e2]
    simp [exP]
  · rw [← hres]
    unfold advance
    simp only [hop, exchangeQ, if_true, Bool.not_true, switchQ_some hk (visits n k) le_rfl]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all [swq]

theorem fam_of_formula2 {n d : ℕ} (F : List (Fin 3)) (hF : F.Nodup) (c0 : Bool) (s0 : Fin 3) (hs0 : s0 ∈ F)
    (v0 : Address d) (M : Address d → Bool → Fin 3 → Transition n) (h h' : Vector (Basis n)) (hh' : h' ≠ 0)
    (inst : ∀ v c s, Decidable (v = v0 ∧ c = c0 ∧ s = s0))
    (hM : ∀ v c s, (M v c s).operator *ᵥ h = (@ite _ (v = v0 ∧ c = c0 ∧ s = s0) (inst v c s) h' 0) ∧
      (M v c s).operatorᴴ *ᵥ h' = (@ite _ (v = v0 ∧ c = c0 ∧ s = s0) (inst v c s) h 0)) :
    Fam ((nodes d).flatMap fun v => [false, true].flatMap fun c => F.map (M v c)) h h' := by
  constructor
  · intro T hT
    simp only [List.mem_flatMap, List.mem_map] at hT
    obtain ⟨v, -, c, -, s, -, rfl⟩ := hT
    obtain ⟨h1, h2⟩ := hM v c s
    by_cases hc : v = v0 ∧ c = c0 ∧ s = s0
    · left; rw [h1, h2, if_pos hc, if_pos hc]; exact ⟨rfl, rfl⟩
    · right; rw [h1, h2, if_neg hc, if_neg hc]; exact ⟨rfl, rfl⟩
  · apply countP_flatMap_single _ (nodes_nodup d) _ _ v0 (mem_nodes v0)
    · apply countP_flatMap_single [false, true] (by simp) _ _ c0 (by cases c0 <;> simp)
      · apply countP_map_single F hF s0 hs0
        intro s _
        rw [(hM v0 c0 s).1]
        by_cases hs : s = s0 <;> simp [hs, hh']
      · intro c hc T hT
        simp only [List.mem_map] at hT
        obtain ⟨s, -, rfl⟩ := hT
        rw [(hM v0 c s).1]; simp [hc]
    · intro v hv T hT
      simp only [List.mem_flatMap, List.mem_map] at hT
      obtain ⟨c, -, s, -, rfl⟩ := hT
      rw [(hM v c s).1]; simp [hv]

theorem trans_route {n j d : ℕ} (dn bt : Bool) (hd : d < n) (hr : routeCount n j d < visits n d)
    (hop : (schedule n)[j]? = some (.route d dn bt)) :
    transitions n j = (nodes d).flatMap fun v => [false, true].flatMap fun c => (flavors bt).map fun s =>
      monomial [(carrierQ n (j+1) (if dn then (fun i => if i = d then c else bits d v i) else bits d v) s, true),
        (carrierQ n j (if dn then bits d v else (fun i => if i = d then c else bits d v i)) s, false),
        (swq hd (routeCount n j d) hr.le (bits d v) c, false),
        (swq hd (routeCount n j d + 1) hr (bits d v) c, true)] := by
  simp only [transitions, hop, switchQ_some hd _ hr.le, switchQ_some hd _ (show routeCount n j d + 1 ≤ visits n d from hr)]
  simp [swq]

theorem trans_read {n j : ℕ} (hop : (schedule n)[j]? = some .read) :
    ∃ S : Address n → Bool → Finset (Qubit n), transitions n j = (nodes n).flatMap fun x' => [false, true].map fun c =>
      (⟨raising (carrierQ n (j+1) (bits n x') (bitFlavor c)) * lowering (carrierQ n j (bits n x') (bitFlavor c)) *
          onQubit (memoryQ n x') (outer (@ket Bool instDecidableEqBool false) (@ket Bool instDecidableEqBool false)) +
        raising (carrierQ n (j+1) (bits n x') (bitFlavor (!c))) * lowering (carrierQ n j (bits n x') (bitFlavor c)) *
          onQubit (memoryQ n x') (outer (@ket Bool instDecidableEqBool true) (@ket Bool instDecidableEqBool true)),
        S x' c⟩ : Transition n) := by
  simp only [transitions, hop]
  exact ⟨_, rfl⟩

theorem fam_route {n j d : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (dn bt : Bool) (hop : (schedule n)[j]? = some (.route d dn bt)) (hd : d < n)
    (h1 : ∃ e, Operation.exchange (.switch d 0) false e ∈ (schedule n).take j)
    (h2 : ∀ e, Operation.exchange (.switch d (visits n d)) true e ∉ (schedule n).take j)
    (hrc : routeCount n j d < visits n d) (s : Fin 3) (hs : s ∈ flavors bt)
    (hdep : layerDepth n j = if dn then d else d+1) :
    Fam (transitions n j) (ket (V n j x b D s)) (ket (V n (j+1) x b D s)) := by
  rw [trans_route dn bt hd hrc hop]
  have e1 := yes_exchanged h1
  have e2 := not_exchanged h2
  have hres := step_route n x b D j hj s d dn bt hop hd h1 h2 hrc
  have hF : (flavors bt).Nodup := by cases bt <;> simp [flavors]
  apply fam_of_formula2 (flavors bt) hF (bits n x d) s hs (fun i => bits n x i.val) _ _ _ (ket_ne_zero _) _
  intro v c s''
  have hr1 : routeCount n (j+1) d = routeCount n j d + 1 := by
    rw [routeCount_succ hop]; simp [rtP]
  refine anal_route hj x b D dn hd s hdep (by rw [layerDepth_succ hop]; simp [Operation.targetDepth])
    (swq hd (routeCount n j d) hrc.le) (swq hd (routeCount n j d + 1) hrc) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ v c s''
  · intro p c k p' s'; exact ⟨sw_ne_carrierQ _ _ _, sw_ne_carrierQ _ _ _⟩
  · intro p c h; simp [swq] at h
  · intro p p' c h; exact ⟨swq_congr hd _ _ p p' c h, swq_congr hd _ _ p p' c h⟩
  · intro v c
    simp only [swq, V, switchContents, e1, e2]
    have : (fun i : Fin d => bits d v i.val) = v := funext fun i => by simp [bits]
    rw [this]
    by_cases hv : v = fun i => bits n x i.val <;> cases c <;> cases h : bits n x d <;> simp [hv, h]
  · intro v c
    simp only [swq, V, switchContents, e1, e2]
    simp
  · intro v c
    simp only [swq, V, switchContents, exchanged_succ hop, hr1]
    simp
  · intro v c
    simp only [swq, V, switchContents, exchanged_succ hop, hr1, e1, e2]
    have : (fun i : Fin d => bits d v i.val) = v := funext fun i => by simp [bits]
    rw [this]
    by_cases hv : v = fun i => bits n x i.val <;> cases c <;> cases h : bits n x d <;> simp [hv, h, exP]
  · rw [← hres]
    unfold advance
    simp only [hop, switchQ_some hd _ hrc.le, switchQ_some hd _ (show routeCount n j d + 1 ≤ visits n d from hrc)]
    funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all [swq]

theorem fam_read {n j : ℕ} (hj : j < length n) (x : Address n) (b : Bool) (D : Database n)
    (hop : (schedule n)[j]? = some .read) (hdep : layerDepth n j = n) :
    Fam (transitions n j) (ket (V n j x b D (bitFlavor b)))
      (ket (V n (j+1) x b D (bitFlavor (xor b (D x))))) := by
  obtain ⟨S, hS⟩ := trans_read hop
  rw [hS]
  have hres := step_read n x b D j hj (bitFlavor b) hop
  rw [bitFlavor_beq_two] at hres
  apply fam_of_formula [false, true] (by simp) b (by cases b <;> simp) x _ _ _ (ket_ne_zero _) _
  intro x' c
  refine anal_read hj x b D hdep (by rw [layerDepth_succ hop]; rfl) ?_ x' c
  rw [← hres]
  unfold advance
  simp only [hop, bitFlavor_beq_two]
  funext q
  simp only [Function.update_apply]
  split_ifs <;> simp_all

end HIST
end ScalablePassiveQRAM.Device

namespace ScalablePassiveQRAM.Device
namespace HIST

local instance histValidDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histValidDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

abbrev fl (n : ℕ) (x : Address n) (b : Bool) (D : Database n) (j : ℕ) : Fin 3 :=
  flavL n x b D ((schedule n).take j)

theorem fl_succ {n j : ℕ} (x : Address n) (b : Bool) (D : Database n) {op : Operation}
    (hop : (schedule n)[j]? = some op) : fl n x b D (j+1) = fStep n x b D (fl n x b D j) op := by
  simp only [fl]
  rw [take_succ_op hop, flavL_append]; rfl

theorem historyConfig_V (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) : historyConfig n j x b D = V n j x b D (fl n x b D j) := by
  rw [historyConfig_eq, hist_state n hn x b D j hj]

theorem history_V (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j ≤ length n) : history n j x b D = ket (V n j x b D (fl n x b D j)) := by
  unfold history
  rw [historyConfig_V n hn x b D j hj]
  try exact ket_congr _ _ _

theorem fam_all (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) (j : ℕ)
    (hj : j < length n) :
    Fam (transitions n j) (ket (V n j x b D (fl n x b D j))) (ket (V n (j+1) x b D (fl n x b D (j+1)))) := by
  obtain ⟨op, hop, hok⟩ := ok_all n hn x b D j hj
  rw [fl_succ x b D hop]
  have hdep : layerDepth n j = depL n ((schedule n).take j) := layerDepth_eq_depL n j hj.le
  rcases op with ⟨(k | _ | ⟨k, r⟩), (_ | _), d⟩ | ⟨dd, dn, bt⟩ | _
  · obtain ⟨hk, h1, h2, hfl, hd⟩ := hok
    simp only [fl] at hfl ⊢
    rw [hfl]
    exact fam_addr_out hj x b D hop hk h1 h2 (hdep.trans hd)
  · obtain ⟨hk, h1, h2, hfl, hd⟩ := hok
    simp only [fl] at hfl ⊢
    rw [hfl]
    exact fam_addr_in hj x b D hop hk h1 h2 (hdep.trans hd)
  · obtain ⟨h1, h2, hfl, hd⟩ := hok
    simp only [fl] at hfl ⊢
    rw [hfl]
    exact fam_bus_out hj x b D hop h1 h2 (hdep.trans hd)
  · obtain ⟨h1, h2, hfl, hd⟩ := hok
    simp only [fl] at hfl ⊢
    rw [hfl]
    exact fam_bus_in hj x b D hop h1 h2 (hdep.trans hd)
  · obtain ⟨hk, rfl, rfl, h1, h2, hrc, hfl, hd⟩ := hok
    simp only [fl] at hfl ⊢
    rw [hfl]
    exact fam_sw_out hj x b D hop hk h1 h2 hrc (hdep.trans hd)
  · obtain ⟨hk, rfl, rfl, h1, h2, hrc, hfl, hd⟩ := hok
    simp only [fl] at hfl ⊢
    rw [hfl]
    exact fam_sw_in hj x b D hop hk h1 h2 hrc (hdep.trans hd)
  · obtain ⟨hd, h1, h2, hrc, hfl, hdd⟩ := hok
    exact fam_route hj x b D dn bt hop hd h1 h2 hrc _ hfl (hdep.trans hdd)
  · obtain ⟨hfl, hd⟩ := hok
    simp only [fl] at hfl ⊢
    rw [hfl]
    show Fam _ _ (ket (V n (j+1) x b D (bitFlavor (xor (bitFlavor b == 2) (D x)))))
    rw [bitFlavor_beq_two]
    exact fam_read hj x b D hop (hdep.trans hd)

theorem valid (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    (∀ j, j ≤ length n →
      (∃ s : Fin 3, ∀ (k : Fin (length n+1)) (v : Address (layerDepth n k)) (c : Fin 3),
        historyConfig n j x b D (.inr (.inl (.inl ⟨k,v,c⟩))) =
          decide (k.val = j ∧ v = (fun i => bits n x i.val) ∧ c = s)) ∧
      (∀ q : Switch n, historyConfig n j x b D (.inr (.inl (.inr q))) = switchContents n j x q) ∧
      (∀ q : Ports n, historyConfig n j x b D (.inl q) = portContents n j x b D q) ∧
      (∀ a : Address n, historyConfig n j x b D (memoryQ n a) = D a)) ∧
    (∀ j, j < length n →
      (∀ c : Fin 3, historyConfig n j x b D (carrierQ n (j+1) (bits n x) c) = false) ∧
      (∀ d down bit, (schedule n)[j]? = some (.route d down bit) →
        ∀ c q, switchQ n d (routeCount n j d+1) (bits n x) c = some q →
          historyConfig n j x b D q = false) ∧
      ∃ t : Fin (transitions n j).length,
        ((transitions n j)[t]).operator *ᵥ history n j x b D = history n (j+1) x b D ∧
        ∀ u : Fin (transitions n j).length, u ≠ t →
          ((transitions n j)[u]).operator *ᵥ history n j x b D = 0) := by
  constructor
  · intro j hj
    rw [historyConfig_V n hn x b D j hj]
    exact ⟨⟨fl n x b D j, fun k v c => rfl⟩, fun q => rfl, fun q => rfl, fun a => rfl⟩
  · intro j hj
    refine ⟨fun c => ?_, fun d down bit hop c q hq => ?_, ?_⟩
    · rw [historyConfig_V n hn x b D j hj.le, V_carrierQ (Nat.succ_le_of_lt hj)]
      simp
    · obtain ⟨op, hop', hok⟩ := ok_all n hn x b D j hj
      rw [hop] at hop'
      cases hop'
      obtain ⟨hd, h1, h2, hrc, -, -⟩ := hok
      have hrc' : routeCount n j d < visits n d := hrc
      rw [switchQ_some hd _ hrc'] at hq
      cases hq
      rw [historyConfig_V n hn x b D j hj.le]
      simp [V, switchContents]
    · obtain ⟨t, h1, -, h3⟩ := fam_unique _ _ _ (ket_ne_zero _) (fam_all n hn x b D j hj)
      refine ⟨t, ?_, ?_⟩
      · rw [history_V n hn x b D j hj.le, history_V n hn x b D (j+1) hj]
        exact h1
      · intro u hu
        rw [history_V n hn x b D j hj.le]
        exact (h3 u hu).1

end HIST
end ScalablePassiveQRAM.Device

open ScalablePassiveQRAM.Device

local instance histSolVSDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance histSolVSDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem solution (n : ℕ) (hn : 1 ≤ n) (x : Address n) (b : Bool) (D : Database n) :
    (∀ j, j ≤ length n →
      (∃ s : Fin 3, ∀ (k : Fin (length n+1)) (v : Address (layerDepth n k)) (c : Fin 3),
        historyConfig n j x b D (.inr (.inl (.inl ⟨k,v,c⟩))) =
          decide (k.val = j ∧ v = (fun i => bits n x i.val) ∧ c = s)) ∧
      (∀ q : Switch n, historyConfig n j x b D (.inr (.inl (.inr q))) = switchContents n j x q) ∧
      (∀ q : Ports n, historyConfig n j x b D (.inl q) = portContents n j x b D q) ∧
      (∀ a : Address n, historyConfig n j x b D (memoryQ n a) = D a)) ∧
    (∀ j, j < length n →
      (∀ c : Fin 3, historyConfig n j x b D (carrierQ n (j+1) (bits n x) c) = false) ∧
      (∀ d down bit, (schedule n)[j]? = some (.route d down bit) →
        ∀ c q, switchQ n d (routeCount n j d+1) (bits n x) c = some q →
          historyConfig n j x b D q = false) ∧
      ∃ t : Fin (transitions n j).length,
        ((transitions n j)[t]).operator *ᵥ history n j x b D = history n (j+1) x b D ∧
        ∀ u : Fin (transitions n j).length, u ≠ t →
          ((transitions n j)[u]).operator *ᵥ history n j x b D = 0) :=
  HIST.valid n hn x b D
