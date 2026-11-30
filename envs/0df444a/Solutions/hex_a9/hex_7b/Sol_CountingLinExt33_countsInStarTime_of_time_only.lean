-- Prove2me | solution 1 for CountingLinExt33.countsInStarTime_of_time_only
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T11:49:16.982147+00:00
-- url     : https://prove2.me/submissions/e5be67d2-7830-41a2-a56d-662da3663a87

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

open CountingLinExt33.Main MinrankTW

section -- RAMFootprint


namespace CountingLinExt33.RAMFootprint

open MinrankTW

/-- A footprint bounds both the occupied addresses and the largest value at each address. -/
def Fits (s : Finset ℕ) (b : ℕ → ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ i, (mem i ≠ 0 → i ∈ s) ∧ mem i ≤ b i

def bits (s : Finset ℕ) (b : ℕ → ℕ) : ℕ :=
  ∑ i ∈ s, (logLen i + logLen (b i))

private def grow (s : Finset ℕ) (b : ℕ → ℕ) (a v : ℕ) : ℕ → ℕ :=
  Function.update b a (if a ∈ s then max (b a) v else v)

private theorem grow_old {s : Finset ℕ} {b mem : ℕ → ℕ} (h : Fits s b mem) (a v : ℕ) :
    Fits (insert a s) (grow s b a v) mem := by
  intro i
  refine ⟨fun hi => Finset.mem_insert_of_mem ((h i).1 hi), ?_⟩
  by_cases hai : i = a
  · subst i
    by_cases ha : a ∈ s
    · exact (h a).2.trans (by simp [grow, ha])
    · have hz : mem a = 0 := Classical.byContradiction fun hn => ha ((h a).1 hn)
      simp [grow, ha, hz]
  · simpa [grow, Function.update_of_ne hai] using (h i).2

private theorem grow_new {s : Finset ℕ} {b mem : ℕ → ℕ} (h : Fits s b mem) (a v : ℕ) :
    Fits (insert a s) (grow s b a v) (Function.update mem a v) := by
  intro i
  by_cases hai : i = a
  · subst i
    by_cases ha : a ∈ s <;> simp [grow, ha]
  · simpa [Function.update_of_ne hai] using grow_old h a v i

private theorem bits_grow (s : Finset ℕ) (b : ℕ → ℕ) (a v : ℕ) :
    bits (insert a s) (grow s b a v) ≤ bits s b + (logLen a + logLen v) := by
  classical
  have hsum (t : Finset ℕ) (hn : a ∉ t) :
      (∑ i ∈ t, (logLen i + logLen (grow s b a v i))) =
        ∑ i ∈ t, (logLen i + logLen (b i)) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := by
      intro he
      exact hn (he ▸ hi)
    simp [grow, Function.update_of_ne hia]
  by_cases h : a ∈ s
  · have hse : a ∉ s.erase a := Finset.notMem_erase a s
    have hb := Finset.sum_erase_add s (fun i => logLen i + logLen (b i)) h
    have hg := Finset.sum_erase_add s (fun i => logLen i + logLen (grow s b a v i)) h
    rw [hsum _ hse] at hg
    rw [show grow s b a v a = max (b a) v by simp [grow, h]] at hg
    unfold bits
    rw [Finset.insert_eq_of_mem h]
    rcases le_total v (b a) with hle | hle
    · rw [max_eq_left hle] at hg
      omega
    · rw [max_eq_right hle] at hg
      omega
  · unfold bits
    rw [Finset.sum_insert h, hsum _ h]
    simp [grow, h, Nat.add_comm]

/-- The only address and new value written by the current instruction, when it writes. -/
private def writtenCell (prog : List Instr) (c : Config) : Option (ℕ × ℕ) :=
  match prog[c.pc]? with
  | some (.const i v) => some (i, v)
  | some (.add i j k) => some (i, c.mem j + c.mem k)
  | some (.sub i j k) => some (i, c.mem j - c.mem k)
  | some (.half i j) => some (i, c.mem j / 2)
  | some (.load i j) => some (i, c.mem (c.mem j))
  | some (.store i j) => some (c.mem i, c.mem j)
  | _ => none

private theorem step_mem (prog : List Instr) (c : Config) :
    (step prog c).mem =
      match writtenCell prog c with
      | none => c.mem
      | some (a, v) => Function.update c.mem a v := by
  cases h : prog[c.pc]? with
  | none => simp [step, writtenCell, h]
  | some ins =>
    cases ins <;> simp [step, writtenCell, h]
    split <;> rfl

private theorem writtenCell_cost (prog : List Instr) (c : Config) (a v : ℕ)
    (h : writtenCell prog c = some (a, v)) :
    logLen a + logLen v ≤ stepCost prog c := by
  cases hw : prog[c.pc]? with
  | none => simp [writtenCell, hw] at h
  | some ins =>
    cases ins <;> simp [writtenCell, hw] at h
    all_goals
      rcases h with ⟨rfl, rfl⟩
      simp only [stepCost, hw]
      omega

theorem run_add (prog : List Instr) (c : Config) (t u : ℕ) :
    run prog c (t + u) = run prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run]
  | succ t ih => rw [Nat.succ_add, run, run, ih]

theorem runCost_add (prog : List Instr) (c : Config) (t u : ℕ) :
    runCost prog c (t + u) = runCost prog c t + runCost prog (run prog c t) u := by
  induction t generalizing c with
  | zero => simp [run, runCost]
  | succ t ih => rw [Nat.succ_add, runCost, ih, runCost, run, Nat.add_assoc]

private theorem run_halted {prog : List Instr} {c : Config} (h : IsHalted prog c) (t : ℕ) :
    run prog c t = c := by
  have hs : step prog c = c := by
    rcases h with h | h <;> simp [step, h]
  induction t with
  | zero => rfl
  | succ t ih => rw [run, hs, ih]

/-- Every prefix through step `t` fits one footprint. Its cost over the starting
footprint is at most the total logarithmic cost of that prefix. -/
theorem through_run {prog : List Instr} {c : Config} {s : Finset ℕ} {b : ℕ → ℕ}
    (h : Fits s b c.mem) (t : ℕ) :
    ∃ (s' : Finset ℕ) (b' : ℕ → ℕ),
      (∀ j ≤ t, Fits s' b' (run prog c j).mem) ∧
        bits s' b' ≤ bits s b + runCost prog c t := by
  induction t with
  | zero =>
    exact ⟨s, b, fun j hj => by simpa [Nat.eq_zero_of_le_zero hj, run] using h, by simp [runCost]⟩
  | succ t ih =>
    obtain ⟨s', b', hp, hb⟩ := ih
    have hs : run prog c (t + 1) = step prog (run prog c t) := by
      rw [run_add]
      rfl
    have hc : runCost prog c (t + 1) =
        runCost prog c t + stepCost prog (run prog c t) := by
      rw [runCost_add]
      simp [runCost]
    have hh := hp t le_rfl
    have hm := step_mem prog (run prog c t)
    cases hw : writtenCell prog (run prog c t) with
    | none =>
      refine ⟨s', b', ?_, by omega⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact hp j (by omega)
      · simpa [hs, hm, hw] using hh
    | some av =>
      obtain ⟨a, v⟩ := av
      have hcost := writtenCell_cost _ _ _ _ hw
      have hg := bits_grow s' b' a v
      refine ⟨insert a s', grow s' b' a v, ?_, by omega⟩
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hj | rfl
      · exact grow_old (hp j (by omega)) a v
      · rw [hs, hm, hw]
        exact grow_new hh a v

/-- When the run halts, a bound for all finite prefixes extends to all times.
Each new stored value was paid for by the instruction that wrote it. -/
theorem spaceWithin_of_haltsWithin {prog : List Instr} {mem : ℕ → ℕ} {T : ℕ}
    {Q : (ℕ → ℕ) → Prop} {s : Finset ℕ} {b : ℕ → ℕ}
    (initial : Fits s b mem) (h : HaltsWithin prog mem T Q) :
    SpaceWithin prog mem (bits s b + T) := by
  obtain ⟨k, hhalt, hcost, _⟩ := h
  obtain ⟨s', b', hf, hb⟩ := through_run (prog := prog) (c := ⟨0, mem⟩) initial k
  have hall (t : ℕ) : Fits s' b' (run prog ⟨0, mem⟩ t).mem := by
    by_cases ht : t ≤ k
    · exact hf t ht
    · have heq : t = k + (t - k) := by omega
      rw [heq, run_add, run_halted hhalt]
      exact hf k le_rfl
  exact ⟨s', b', fun t i => (hall t i).1, fun t i => (hall t i).2, by
    change bits s' b' ≤ bits s b + T
    omega⟩

/-- The explicit cost of loading the original input registers. -/
def inputBits (input : List ℕ) : ℕ :=
  bits (Finset.range input.length) (inputMem input)

theorem input_fits (input : List ℕ) :
    Fits (Finset.range input.length) (inputMem input) (inputMem input) := by
  intro i
  refine ⟨?_, le_rfl⟩
  intro h
  rw [Finset.mem_range]
  by_contra! hi
  apply h
  exact List.getD_eq_default _ _ hi

/-- The concrete input form used by the platform counting algorithms. -/
theorem spaceWithin_input_of_haltsWithin {prog : List Instr} {input : List ℕ} {T : ℕ}
    {Q : (ℕ → ℕ) → Prop} (h : HaltsWithin prog (inputMem input) T Q) :
    SpaceWithin prog (inputMem input) (inputBits input + T) :=
  spaceWithin_of_haltsWithin (input_fits input) h

#print axioms through_run
#print axioms spaceWithin_of_haltsWithin
#print axioms spaceWithin_input_of_haltsWithin

end CountingLinExt33.RAMFootprint

end

section -- RAMOrderBounds


namespace CountingLinExt33.RAMFootprint

open MinrankTW CountingLinExt33.Main

private theorem logLen_le_succ (v : ℕ) : logLen v ≤ v + 1 := by
  unfold logLen
  exact Nat.add_le_add_right (Nat.size_le.2 (Nat.lt_two_pow_self (n := v))) 1

theorem inputBits_le_of_bounded (input : List ℕ) (V : ℕ) (h : ∀ v ∈ input, v ≤ V) :
    inputBits input ≤ input.length * (input.length + V + 1) := by
  unfold inputBits bits
  calc
    _ ≤ ∑ i ∈ Finset.range input.length, (input.length + V + 1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hlen : i < input.length := Finset.mem_range.1 hi
      have hv : inputMem input i ≤ V := by
        have hm : inputMem input i ∈ input := by
          rw [inputMem, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
          exact List.getElem_mem hlen
        exact h _ hm
      have ha := logLen_le_succ i
      have hb := logLen_le_succ (inputMem input i)
      omega
    _ = _ := by simp

theorem encodeOrder_length {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length = n * n + 2 := by
  simp [encodeOrder, Nat.add_comm]
  omega

theorem encodeOrder_entries {n : ℕ} (a : OrderInput n) :
    ∀ v ∈ encodeOrder a, v ≤ n + 1 := by
  intro v hv
  simp only [encodeOrder, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map] at hv
  rcases hv with (rfl | rfl) | ⟨i, _, j, _, rfl⟩
  · omega
  · split <;> omega
  · split <;> omega

/-- Loading the two tags and n² edge bits costs at most an explicit polynomial.
This holds for both the transitive-comparability and directed-acyclic input tags. -/
theorem inputBits_encodeOrder_le {n : ℕ} (a : OrderInput n) :
    inputBits (encodeOrder a) ≤ (n * n + 2) * (n * n + n + 4) := by
  have h := inputBits_le_of_bounded _ _ (encodeOrder_entries a)
  rw [encodeOrder_length a] at h
  convert h using 1
  ring

/-- One can prove the platform's time and space predicate from a halting proof alone
provided the target bound pays for the input and the instructions. -/
theorem runsWithin_of_haltsWithin {prog : List Instr} {input : List ℕ}
    {t : ℕ} {T : ℝ} {Q : (ℕ → ℕ) → Prop}
    (h : HaltsWithin prog (inputMem input) t Q)
    (hbudget : ((inputBits input + t : ℕ) : ℝ) ≤ T) :
    RunsWithin prog input T Q := by
  have hbound := Nat.le_floor hbudget
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hh, hc, hq⟩ := h
    exact ⟨k, hh, by omega, hq⟩
  · obtain ⟨s, b, hs, hb, hc⟩ := spaceWithin_input_of_haltsWithin h
    exact ⟨s, b, hs, hb, hc.trans hbound⟩

/-- Counting algorithms may use the explicit input bound without reasoning about
per-register maxima separately. -/
theorem runsWithin_encodeOrder_of_haltsWithin {prog : List Instr} {n t : ℕ}
    {T : ℝ} {Q : (ℕ → ℕ) → Prop} (a : OrderInput n)
    (h : HaltsWithin prog (inputMem (encodeOrder a)) t Q)
    (hbudget : (((n * n + 2) * (n * n + n + 4) + t : ℕ) : ℝ) ≤ T) :
    RunsWithin prog (encodeOrder a) T Q :=
  runsWithin_of_haltsWithin h ((Nat.cast_le.2 (Nat.add_le_add_right (inputBits_encodeOrder_le a) t)).trans hbudget)

private def rewriteCell : List Instr :=
  [.const 2 8, .const 3 7, .store 2 3, .const 3 0, .store 2 3, .halt]

theorem rewriteCell_control :
    let c : Config := ⟨0, inputMem []⟩
    (run rewriteCell c 3).mem 8 = 7 ∧ (run rewriteCell c 5).mem 8 = 0 ∧
    (run rewriteCell c 6).mem 8 = 0 := by
  exact ⟨rfl, rfl, rfl⟩

#print axioms inputBits_encodeOrder_le
#print axioms runsWithin_encodeOrder_of_haltsWithin
#print axioms rewriteCell_control

end CountingLinExt33.RAMFootprint

end

section -- RAMCountingReduction


namespace CountingLinExt33.RAMFootprint

open MinrankTW CountingLinExt33.Main

private theorem orderBound_polynomial (n : ℕ) :
    (((n * n + 2) * (n * n + n + 4) : ℕ) : ℝ) ≤ polyBound 8 4 n := by
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, polyBound]
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have h₁ : (n : ℝ) * n + 2 ≤ 2 * ((n : ℝ) + 1) ^ 2 := by nlinarith
  have h₂ : (n : ℝ) * n + n + 4 ≤ 4 * ((n : ℝ) + 1) ^ 2 := by nlinarith
  calc
    _ ≤ 2 * ((n : ℝ) + 1) ^ 2 * (4 * ((n : ℝ) + 1) ^ 2) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring

/-- The time-alone version of the platform's deterministic counting predicate. -/
def CountsInStarTimeOnly (dom : (n : ℕ) → PartialOrder (Fin n) → Prop)
    (bound : (n : ℕ) → PartialOrder (Fin n) → ℝ) : Prop :=
  ∃ (prog : List Instr) (c d : ℕ),
    ∀ (n : ℕ) (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a → dom n P →
      HaltsWithin prog (inputMem (encodeOrder a)) ⌊polyBound c d n * bound n P⌋₊
        (fun mem => mem 0 = extensionCount P)

private theorem budget_add (n c d : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    polyBound 8 4 n + polyBound c d n * B ≤
      polyBound (c + 8) (max d 4) n * B := by
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hp : 1 ≤ (n : ℝ) + 1 := by linarith
  have h₁ := pow_le_pow_right₀ hp (le_max_right d 4)
  have h₂ := pow_le_pow_right₀ hp (le_max_left d 4)
  have h₃ : 8 * ((n : ℝ) + 1) ^ 4 ≤ (8 : ℝ) * ((n : ℝ) + 1) ^ (max d 4) * B := by
    exact (mul_le_mul_of_nonneg_left h₁ (by norm_num)).trans (le_mul_of_one_le_right (by positivity) hB)
  have h₄ : (c : ℝ) * ((n : ℝ) + 1) ^ d * B ≤ (c : ℝ) * ((n : ℝ) + 1) ^ (max d 4) * B :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by linarith)
  unfold polyBound
  push_cast
  linarith [h₃, h₄]

/-- Under a baseline exponential factor of at least one, the logarithmic-space
requirement follows from the time requirement with a larger polynomial factor. -/
theorem countsInStarTime_iff_timeOnly
    {dom : (n : ℕ) → PartialOrder (Fin n) → Prop}
    {bound : (n : ℕ) → PartialOrder (Fin n) → ℝ}
    (hb : ∀ n P, dom n P → 1 ≤ bound n P) :
    CountsInStarTime dom bound ↔ CountsInStarTimeOnly dom bound := by
  constructor
  · rintro ⟨prog, c, d, h⟩
    exact ⟨prog, c, d, fun n P a hv hd => (h n P a hv hd).1⟩
  · rintro ⟨prog, c, d, h⟩
    refine ⟨prog, c + 8, max d 4, fun n P a hv hd => ?_⟩
    refine runsWithin_encodeOrder_of_haltsWithin a (h n P a hv hd) ?_
    rw [Nat.cast_add]
    have hT : 0 ≤ polyBound c d n * bound n P :=
      mul_nonneg (by unfold polyBound; positivity) (by linarith [hb n P hd])
    exact (add_le_add (orderBound_polynomial n) (Nat.floor_le hT)).trans (budget_add _ _ _ _ (hb n P hd))

/-- Exact reduction of the open deadline-DP claim to existence of a time-bounded RAM
program computing the count on every valid encoding. -/
theorem deadline_dp_time_iff_timeOnly :
    CountsInStarTime (fun n P => 2 * (n - width P) < n)
      (fun n P => (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) ↔
    CountsInStarTimeOnly (fun n P => 2 * (n - width P) < n)
      (fun n P => (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) := by
  apply countsInStarTime_iff_timeOnly
  intro n P _
  apply one_le_mul_of_one_le_of_one_le
  · exact one_le_pow₀ (by norm_num)
  · exact_mod_cast Nat.choose_pos (Nat.sub_le n (width P))

#print axioms countsInStarTime_iff_timeOnly
#print axioms deadline_dp_time_iff_timeOnly

end CountingLinExt33.RAMFootprint

end

namespace CountingLinExt33

theorem _root_.solution
    (dom : (n : ℕ) → PartialOrder (Fin n) → Prop)
    (bound : (n : ℕ) → PartialOrder (Fin n) → ℝ)
    (baseline : ∀ n P, dom n P → 1 ≤ bound n P)
    (halting : ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (a : OrderInput n), ValidInput P a → dom n P →
        HaltsWithin prog (inputMem (encodeOrder a)) ⌊polyBound c d n * bound n P⌋₊
          (fun mem => mem 0 = extensionCount P)) :
    CountsInStarTime dom bound := (@RAMFootprint.countsInStarTime_iff_timeOnly dom bound baseline).2 halting

end CountingLinExt33
