-- Prove2me | solution 1 for XiaoAffineDiag.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:31:14.694528+00:00
-- url     : https://prove2.me/submissions/c07a330e-fdb6-41d7-b49f-2f9a722ace73

import Mathlib
import Definitions.hex_e2.hex_ea.Def_XiaoAffineDiag_PauliString
import Definitions.hex_a9.hex_64.Def_XiaoAffineDiag_adGroup
import Definitions.hex_7e.hex_91.Def_XiaoAffineDiag_noisyMat
import Definitions.hex_b6.hex_41.Def_XiaoAffineDiag_RAM
import Definitions.hex_49.hex_61.Def_XiaoAffineDiag_encodings
import Definitions.hex_5a.hex_f9.Def_XiaoAffineDiag_fOut

open Matrix

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.multiGoal false
set_option linter.style.setOption false

namespace XiaoAffineDiag
namespace T6

/-! ## Generic facts about the word RAM -/

theorem runSteps_succ' (O : Oracles) (P : Program) (c : Config) (t : ℕ) :
    runSteps O P c (t + 1) = (step O P c).bind (fun c' => runSteps O P c' t) := by
  induction t generalizing c with
  | zero => simp [runSteps]
  | succ t ih =>
    rw [runSteps, ih, PMF.bind_bind]
    rfl

theorem runSteps_add (O : Oracles) (P : Program) (c : Config) (t u : ℕ) :
    runSteps O P c (t + u) = (runSteps O P c t).bind (fun c' => runSteps O P c' u) := by
  induction u with
  | zero => simp [runSteps]
  | succ u ih =>
    rw [← add_assoc, runSteps, ih, PMF.bind_bind]
    rfl

theorem step_halted (O : Oracles) (P : Program) (c : Config) (h : IsHalted P c) :
    step O P c = PMF.pure c := by
  rcases h with h | h <;> simp [step, h]

theorem runSteps_halted (O : Oracles) (P : Program) (c : Config) (h : IsHalted P c) (t : ℕ) :
    runSteps O P c t = PMF.pure c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [runSteps, ih, PMF.pure_bind, step_halted O P c h]

/-- Deterministic reachability: after `t` steps the run is at `c'` with certainty, and every step
cost at least `1`. -/
def Reach (O : Oracles) (P : Program) (c c' : Config) : Prop :=
  ∃ t, runSteps O P c t = PMF.pure c' ∧ c.cost + t ≤ c'.cost

theorem Reach.refl (O : Oracles) (P : Program) (c : Config) : Reach O P c c :=
  ⟨0, rfl, by simp⟩

theorem Reach.trans {O : Oracles} {P : Program} {c c' c'' : Config}
    (h1 : Reach O P c c') (h2 : Reach O P c' c'') : Reach O P c c'' := by
  obtain ⟨t, ht, hc⟩ := h1
  obtain ⟨u, hu, hc'⟩ := h2
  refine ⟨t + u, ?_, by omega⟩
  rw [runSteps_add, ht, PMF.pure_bind, hu]

theorem Reach.of_step {O : Oracles} {P : Program} {c c' : Config}
    (h : step O P c = PMF.pure c') (hc : c.cost + 1 ≤ c'.cost) : Reach O P c c' :=
  ⟨1, by rw [runSteps, runSteps, PMF.pure_bind, h], hc⟩

theorem charge_pos (w : ℕ) (vs : List ℤ) : 1 ≤ charge w vs := by
  unfold charge; exact Nat.le_add_right 1 _

/-- A halted configuration reached deterministically within budget `B` is the law after `B`. -/
theorem runSteps_of_reach_halted {O : Oracles} {P : Program} {c c' : Config}
    (h : Reach O P c c') (hh : IsHalted P c') (B : ℕ) (hB : c'.cost ≤ c.cost + B) :
    runSteps O P c B = PMF.pure c' := by
  obtain ⟨t, ht, hc⟩ := h
  have : B = t + (B - t) := by omega
  rw [this, runSteps_add, ht, PMF.pure_bind, runSteps_halted O P c' hh]

/-! ### Bit-length bounds and the generic cost accounting -/

/-- All memory cells have absolute value `< 2^b`. -/
def BL (b : ℕ) (mem : ℕ → ℤ) : Prop := ∀ a, (mem a).natAbs < 2 ^ b

theorem bitLen_le {v : ℤ} {b : ℕ} (h : v.natAbs < 2 ^ b) (hb : 1 ≤ b) : bitLen v ≤ b := by
  unfold bitLen
  by_cases h0 : v.natAbs = 0
  · rw [h0]; simp; omega
  · have := (Nat.log2_lt h0).2 h; omega

theorem charge_le (w : ℕ) (vs : List ℤ) (b : ℕ) (hb : 1 ≤ b) (h : ∀ v ∈ vs, v.natAbs < 2 ^ b) :
    charge w vs ≤ 1 + vs.length * b := by
  unfold charge
  have h1 : (vs.map bitLen).sum ≤ vs.length * b := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := bitLen_le (h v (by simp)) hb
      have := ih (fun v hv => h v (by simp [hv]))
      nlinarith
  have := Nat.div_le_self (vs.map bitLen).sum w
  omega

theorem natAbs_add_lt {x y : ℤ} {b : ℕ} (hx : x.natAbs < 2 ^ b) (hy : y.natAbs < 2 ^ b) :
    (x + y).natAbs < 2 ^ (b + 1) := by
  have := Int.natAbs_add_le x y; rw [pow_succ]; omega

theorem natAbs_sub_lt {x y : ℤ} {b : ℕ} (hx : x.natAbs < 2 ^ b) (hy : y.natAbs < 2 ^ b) :
    (x - y).natAbs < 2 ^ (b + 1) := by
  have := Int.natAbs_sub_le x y; rw [pow_succ]; omega

theorem BL.mono {b b' : ℕ} {mem : ℕ → ℤ} (h : BL b mem) (hb : b ≤ b') : BL b' mem :=
  fun a => lt_of_lt_of_le (h a) (Nat.pow_le_pow_right (by norm_num) hb)

theorem BL.update {b : ℕ} {mem : ℕ → ℤ} (h : BL b mem) (i : ℕ) (v : ℤ) (hv : v.natAbs < 2 ^ b) :
    BL b (Function.update mem i v) := by
  intro a; by_cases ha : a = i
  · subst ha; simpa using hv
  · simpa [Function.update_of_ne ha] using h a

/-- `t` steps from `c` lead to `c'` with certainty; the word length is kept; and the generic cost
bound holds: from cells bounded by `2^b` (`b ≥ 16`), cells stay below `2^(b+t)` and the cost grows
by at most `t (3(b+t)+4)`. -/
def Run (O : Oracles) (P : Program) (c c' : Config) (t : ℕ) : Prop :=
  runSteps O P c t = PMF.pure c' ∧ c'.word = c.word ∧
    ∀ b, 16 ≤ b → BL b c.mem → BL (b + t) c'.mem ∧ c'.cost ≤ c.cost + t * (3 * (b + t) + 4)

theorem Run.refl (O : Oracles) (P : Program) (c : Config) : Run O P c c 0 :=
  ⟨rfl, rfl, fun b _ h => ⟨by simpa using h, by simp⟩⟩

theorem Run.trans {O : Oracles} {P : Program} {c c' c'' : Config} {t u : ℕ}
    (h1 : Run O P c c' t) (h2 : Run O P c' c'' u) : Run O P c c'' (t + u) := by
  obtain ⟨ht, hw, hb⟩ := h1
  obtain ⟨hu, hw', hb'⟩ := h2
  refine ⟨by rw [runSteps_add, ht, PMF.pure_bind, hu], by rw [hw', hw], fun b hb16 hB => ?_⟩
  obtain ⟨h1, h2⟩ := hb b hb16 hB
  obtain ⟨h3, h4⟩ := hb' (b + t) (by omega) h1
  refine ⟨by simpa [add_assoc] using h3, ?_⟩
  have : t * (3 * (b + t) + 4) + u * (3 * (b + t + u) + 4) ≤ (t + u) * (3 * (b + (t + u)) + 4) := by
    nlinarith
  omega

/-- The weakest-precondition form: from `(pc, mem)` with any cost and word, the run reaches a
configuration satisfying `Q pc' mem' t` after `t` steps. -/
def WP (O : Oracles) (P : Program) (pc : ℕ) (mem : ℕ → ℤ) (Q : ℕ → (ℕ → ℤ) → ℕ → Prop) : Prop :=
  ∀ cost w, ∃ c' t, Run O P ⟨pc, mem, cost, w⟩ c' t ∧ Q c'.pc c'.mem t

theorem WP.done {O : Oracles} {P : Program} {pc : ℕ} {mem : ℕ → ℤ} {Q : ℕ → (ℕ → ℤ) → ℕ → Prop}
    (h : Q pc mem 0) : WP O P pc mem Q :=
  fun cost w => ⟨⟨pc, mem, cost, w⟩, 0, Run.refl _ _ _, h⟩

theorem WP.mono {O : Oracles} {P : Program} {pc : ℕ} {mem : ℕ → ℤ} {Q R : ℕ → (ℕ → ℤ) → ℕ → Prop}
    (h : WP O P pc mem Q) (hQR : ∀ pc' mem' t, Q pc' mem' t → R pc' mem' t) : WP O P pc mem R := by
  intro cost w; obtain ⟨c', t, h1, h2⟩ := h cost w; exact ⟨c', t, h1, hQR _ _ _ h2⟩

theorem WP.bind {O : Oracles} {P : Program} {pc : ℕ} {mem : ℕ → ℤ} {Q R : ℕ → (ℕ → ℤ) → ℕ → Prop}
    (h : WP O P pc mem Q)
    (hQ : ∀ pc' mem' t, Q pc' mem' t → WP O P pc' mem' (fun pc'' mem'' u => R pc'' mem'' (t + u))) :
    WP O P pc mem R := by
  intro cost w
  obtain ⟨c', t, h1, h2⟩ := h cost w
  obtain ⟨c'', u, h3, h4⟩ := hQ _ _ _ h2 c'.cost c'.word
  exact ⟨c'', t + u, h1.trans h3, h4⟩

/-- A one-step transition that writes nothing new beyond bounded values. -/
theorem WP.step {O : Oracles} {P : Program} {pc pc' : ℕ} {mem mem' : ℕ → ℤ}
    {Q : ℕ → (ℕ → ℤ) → ℕ → Prop}
    (hstep : ∀ cost w, ∃ ch, step O P ⟨pc, mem, cost, w⟩ = PMF.pure ⟨pc', mem', cost + ch, w⟩ ∧
      1 ≤ ch ∧ ∀ b, 16 ≤ b → BL b mem → BL (b + 1) mem' ∧ ch ≤ 3 * (b + 1) + 4)
    (h : WP O P pc' mem' (fun pc'' mem'' t => Q pc'' mem'' (t + 1))) : WP O P pc mem Q := by
  intro cost w
  obtain ⟨ch, hs, hch, hb⟩ := hstep cost w
  have r1 : Run O P ⟨pc, mem, cost, w⟩ ⟨pc', mem', cost + ch, w⟩ 1 := by
    refine ⟨by rw [runSteps, runSteps, PMF.pure_bind, hs], rfl, fun b hb16 hB => ?_⟩
    obtain ⟨h1, h2⟩ := hb b hb16 hB
    exact ⟨h1, by simp; omega⟩
  obtain ⟨c'', u, h3, h4⟩ := h (cost + ch) w
  refine ⟨c'', 1 + u, r1.trans h3, ?_⟩
  simpa [add_comm] using h4

section steps
variable {O : Oracles} {P : Program} {pc : ℕ} {mem : ℕ → ℤ} {Q : ℕ → (ℕ → ℤ) → ℕ → Prop}

theorem wp_const {i : ℕ} {v : ℤ} (h : P[pc]? = some (Instr.const i v)) (hv : v.natAbs < 2 ^ 16)
    (k : WP O P (pc + 1) (Function.update mem i v) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := by
  refine WP.step (fun cost w => ⟨charge w [v], by simp [step, h], charge_pos _ _, fun b hb hB => ?_⟩) k
  have hv' : v.natAbs < 2 ^ b := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) hb)
  refine ⟨(hB.update i v hv').mono (by omega), ?_⟩
  have := charge_le w [v] b (by omega) (by simpa using hv'); simp at this; omega

theorem wp_add {i j k : ℕ} (h : P[pc]? = some (Instr.add i j k))
    (kk : WP O P (pc + 1) (Function.update mem i (mem j + mem k)) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := by
  refine WP.step (fun cost w => ⟨charge w [mem j, mem k, mem j + mem k], by simp [step, h],
    charge_pos _ _, fun b hb hB => ?_⟩) kk
  have hs := natAbs_add_lt (hB j) (hB k)
  refine ⟨(hB.mono (by omega)).update i _ hs, ?_⟩
  have := charge_le w [mem j, mem k, mem j + mem k] (b + 1) (by omega) (by
    intro v hv; simp at hv
    rcases hv with rfl | rfl | rfl
    · exact lt_of_lt_of_le (hB j) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (hB k) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact hs)
  simp at this; omega

theorem wp_sub {i j k : ℕ} (h : P[pc]? = some (Instr.sub i j k))
    (kk : WP O P (pc + 1) (Function.update mem i (mem j - mem k)) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := by
  refine WP.step (fun cost w => ⟨charge w [mem j, mem k, mem j - mem k], by simp [step, h],
    charge_pos _ _, fun b hb hB => ?_⟩) kk
  have hs := natAbs_sub_lt (hB j) (hB k)
  refine ⟨(hB.mono (by omega)).update i _ hs, ?_⟩
  have := charge_le w [mem j, mem k, mem j - mem k] (b + 1) (by omega) (by
    intro v hv; simp at hv
    rcases hv with rfl | rfl | rfl
    · exact lt_of_lt_of_le (hB j) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact lt_of_lt_of_le (hB k) (Nat.pow_le_pow_right (by norm_num) (by omega))
    · exact hs)
  simp at this; omega

theorem wp_load {i j : ℕ} (h : P[pc]? = some (Instr.load i j))
    (kk : WP O P (pc + 1) (Function.update mem i (mem (mem j).toNat)) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := by
  refine WP.step (fun cost w => ⟨charge w [mem j, mem (mem j).toNat], by simp [step, h],
    charge_pos _ _, fun b hb hB => ?_⟩) kk
  refine ⟨(hB.update i _ (hB _)).mono (by omega), ?_⟩
  have := charge_le w [mem j, mem (mem j).toNat] b (by omega) (by
    intro v hv; simp at hv; rcases hv with rfl | rfl <;> exact hB _)
  simp at this; omega

theorem wp_store {i j : ℕ} (h : P[pc]? = some (Instr.store i j))
    (kk : WP O P (pc + 1) (Function.update mem (mem i).toNat (mem j)) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := by
  refine WP.step (fun cost w => ⟨charge w [mem i, mem j], by simp [step, h],
    charge_pos _ _, fun b hb hB => ?_⟩) kk
  refine ⟨(hB.update _ _ (hB _)).mono (by omega), ?_⟩
  have := charge_le w [mem i, mem j] b (by omega) (by
    intro v hv; simp at hv; rcases hv with rfl | rfl <;> exact hB _)
  simp at this; omega

theorem wp_blt {i j l : ℕ} (h : P[pc]? = some (Instr.blt i j l))
    (kk : WP O P (if mem i < mem j then l else pc + 1) mem (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := by
  refine WP.step (fun cost w => ⟨charge w [mem i, mem j], by simp [step, h],
    charge_pos _ _, fun b hb hB => ?_⟩) kk
  refine ⟨hB.mono (by omega), ?_⟩
  have := charge_le w [mem i, mem j] b (by omega) (by
    intro v hv; simp at hv; rcases hv with rfl | rfl <;> exact hB _)
  simp at this; omega

theorem wp_blt_t {i j l : ℕ} (h : P[pc]? = some (Instr.blt i j l)) (hlt : mem i < mem j)
    (kk : WP O P l mem (fun pc' mem' t => Q pc' mem' (t + 1))) : WP O P pc mem Q :=
  wp_blt h (by simpa [hlt] using kk)

theorem wp_blt_f {i j l : ℕ} (h : P[pc]? = some (Instr.blt i j l)) (hlt : ¬ mem i < mem j)
    (kk : WP O P (pc + 1) mem (fun pc' mem' t => Q pc' mem' (t + 1))) : WP O P pc mem Q :=
  wp_blt h (by simpa [hlt] using kk)

theorem wp_jmp {l : ℕ} (h : P[pc]? = some (Instr.jmp l))
    (kk : WP O P l mem (fun pc' mem' t => Q pc' mem' (t + 1))) : WP O P pc mem Q := by
  refine WP.step (fun cost w => ⟨1, by simp [step, h], le_refl _, fun b hb hB => ?_⟩) kk
  exact ⟨hB.mono (by omega), by omega⟩

theorem wp_add' {i j k : ℕ} {x y r : ℤ} (h : P[pc]? = some (Instr.add i j k))
    (hj : mem j = x) (hk : mem k = y) (hr : x + y = r)
    (kk : WP O P (pc + 1) (Function.update mem i r) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := wp_add h (by rw [hj, hk, hr]; exact kk)

theorem wp_sub' {i j k : ℕ} {x y r : ℤ} (h : P[pc]? = some (Instr.sub i j k))
    (hj : mem j = x) (hk : mem k = y) (hr : x - y = r)
    (kk : WP O P (pc + 1) (Function.update mem i r) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := wp_sub h (by rw [hj, hk, hr]; exact kk)

theorem wp_load' {i j a : ℕ} {v : ℤ} (h : P[pc]? = some (Instr.load i j))
    (hj : mem j = (a : ℤ)) (ha : mem a = v)
    (kk : WP O P (pc + 1) (Function.update mem i v) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := wp_load h (by rw [hj, Int.toNat_natCast, ha]; exact kk)

theorem wp_store' {i j a : ℕ} {v : ℤ} (h : P[pc]? = some (Instr.store i j))
    (hi : mem i = (a : ℤ)) (hj : mem j = v)
    (kk : WP O P (pc + 1) (Function.update mem a v) (fun pc' mem' t => Q pc' mem' (t + 1))) :
    WP O P pc mem Q := wp_store h (by rw [hi, Int.toNat_natCast, hj]; exact kk)

theorem wp_blt_t' {i j l : ℕ} {x y : ℤ} (h : P[pc]? = some (Instr.blt i j l))
    (hi : mem i = x) (hj : mem j = y) (hlt : x < y)
    (kk : WP O P l mem (fun pc' mem' t => Q pc' mem' (t + 1))) : WP O P pc mem Q :=
  wp_blt_t h (by rw [hi, hj]; exact hlt) kk

theorem wp_blt_f' {i j l : ℕ} {x y : ℤ} (h : P[pc]? = some (Instr.blt i j l))
    (hi : mem i = x) (hj : mem j = y) (hlt : ¬ x < y)
    (kk : WP O P (pc + 1) mem (fun pc' mem' t => Q pc' mem' (t + 1))) : WP O P pc mem Q :=
  wp_blt_f h (by rw [hi, hj]; exact hlt) kk

end steps

theorem upd_ne {m : ℕ → ℤ} {i a : ℕ} {v : ℤ} (h : a ≠ i) : Function.update m i v a = m a :=
  Function.update_of_ne h v m

theorem upd_eq {m : ℕ → ℤ} {i : ℕ} {v : ℤ} : Function.update m i v i = v :=
  Function.update_self i v m

/-! ### Code placement -/

/-- `code` sits in `P` from position `b` on. -/
def CodeAt (P : Program) (b : ℕ) (code : List Instr) : Prop :=
  ∀ i, i < code.length → P[b + i]? = code[i]?

theorem CodeAt.get {P : Program} {b : ℕ} {code : List Instr} (h : CodeAt P b code) (i : ℕ)
    {ins : Instr} (hi : code[i]? = some ins) : P[b + i]? = some ins := by
  have hl : i < code.length := by
    by_contra hc; rw [List.getElem?_eq_none (not_lt.mp hc)] at hi; exact absurd hi (by simp)
  rw [h i hl, hi]

theorem CodeAt.append_left {P : Program} {b : ℕ} {c1 c2 : List Instr} (h : CodeAt P b (c1 ++ c2)) :
    CodeAt P b c1 := by
  intro i hi
  have := h i (by simp; omega)
  rw [this, List.getElem?_append_left hi]

theorem CodeAt.append_right {P : Program} {b : ℕ} {c1 c2 : List Instr} (h : CodeAt P b (c1 ++ c2)) :
    CodeAt P (b + c1.length) c2 := by
  intro i hi
  have := h (c1.length + i) (by simp; omega)
  rw [← add_assoc] at this
  rw [this, List.getElem?_append_right (by omega)]
  simp

theorem CodeAt.of_eq {P : Program} : CodeAt P 0 P := by
  intro i _; simp


/-- Generic counted loop: `I j mem` says `j` iterations remain at the loop head `pc`. -/
theorem wp_loop {O : Oracles} {P : Program} {pc : ℕ} (I : ℕ → (ℕ → ℤ) → Prop)
    (Q : ℕ → (ℕ → ℤ) → Prop) (B E : ℕ)
    (hbody : ∀ j mem, I (j + 1) mem → WP O P pc mem (fun pc' mem' t => pc' = pc ∧ I j mem' ∧ t ≤ B))
    (hexit : ∀ mem, I 0 mem → WP O P pc mem (fun pc' mem' t => Q pc' mem' ∧ t ≤ E)) :
    ∀ j mem, I j mem → WP O P pc mem (fun pc' mem' t => Q pc' mem' ∧ t ≤ j * B + E) := by
  intro j
  induction j with
  | zero => intro mem h; exact (hexit mem h).mono (fun _ _ _ h => ⟨h.1, by simpa using h.2⟩)
  | succ j ih =>
    intro mem h
    refine (hbody j mem h).bind ?_
    rintro pc' mem' t ⟨rfl, hI, ht⟩
    exact (ih mem' hI).mono (fun _ _ u h => ⟨h.1, by rw [Nat.succ_mul]; omega⟩)

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-! ## Block: apply a Pauli string to the tracked basis state

Registers: `1 = 1`, `4 = 2`, `6 = 4`, `7 = n`; `24` = address of an encoded Pauli string
`[k] ++ x ++ z`, `25` = base of the state bits, `26` = phase accumulator (exponent of `ζ`);
temporaries `19 … 23`. -/
def pauliCode (b : ℕ) : List Instr :=
  [ .load 20 24, .add 26 26 20, .add 26 26 20, .add 23 24 1, .add 23 23 7, .const 19 0,
    .blt 19 7 (b + 8), .jmp (b + 17),
    .add 20 23 19, .load 20 20, .add 21 25 19, .load 21 21, .add 20 20 21, .blt 20 4 (b + 15),
    .add 26 26 6, .add 19 19 1, .jmp (b + 6),
    .const 19 0, .blt 19 7 (b + 20), .jmp (b + 31),
    .add 20 24 1, .add 20 20 19, .load 20 20, .add 21 25 19, .load 22 21, .add 22 22 20,
    .blt 22 4 (b + 28), .sub 22 22 4, .store 21 22, .add 19 19 1, .jmp (b + 18) ]

theorem pauliCode_length (b : ℕ) : (pauliCode b).length = 31 := rfl

/-- Number of positions `i < j` with `z i = 1` and `v i = 1`. -/
def zcnt (z v : ℕ → ℕ) (j : ℕ) : ℕ := ((Finset.range j).filter (fun i => z i = 1 ∧ v i = 1)).card

theorem zcnt_succ (z v : ℕ → ℕ) (j : ℕ) :
    zcnt z v (j + 1) = zcnt z v j + (if z j = 1 ∧ v j = 1 then 1 else 0) := by
  unfold zcnt; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem pauliCode_zloop {O : Oracles} {P : Program} {b : ℕ} (hP : CodeAt P b (pauliCode b))
    (mem : ℕ → ℤ) (n p V : ℕ) (φ0 : ℤ) (z v : ℕ → ℕ)
    (h1 : mem 1 = 1) (h4 : mem 4 = 2) (h6 : mem 6 = 4) (h7 : mem 7 = n)
    (h25 : mem 25 = V) (hp : 64 ≤ p) (hV : 64 ≤ V)
    (hz : ∀ i < n, mem (p + 1 + n + i) = z i) (hv : ∀ i < n, mem (V + i) = v i)
    (hzb : ∀ i < n, z i ≤ 1) (hvb : ∀ i < n, v i ≤ 1) :
    ∀ j m, (j ≤ n ∧ m 19 = ((n - j : ℕ) : ℤ) ∧ m 23 = ((p + 1 + n : ℕ) : ℤ) ∧
        m 26 = φ0 + 4 * (zcnt z v (n - j) : ℤ) ∧
        ∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 23 → a ≠ 26 → m a = mem a) →
      WP O P (b + 6) m (fun pc' mem' t => (pc' = b + 18 ∧ mem' 19 = 0 ∧
        mem' 26 = φ0 + 4 * (zcnt z v n : ℤ) ∧
        ∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 23 → a ≠ 26 → mem' a = mem a) ∧ t ≤ j * 11 + 3) := by
  apply wp_loop _ _ 11 3
  · rintro j m ⟨hj, m19, m23, m26, mfr⟩
    have hi : n - (j + 1) < n := by omega
    set i := n - (j + 1) with hi_def
    have hzi := hz i hi; have hvi := hv i hi; have hzib := hzb i hi; have hvib := hvb i hi
    have r7 : m 7 = n := by rw [mfr 7 (by decide) (by decide) (by decide) (by decide) (by decide), h7]
    have r1 : m 1 = 1 := by rw [mfr 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1]
    have r4 : m 4 = 2 := by rw [mfr 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4]
    have r6 : m 6 = 4 := by rw [mfr 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6]
    have r25 : m 25 = V := by rw [mfr 25 (by decide) (by decide) (by decide) (by decide) (by decide), h25]
    have rz : m (p + 1 + n + i) = z i := by rw [mfr _ (by omega) (by omega) (by omega) (by omega) (by omega), hzi]
    have rv : m (V + i) = v i := by rw [mfr _ (by omega) (by omega) (by omega) (by omega) (by omega), hvi]
    have d20 : p + 1 + n + i ≠ 20 := by omega
    have d21 : V + i ≠ 20 := by omega
    have d22 : V + i ≠ 21 := by omega
    refine wp_blt_t' (hP.get 6 rfl) m19 r7 (by omega) ?_
    refine wp_add' (hP.get 8 rfl) m23 m19 (r := ((p + 1 + n + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 9 rfl) upd_eq (by rw [upd_ne d20, rz]) ?_
    refine wp_add' (hP.get 10 rfl) (x := (V : ℤ)) (y := (i : ℤ)) (by simp [Function.update_apply, r25])
      (by simp [Function.update_apply, m19]) (r := ((V + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 11 rfl) (v := (v i : ℤ)) upd_eq (by simp [Function.update_apply, d21, d22, rv]) ?_
    refine wp_add' (hP.get 12 rfl) (x := (z i : ℤ)) (by simp [Function.update_apply]) upd_eq rfl ?_
    by_cases hc : z i = 1 ∧ v i = 1
    · refine wp_blt_f' (hP.get 13 rfl) (y := 2) upd_eq (by simp [Function.update_apply, r4]) (by omega) ?_
      refine wp_add' (hP.get 14 rfl) (x := φ0 + 4 * (zcnt z v i : ℤ)) (y := 4)
        (by simp [Function.update_apply, m26]) (by simp [Function.update_apply, r6]) rfl ?_
      refine wp_add' (hP.get 15 rfl) (x := (i : ℤ)) (y := 1) (by simp [Function.update_apply, m19])
        (by simp [Function.update_apply, r1]) rfl ?_
      refine wp_jmp (hP.get 16 rfl) ?_
      refine WP.done ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [Function.update_apply]; omega
      · simp [Function.update_apply, m23]
      · simp [Function.update_apply]
        have : n - j = i + 1 := by omega
        rw [this, zcnt_succ, if_pos hc]; push_cast; ring
      · intro a a19 a20 a21 a23 a26
        simp [Function.update_apply, a19, a20, a21, a26, mfr a a19 a20 a21 a23 a26]
    · refine wp_blt_t' (hP.get 13 rfl) (y := 2) upd_eq (by simp [Function.update_apply, r4]) (by omega) ?_
      refine wp_add' (hP.get 15 rfl) (x := (i : ℤ)) (y := 1) (by simp [Function.update_apply, m19])
        (by simp [Function.update_apply, r1]) rfl ?_
      refine wp_jmp (hP.get 16 rfl) ?_
      refine WP.done ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [Function.update_apply]; omega
      · simp [Function.update_apply, m23]
      · simp [Function.update_apply, m26]
        have : n - j = i + 1 := by omega
        rw [this, zcnt_succ, if_neg hc]; simp
      · intro a a19 a20 a21 a23 a26
        simp [Function.update_apply, a19, a20, a21, mfr a a19 a20 a21 a23 a26]
  · rintro m ⟨hj, m19, m23, m26, mfr⟩
    have r7 : m 7 = n := by rw [mfr 7 (by decide) (by decide) (by decide) (by decide) (by decide), h7]
    refine wp_blt_f (hP.get 6 rfl) (by rw [m19, r7]; simp) ?_
    refine wp_jmp (hP.get 7 rfl) ?_
    refine wp_const (hP.get 17 rfl) (by norm_num) ?_
    refine WP.done ⟨⟨rfl, by simp, ?_, ?_⟩, by omega⟩
    · simp [Function.update_apply, m26]
    · intro a a19 a20 a21 a23 a26
      simp [Function.update_apply, a19, mfr a a19 a20 a21 a23 a26]

theorem pauliCode_xloop {O : Oracles} {P : Program} {b : ℕ} (hP : CodeAt P b (pauliCode b))
    (mem : ℕ → ℤ) (n p V : ℕ) (φF : ℤ) (x v : ℕ → ℕ)
    (h1 : mem 1 = 1) (h4 : mem 4 = 2) (h7 : mem 7 = n)
    (h24 : mem 24 = p) (h25 : mem 25 = V) (hp : 64 ≤ p) (hV : 64 ≤ V)
    (hdisj : V + n ≤ p ∨ p + 2 * n + 1 ≤ V)
    (hx : ∀ i < n, mem (p + 1 + i) = x i) (hv : ∀ i < n, mem (V + i) = v i)
    (hxb : ∀ i < n, x i ≤ 1) (hvb : ∀ i < n, v i ≤ 1) :
    ∀ j m, (j ≤ n ∧ m 19 = ((n - j : ℕ) : ℤ) ∧ m 26 = φF ∧
        (∀ l < n - j, m (V + l) = (((v l + x l) % 2 : ℕ) : ℤ)) ∧
        (∀ l, n - j ≤ l → l < n → m (V + l) = (v l : ℤ)) ∧
        ∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 → (∀ l < n, a ≠ V + l) →
          m a = mem a) →
      WP O P (b + 18) m (fun pc' mem' t => (pc' = b + 31 ∧ mem' 26 = φF ∧
        (∀ l < n, mem' (V + l) = (((v l + x l) % 2 : ℕ) : ℤ)) ∧
        ∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 → (∀ l < n, a ≠ V + l) →
          mem' a = mem a) ∧ t ≤ j * 13 + 2) := by
  have regfr : ∀ m : ℕ → ℤ, (∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 →
      (∀ l < n, a ≠ V + l) → m a = mem a) → ∀ a, a < 19 → m a = mem a := by
    intro m h a ha; exact h a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun l _ => by omega)
  have regfr2 : ∀ m : ℕ → ℤ, (∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 →
      (∀ l < n, a ≠ V + l) → m a = mem a) → ∀ a, 26 < a → a < 64 → m a = mem a := by
    intro m h a ha ha'; exact h a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun l _ => by omega)
  apply wp_loop _ _ 13 2
  · rintro j m ⟨hj, m19, m26, mdone, mrest, mfr⟩
    have hi : n - (j + 1) < n := by omega
    set i := n - (j + 1) with hi_def
    have r7 : m 7 = n := by rw [regfr m mfr 7 (by omega), h7]
    have r1 : m 1 = 1 := by rw [regfr m mfr 1 (by omega), h1]
    have r4 : m 4 = 2 := by rw [regfr m mfr 4 (by omega), h4]
    have r24 : m 24 = p := by rw [mfr 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), h24]
    have r25 : m 25 = V := by rw [mfr 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), h25]
    have rx : m (p + 1 + i) = x i := by
      rw [mfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun l hl => by omega), hx i hi]
    have rv : m (V + i) = v i := mrest i (by omega) hi
    have hxi := hxb i hi; have hvi := hvb i hi
    have d1 : p + 1 + i ≠ 20 := by omega
    have d2 : V + i ≠ 20 := by omega
    have d3 : V + i ≠ 21 := by omega
    have d4 : V + i ≠ 22 := by omega
    refine wp_blt_t' (hP.get 18 rfl) m19 r7 (by omega) ?_
    refine wp_add' (hP.get 20 rfl) r24 r1 (r := ((p + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_add' (hP.get 21 rfl) (y := (i : ℤ)) upd_eq (by simp [Function.update_apply, m19])
      (r := ((p + 1 + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 22 rfl) (v := (x i : ℤ)) upd_eq (by simp [Function.update_apply, d1, rx]) ?_
    refine wp_add' (hP.get 23 rfl) (x := (V : ℤ)) (y := (i : ℤ)) (by simp [Function.update_apply, r25])
      (by simp [Function.update_apply, m19]) (r := ((V + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 24 rfl) (v := (v i : ℤ)) upd_eq (by simp [Function.update_apply, d2, d3, rv]) ?_
    refine wp_add' (hP.get 25 rfl) (x := (v i : ℤ)) (y := (x i : ℤ)) upd_eq
      (by simp [Function.update_apply]) rfl ?_
    have hfin : ∀ (mm : ℕ → ℤ) (val : ℤ) (sft : ℕ), sft ≤ 10 → val = (((v i + x i) % 2 : ℕ) : ℤ) →
        mm 19 = i → mm 1 = 1 → mm 26 = φF → (∀ a, a ≠ 20 → a ≠ 21 → a ≠ 22 → mm a = m a) →
        WP O P (b + 29) (Function.update mm (V + i) val)
          (fun pc' mem' t => (fun pc' mem' t => pc' = b + 18 ∧
            (j ≤ n ∧ mem' 19 = ((n - j : ℕ) : ℤ) ∧ mem' 26 = φF ∧
              (∀ l < n - j, mem' (V + l) = (((v l + x l) % 2 : ℕ) : ℤ)) ∧
              (∀ l, n - j ≤ l → l < n → mem' (V + l) = (v l : ℤ)) ∧
              ∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 → (∀ l < n, a ≠ V + l) →
                mem' a = mem a) ∧ t ≤ 13) pc' mem' (t + sft)) := by
      intro mm val sft hsft hval mm19 mm1 mm26 mmfr
      have dV1 : (1:ℕ) ≠ V + i := by omega
      have dV19 : (19:ℕ) ≠ V + i := by omega
      have dV26 : (26:ℕ) ≠ V + i := by omega
      refine wp_add' (hP.get 29 rfl) (x := (i : ℤ)) (y := 1) (by simp [Function.update_apply, dV19, mm19])
        (by simp [Function.update_apply, mm1, dV1]) rfl ?_
      refine wp_jmp (hP.get 30 rfl) ?_
      refine WP.done ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [Function.update_apply]; omega
      · simp [Function.update_apply, dV26, mm26]
      · intro l hl
        by_cases hli : l = i
        · rw [hli]; simp [Function.update_apply, show V + i ≠ 19 by omega, hval]
        · have : l < i := by omega
          rw [upd_ne (by omega), upd_ne (by omega), mmfr _ (by omega) (by omega) (by omega),
            mdone l (by omega)]
      · intro l hl1 hl2
        have hli : l ≠ i := by omega
        rw [upd_ne (by omega), upd_ne (by omega), mmfr _ (by omega) (by omega) (by omega)]
        exact mrest l (by omega) hl2
      · intro a a19 a20 a21 a22 a23 a26 aV
        have e : a ≠ V + i := aV i hi
        rw [upd_ne a19, upd_ne e, mmfr a a20 a21 a22]
        exact mfr a a19 a20 a21 a22 a23 a26 aV
    by_cases hc : v i + x i < 2
    · refine wp_blt_t' (hP.get 26 rfl) (y := 2) upd_eq (by simp [Function.update_apply, r4])
        (by omega) ?_
      refine wp_store' (hP.get 28 rfl) (a := V + i) (by simp [Function.update_apply]) upd_eq ?_
      exact hfin _ _ 9 (by norm_num) (by push_cast; omega) (by simp [Function.update_apply, m19])
        (by simp [Function.update_apply, r1]) (by simp [Function.update_apply, m26])
        (fun a a20 a21 a22 => by simp [Function.update_apply, a20, a21, a22])
    · refine wp_blt_f' (hP.get 26 rfl) (y := 2) upd_eq (by simp [Function.update_apply, r4])
        (by omega) ?_
      refine wp_sub' (hP.get 27 rfl) (y := 2) upd_eq (by simp [Function.update_apply, r4]) rfl ?_
      refine wp_store' (hP.get 28 rfl) (a := V + i) (by simp [Function.update_apply]) upd_eq ?_
      exact hfin _ _ 10 (by norm_num) (by push_cast; omega) (by simp [Function.update_apply, m19])
        (by simp [Function.update_apply, r1]) (by simp [Function.update_apply, m26])
        (fun a a20 a21 a22 => by simp [Function.update_apply, a20, a21, a22])
  · rintro m ⟨hj, m19, m26, mdone, mrest, mfr⟩
    have r7 : m 7 = n := by rw [regfr m mfr 7 (by omega), h7]
    refine wp_blt_f' (hP.get 18 rfl) m19 r7 (by simp) ?_
    refine wp_jmp (hP.get 19 rfl) ?_
    refine WP.done ⟨⟨rfl, m26, fun l hl => mdone l (by omega), mfr⟩, by omega⟩

theorem pauliCode_spec {O : Oracles} {P : Program} {b : ℕ} (hP : CodeAt P b (pauliCode b))
    (mem : ℕ → ℤ) (n k p V : ℕ) (φ : ℤ) (x z v : ℕ → ℕ)
    (h1 : mem 1 = 1) (h4 : mem 4 = 2) (h6 : mem 6 = 4) (h7 : mem 7 = n)
    (h24 : mem 24 = p) (h25 : mem 25 = V) (h26 : mem 26 = φ)
    (hp : 64 ≤ p) (hV : 64 ≤ V) (hdisj : V + n ≤ p ∨ p + 2 * n + 1 ≤ V)
    (hk : mem p = k) (hx : ∀ i < n, mem (p + 1 + i) = x i) (hz : ∀ i < n, mem (p + 1 + n + i) = z i)
    (hv : ∀ i < n, mem (V + i) = v i)
    (hxb : ∀ i < n, x i ≤ 1) (hzb : ∀ i < n, z i ≤ 1) (hvb : ∀ i < n, v i ≤ 1) :
    WP O P b mem (fun pc' mem' t => pc' = b + 31 ∧
      mem' 26 = φ + 2 * k + 4 * (zcnt z v n : ℤ) ∧
      (∀ i < n, mem' (V + i) = (((v i + x i) % 2 : ℕ) : ℤ)) ∧
      (∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 → (∀ i < n, a ≠ V + i) →
        mem' a = mem a) ∧
      t ≤ 30 * n + 40) := by
  refine wp_load' (hP.get 0 rfl) h24 hk ?_
  refine wp_add' (hP.get 1 rfl) (x := φ) (by simp [Function.update_apply, h26]) upd_eq rfl ?_
  refine wp_add' (hP.get 2 rfl) (y := (k : ℤ)) upd_eq (by simp [Function.update_apply]) (r := φ + 2 * k) (by ring) ?_
  refine wp_add' (hP.get 3 rfl) (x := (p : ℤ)) (y := 1) (by simp [Function.update_apply, h24])
    (by simp [Function.update_apply, h1]) rfl ?_
  refine wp_add' (hP.get 4 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, h7])
    (r := ((p + 1 + n : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_const (hP.get 5 rfl) (by norm_num) ?_
  refine (pauliCode_zloop hP mem n p V (φ + 2 * k) z v h1 h4 h6 h7 h25 hp hV hz hv hzb hvb n _
    ⟨le_refl _, by simp, by simp [Function.update_apply], by simp [Function.update_apply, zcnt],
      fun a a19 a20 a21 a23 a26 => by simp [Function.update_apply, a19, a20, a23, a26]⟩).bind ?_
  rintro pc1 m1 t1 ⟨⟨rfl, m19, m26, mfr⟩, ht1⟩
  refine (pauliCode_xloop hP mem n p V (φ + 2 * k + 4 * (zcnt z v n : ℤ)) x v h1 h4 h7 h24 h25 hp hV
    hdisj hx hv hxb hvb n m1
    ⟨le_refl _, by simp [m19], m26, fun l hl => by omega,
      fun l _ hl => by rw [mfr _ (by omega) (by omega) (by omega) (by omega) (by omega), hv l hl],
      fun a a19 a20 a21 a22 a23 a26 _ => mfr a a19 a20 a21 a23 a26⟩).mono ?_
  rintro pc2 m2 t2 ⟨⟨rfl, m26', mV, mfr'⟩, ht2⟩
  exact ⟨rfl, m26', mV, mfr', by omega⟩

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-! ## Block: apply one encoded gate to the tracked basis state

Registers: `31` = address of the gate's encoding (advanced past it), `25` = state base,
`26` = phase; constants `1 = 1`, `3 = 0`, `4 = 2`, `5 = 3`, `6 = 4`;
temporaries `27, 28, 29, 30, 32, 33, 34`. -/
def gateCode (b : ℕ) : List Instr :=
  [ .load 27 31, .blt 27 1 (b + 33), .blt 27 4 (b + 41),
    -- Diag: [2, q, k, a₁, …, a_k]
    .add 27 31 1, .load 30 27, .add 27 27 1, .load 32 27, .add 31 27 1, .const 33 1, .const 34 0,
    .blt 34 32 (b + 12), .jmp (b + 21),
    .add 27 31 34, .load 27 27, .add 27 25 27, .load 27 27, .blt 27 1 (b + 18), .jmp (b + 19),
    .const 33 0, .add 34 34 1, .jmp (b + 10),
    .add 31 31 32, .blt 3 32 (b + 24), .jmp (b + 54),
    .blt 33 1 (b + 54), .blt 30 4 (b + 29), .blt 30 5 (b + 31), .add 26 26 1, .jmp (b + 54),
    .add 26 26 6, .jmp (b + 54), .add 26 26 4, .jmp (b + 54),
    -- X: [0, i]
    .add 27 31 1, .load 27 27, .add 28 25 27, .load 29 28, .sub 29 1 29, .store 28 29,
    .add 31 31 4, .jmp (b + 54),
    -- CNOT: [1, c, t]
    .add 27 31 1, .load 27 27, .add 27 25 27, .load 27 27, .add 28 31 4, .load 28 28,
    .add 28 25 28, .load 29 28, .add 29 29 27, .blt 29 4 (b + 52), .sub 29 29 4, .store 28 29,
    .add 31 31 5 ]

theorem gateCode_length (b : ℕ) : (gateCode b).length = 54 := rfl

/-- Registers a gate application may change (besides the state bits). -/
def GateFrame (a : ℕ) : Prop :=
  a ≠ 26 ∧ a ≠ 27 ∧ a ≠ 28 ∧ a ≠ 29 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 33 ∧ a ≠ 34

section gate
variable {O : Oracles} {P : Program} {b : ℕ}

theorem gateCode_X (hP : CodeAt P b (gateCode b)) (mem : ℕ → ℤ) (n G V i : ℕ) (φ : ℤ) (v : ℕ → ℕ)
    (h1 : mem 1 = 1) (h4 : mem 4 = 2)
    (h31 : mem 31 = G) (h25 : mem 25 = V) (h26 : mem 26 = φ) (hG : 64 ≤ G) (hV : 64 ≤ V)
    (hGV : ∀ l < n, G ≠ V + l ∧ G + 1 ≠ V + l)
    (hc0 : mem G = 0) (hc1 : mem (G + 1) = i) (hi : i < n)
    (hv : ∀ l < n, mem (V + l) = v l) (hvb : ∀ l < n, v l ≤ 1) :
    WP O P b mem (fun pc' mem' t => pc' = b + 54 ∧ mem' 31 = ((G + 2 : ℕ) : ℤ) ∧ mem' 26 = φ ∧
      (∀ l < n, mem' (V + l) = ((Function.update v i (1 - v i) l : ℕ) : ℤ)) ∧
      (∀ a, GateFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem a) ∧ t ≤ 12) := by
  have d1 : V + i ≠ 27 := by omega
  have d2 : V + i ≠ 28 := by omega
  have d3 : V + i ≠ 29 := by omega
  refine wp_load' (hP.get 0 rfl) h31 hc0 ?_
  refine wp_blt_t' (hP.get 1 rfl) (y := 1) upd_eq (by simp [Function.update_apply, h1]) (by norm_num) ?_
  refine wp_add' (hP.get 33 rfl) (x := (G : ℤ)) (y := 1) (by simp [Function.update_apply, h31])
    (by simp [Function.update_apply, h1]) (r := ((G + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 34 rfl) (v := (i : ℤ)) upd_eq (by simp [Function.update_apply, show G + 1 ≠ 27 by omega, hc1]) ?_
  refine wp_add' (hP.get 35 rfl) (x := (V : ℤ)) (y := (i : ℤ)) (by simp [Function.update_apply, h25])
    (by simp [Function.update_apply]) (r := ((V + i : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 36 rfl) (v := (v i : ℤ)) upd_eq
    (by simp [Function.update_apply, d1, d2, hv i hi]) ?_
  refine wp_sub' (hP.get 37 rfl) (x := 1) (y := (v i : ℤ)) (by simp [Function.update_apply, h1])
    upd_eq (r := ((1 - v i : ℕ) : ℤ)) (by have := hvb i hi; omega) ?_
  refine wp_store' (hP.get 38 rfl) (a := V + i) (by simp [Function.update_apply]) upd_eq ?_
  refine wp_add' (hP.get 39 rfl) (x := (G : ℤ)) (y := 2)
    (by simp [Function.update_apply, show (31:ℕ) ≠ V + i by omega, h31])
    (by simp [Function.update_apply, show (4:ℕ) ≠ V + i by omega, h4])
    (r := ((G + 2 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_jmp (hP.get 40 rfl) ?_
  refine WP.done ⟨rfl, by simp [Function.update_apply], ?_, ?_, ?_, by norm_num⟩
  · simp [Function.update_apply, show (26:ℕ) ≠ V + i by omega, h26]
  · intro l hl
    by_cases hli : l = i
    · rw [hli]; simp [Function.update_apply, show V + i ≠ 31 by omega]
    · have e : V + l ≠ V + i := by omega
      simp [Function.update_apply, e, hli, show V + l ≠ 27 by omega, show V + l ≠ 28 by omega,
        show V + l ≠ 29 by omega, show V + l ≠ 31 by omega, hv l hl]
  · rintro a ⟨a26, a27, a28, a29, a30, a31, a32, a33, a34⟩ aV
    simp [Function.update_apply, a27, a28, a29, a31, aV i hi]

theorem gateCode_CNOT (hP : CodeAt P b (gateCode b)) (mem : ℕ → ℤ) (n G V c t : ℕ) (φ : ℤ)
    (v : ℕ → ℕ)
    (h1 : mem 1 = 1) (h4 : mem 4 = 2) (h5 : mem 5 = 3)
    (h31 : mem 31 = G) (h25 : mem 25 = V) (h26 : mem 26 = φ) (hG : 64 ≤ G) (hV : 64 ≤ V)
    (hGV : ∀ l < n, G ≠ V + l ∧ G + 1 ≠ V + l ∧ G + 2 ≠ V + l)
    (hc0 : mem G = 1) (hc1 : mem (G + 1) = c) (hc2 : mem (G + 2) = t) (hc : c < n) (ht : t < n)
    (hct : c ≠ t)
    (hv : ∀ l < n, mem (V + l) = v l) (hvb : ∀ l < n, v l ≤ 1) :
    WP O P b mem (fun pc' mem' tt => pc' = b + 54 ∧ mem' 31 = ((G + 3 : ℕ) : ℤ) ∧ mem' 26 = φ ∧
      (∀ l < n, mem' (V + l) = ((Function.update v t ((v t + v c) % 2) l : ℕ) : ℤ)) ∧
      (∀ a, GateFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem a) ∧ tt ≤ 16) := by
  have hvc := hvb c hc; have hvt := hvb t ht
  refine wp_load' (hP.get 0 rfl) h31 hc0 ?_
  refine wp_blt_f' (hP.get 1 rfl) (y := 1) upd_eq (by simp [Function.update_apply, h1]) (by norm_num) ?_
  refine wp_blt_t' (hP.get 2 rfl) (y := 2) upd_eq (by simp [Function.update_apply, h4]) (by norm_num) ?_
  refine wp_add' (hP.get 41 rfl) (x := (G : ℤ)) (y := 1) (by simp [Function.update_apply, h31])
    (by simp [Function.update_apply, h1]) (r := ((G + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 42 rfl) (v := (c : ℤ)) upd_eq
    (by simp [Function.update_apply, show G + 1 ≠ 27 by omega, hc1]) ?_
  refine wp_add' (hP.get 43 rfl) (x := (V : ℤ)) (y := (c : ℤ)) (by simp [Function.update_apply, h25])
    upd_eq (r := ((V + c : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 44 rfl) (v := (v c : ℤ)) upd_eq
    (by simp [Function.update_apply, show V + c ≠ 27 by omega, hv c hc]) ?_
  refine wp_add' (hP.get 45 rfl) (x := (G : ℤ)) (y := 2) (by simp [Function.update_apply, h31])
    (by simp [Function.update_apply, h4]) (r := ((G + 2 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 46 rfl) (v := (t : ℤ)) upd_eq
    (by simp [Function.update_apply, show G + 2 ≠ 27 by omega, show G + 2 ≠ 28 by omega, hc2]) ?_
  refine wp_add' (hP.get 47 rfl) (x := (V : ℤ)) (y := (t : ℤ)) (by simp [Function.update_apply, h25])
    upd_eq (r := ((V + t : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 48 rfl) (v := (v t : ℤ)) upd_eq
    (by simp [Function.update_apply, show V + t ≠ 27 by omega, show V + t ≠ 28 by omega, hv t ht]) ?_
  refine wp_add' (hP.get 49 rfl) (x := (v t : ℤ)) (y := (v c : ℤ)) upd_eq
    (by simp [Function.update_apply]) rfl ?_
  by_cases hlt2 : v t + v c < 2
  · refine wp_blt_t' (hP.get 50 rfl) (y := 2) upd_eq (by simp [Function.update_apply, h4]) (by omega) ?_
    refine wp_store' (hP.get 52 rfl) (a := V + t) (by simp [Function.update_apply]) upd_eq ?_
    refine wp_add' (hP.get 53 rfl) (x := (G : ℤ)) (y := 3)
      (by simp [Function.update_apply, show (31:ℕ) ≠ V + t by omega, h31])
      (by simp [Function.update_apply, show (5:ℕ) ≠ V + t by omega, h5]) (r := ((G + 3 : ℕ) : ℤ))
      (by push_cast; ring) ?_
    refine WP.done ⟨rfl, by simp [Function.update_apply], ?_, ?_, ?_, by norm_num⟩
    · simp [Function.update_apply, show (26:ℕ) ≠ V + t by omega, h26]
    · intro l hl
      by_cases hlt : l = t
      · rw [hlt]; simp [Function.update_apply, show V + t ≠ 31 by omega]; omega
      · have e : V + l ≠ V + t := by omega
        simp [Function.update_apply, e, hlt, show V + l ≠ 27 by omega, show V + l ≠ 28 by omega,
          show V + l ≠ 29 by omega, show V + l ≠ 31 by omega, hv l hl]
    · rintro a ⟨a26, a27, a28, a29, a30, a31, a32, a33, a34⟩ aV
      simp [Function.update_apply, a27, a28, a29, a31, aV t ht]
  · refine wp_blt_f' (hP.get 50 rfl) (y := 2) upd_eq (by simp [Function.update_apply, h4]) (by omega) ?_
    refine wp_sub' (hP.get 51 rfl) (y := 2) upd_eq (by simp [Function.update_apply, h4]) rfl ?_
    refine wp_store' (hP.get 52 rfl) (a := V + t) (by simp [Function.update_apply]) upd_eq ?_
    refine wp_add' (hP.get 53 rfl) (x := (G : ℤ)) (y := 3)
      (by simp [Function.update_apply, show (31:ℕ) ≠ V + t by omega, h31])
      (by simp [Function.update_apply, show (5:ℕ) ≠ V + t by omega, h5]) (r := ((G + 3 : ℕ) : ℤ))
      (by push_cast; ring) ?_
    refine WP.done ⟨rfl, by simp [Function.update_apply], ?_, ?_, ?_, by norm_num⟩
    · simp [Function.update_apply, show (26:ℕ) ≠ V + t by omega, h26]
    · intro l hl
      by_cases hlt : l = t
      · rw [hlt]; simp [Function.update_apply, show V + t ≠ 31 by omega]; omega
      · have e : V + l ≠ V + t := by omega
        simp [Function.update_apply, e, hlt, show V + l ≠ 27 by omega, show V + l ≠ 28 by omega,
          show V + l ≠ 29 by omega, show V + l ≠ 31 by omega, hv l hl]
    · rintro a ⟨a26, a27, a28, a29, a30, a31, a32, a33, a34⟩ aV
      simp [Function.update_apply, a27, a28, a29, a31, aV t ht]

/-- Phase increment of a diagonal gate with `q`, weight `k`, all qubits of its support set or not. -/
def diagPh (q k : ℕ) (allOnes : Prop) [Decidable allOnes] : ℕ :=
  if k = 0 then 0 else if allOnes then (if q < 2 then 4 else if q < 3 then 2 else 1) else 0

theorem gateCode_Dloop (hP : CodeAt P b (gateCode b)) (mem : ℕ → ℤ) (n G V k q : ℕ) (al v : ℕ → ℕ)
    (h1 : mem 1 = 1) (h25 : mem 25 = V) (hG : 64 ≤ G) (hV : 64 ≤ V)
    (hGV : ∀ l < n, ∀ j < k, G + 3 + j ≠ V + l)
    (hal : ∀ j < k, mem (G + 3 + j) = al j) (halb : ∀ j < k, al j < n)
    (hv : ∀ l < n, mem (V + l) = v l) (hvb : ∀ l < n, v l ≤ 1) :
    ∀ j m, (j ≤ k ∧ m 34 = ((k - j : ℕ) : ℤ) ∧
        m 33 = (if ∀ l < k - j, v (al l) = 1 then 1 else 0) ∧ m 31 = ((G + 3 : ℕ) : ℤ) ∧
        m 32 = (k : ℤ) ∧ m 30 = (q : ℤ) ∧ ∀ a, a ≠ 27 → a ≠ 33 → a ≠ 34 → a ≠ 30 → a ≠ 31 → a ≠ 32 → m a = mem a) →
      WP O P (b + 10) m (fun pc' mem' tt => (pc' = b + 21 ∧
        mem' 33 = (if ∀ l < k, v (al l) = 1 then 1 else 0) ∧ mem' 31 = ((G + 3 : ℕ) : ℤ) ∧
        mem' 32 = (k : ℤ) ∧ mem' 30 = (q : ℤ) ∧
        ∀ a, a ≠ 27 → a ≠ 33 → a ≠ 34 → a ≠ 30 → a ≠ 31 → a ≠ 32 → mem' a = mem a) ∧
        tt ≤ j * 9 + 2) := by
  apply wp_loop _ _ 9 2
  · rintro j m ⟨hj, m34, m33, m31, m32, m30, mfr⟩
    have hi : k - (j + 1) < k := by omega
    set i := k - (j + 1) with hi_def
    have r1 : m 1 = 1 := by rw [mfr 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
    have r25 : m 25 = V := by rw [mfr 25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h25]
    have ra : m (G + 3 + i) = al i := by
      rw [mfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hal i hi]
    have hali := halb i hi
    have rv : m (V + al i) = v (al i) := by
      rw [mfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hv _ hali]
    have hvai := hvb _ hali
    refine wp_blt_t' (hP.get 10 rfl) m34 m32 (by omega) ?_
    refine wp_add' (hP.get 12 rfl) m31 m34 (r := ((G + 3 + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 13 rfl) (v := (al i : ℤ)) upd_eq
      (by simp [Function.update_apply, show G + 3 + i ≠ 27 by omega, ra]) ?_
    refine wp_add' (hP.get 14 rfl) (x := (V : ℤ)) (y := (al i : ℤ)) (by simp [Function.update_apply, r25])
      upd_eq (r := ((V + al i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 15 rfl) (v := (v (al i) : ℤ)) upd_eq
      (by simp [Function.update_apply, show V + al i ≠ 27 by omega, rv]) ?_
    have hn : k - j = i + 1 := by omega
    by_cases hz : v (al i) = 0
    · refine wp_blt_t' (hP.get 16 rfl) (y := 1) upd_eq (by simp [Function.update_apply, r1]) (by omega) ?_
      refine wp_const (hP.get 18 rfl) (by norm_num) ?_
      refine wp_add' (hP.get 19 rfl) (x := (i : ℤ)) (y := 1) (by simp [Function.update_apply, m34])
        (by simp [Function.update_apply, r1]) rfl ?_
      refine wp_jmp (hP.get 20 rfl) ?_
      refine WP.done ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [Function.update_apply]; omega
      · simp [Function.update_apply]
        rw [hn]; exact ⟨i, by omega, by omega⟩
      · simp [Function.update_apply, m31]
      · simp [Function.update_apply, m32]
      · simp [Function.update_apply, m30]
      · intro a a27 a33 a34 a30 a31 a32
        simp [Function.update_apply, a27, a33, a34, mfr a a27 a33 a34 a30 a31 a32]
    · refine wp_blt_f' (hP.get 16 rfl) (y := 1) upd_eq (by simp [Function.update_apply, r1]) (by omega) ?_
      refine wp_jmp (hP.get 17 rfl) ?_
      refine wp_add' (hP.get 19 rfl) (x := (i : ℤ)) (y := 1) (by simp [Function.update_apply, m34])
        (by simp [Function.update_apply, r1]) rfl ?_
      refine wp_jmp (hP.get 20 rfl) ?_
      refine WP.done ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [Function.update_apply]; omega
      · simp [Function.update_apply, m33]
        rw [hn]
        have h1' : v (al i) = 1 := by omega
        by_cases hall : ∀ l < i, v (al l) = 1
        · rw [if_pos hall, if_pos]
          intro l hl; by_cases hli : l = i
          · rw [hli]; exact h1'
          · exact hall l (by omega)
        · rw [if_neg hall, if_neg]
          intro hc; exact hall (fun l hl => hc l (by omega))
      · simp [Function.update_apply, m31]
      · simp [Function.update_apply, m32]
      · simp [Function.update_apply, m30]
      · intro a a27 a33 a34 a30 a31 a32
        simp [Function.update_apply, a27, a34, mfr a a27 a33 a34 a30 a31 a32]
  · rintro m ⟨hj, m34, m33, m31, m32, m30, mfr⟩
    refine wp_blt_f' (hP.get 10 rfl) m34 m32 (by simp) ?_
    refine wp_jmp (hP.get 11 rfl) ?_
    exact WP.done ⟨⟨rfl, by simpa using m33, m31, m32, m30, mfr⟩, by omega⟩

theorem gateCode_Diag (hP : CodeAt P b (gateCode b)) (mem : ℕ → ℤ) (n G V q k : ℕ) (φ : ℤ)
    (al v : ℕ → ℕ)
    (h1 : mem 1 = 1) (h3 : mem 3 = 0) (h4 : mem 4 = 2) (h5 : mem 5 = 3) (h6 : mem 6 = 4)
    (h31 : mem 31 = G) (h25 : mem 25 = V) (h26 : mem 26 = φ) (hG : 64 ≤ G) (hV : 64 ≤ V)
    (hGV : ∀ l < n, ∀ j < k + 3, G + j ≠ V + l)
    (hc0 : mem G = 2) (hc1 : mem (G + 1) = q) (hc2 : mem (G + 2) = k)
    (hal : ∀ j < k, mem (G + 3 + j) = al j) (halb : ∀ j < k, al j < n)
    (hv : ∀ l < n, mem (V + l) = v l) (hvb : ∀ l < n, v l ≤ 1) :
    WP O P b mem (fun pc' mem' tt => pc' = b + 54 ∧ mem' 31 = ((G + 3 + k : ℕ) : ℤ) ∧
      mem' 26 = φ + (diagPh q k (∀ l < k, v (al l) = 1) : ℕ) ∧
      (∀ l < n, mem' (V + l) = (v l : ℤ)) ∧
      (∀ a, GateFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem a) ∧ tt ≤ 9 * k + 24) := by
  refine wp_load' (hP.get 0 rfl) h31 hc0 ?_
  refine wp_blt_f' (hP.get 1 rfl) (y := 1) upd_eq (by simp [Function.update_apply, h1]) (by norm_num) ?_
  refine wp_blt_f' (hP.get 2 rfl) (y := 2) upd_eq (by simp [Function.update_apply, h4]) (by norm_num) ?_
  refine wp_add' (hP.get 3 rfl) (x := (G : ℤ)) (y := 1) (by simp [Function.update_apply, h31])
    (by simp [Function.update_apply, h1]) (r := ((G + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 4 rfl) (v := (q : ℤ)) upd_eq
    (by simp [Function.update_apply, show G + 1 ≠ 27 by omega, hc1]) ?_
  refine wp_add' (hP.get 5 rfl) (x := ((G + 1 : ℕ) : ℤ)) (y := 1) (by simp [Function.update_apply])
    (by simp [Function.update_apply, h1]) (r := ((G + 2 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 6 rfl) (v := (k : ℤ)) upd_eq
    (by simp [Function.update_apply, show G + 2 ≠ 27 by omega, show G + 2 ≠ 30 by omega, hc2]) ?_
  refine wp_add' (hP.get 7 rfl) (x := ((G + 2 : ℕ) : ℤ)) (y := 1) (by simp [Function.update_apply])
    (by simp [Function.update_apply, h1]) (r := ((G + 3 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_const (hP.get 8 rfl) (by norm_num) ?_
  refine wp_const (hP.get 9 rfl) (by norm_num) ?_
  refine (gateCode_Dloop hP mem n G V k q al v h1 h25 hG hV (fun l hl j hj => by have := hGV l hl (j + 3) (by omega); omega)
    hal halb hv hvb k _ ⟨le_refl _, by simp, by simp [Function.update_apply],
      by simp [Function.update_apply], by simp [Function.update_apply], by simp [Function.update_apply],
      fun a a27 a33 a34 a30 a31 a32 => by simp [Function.update_apply, a27, a33, a34, a30, a31, a32]⟩).bind ?_
  rintro pc1 m1 t1 ⟨⟨rfl, m33, m31, m32, m30, mfr⟩, ht1⟩
  have r3 : m1 3 = 0 := by rw [mfr 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h3]
  have r1 : m1 1 = 1 := by rw [mfr 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h1]
  have r4 : m1 4 = 2 := by rw [mfr 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h4]
  have r5 : m1 5 = 3 := by rw [mfr 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h5]
  have r6 : m1 6 = 4 := by rw [mfr 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6]
  have r26 : m1 26 = φ := by rw [mfr 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h26]
  have rV : ∀ l < n, m1 (V + l) = v l := fun l hl => by
    rw [mfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hv l hl]
  have frm : ∀ a, GateFrame a → (∀ l < n, a ≠ V + l) → m1 a = mem a := by
    rintro a ⟨a26, a27, a28, a29, a30, a31, a32, a33, a34⟩ _; exact mfr a a27 a33 a34 a30 a31 a32
  refine wp_add' (hP.get 21 rfl) m31 m32 (r := ((G + 3 + k : ℕ) : ℤ)) (by push_cast; ring) ?_
  have r31 : ∀ (mm : ℕ → ℤ), Function.update m1 31 (((G + 3 + k : ℕ) : ℤ)) = mm →
      mm 31 = ((G + 3 + k : ℕ) : ℤ) := by rintro mm rfl; simp
  by_cases hk0 : k = 0
  · refine wp_blt_f' (hP.get 22 rfl) (x := 0) (y := (k : ℤ)) (by simp [Function.update_apply, r3])
      (by simp [Function.update_apply, m32]) (by omega) ?_
    refine wp_jmp (hP.get 23 rfl) ?_
    refine WP.done ⟨rfl, by simp, ?_, fun l hl => by simp [Function.update_apply, show V + l ≠ 31 by omega, rV l hl],
      fun a ha haV => by simp [Function.update_apply, ha.2.2.2.2.2.1, frm a ha haV], by omega⟩
    simp [Function.update_apply, r26, diagPh, hk0]
  · refine wp_blt_t' (hP.get 22 rfl) (x := 0) (y := (k : ℤ)) (by simp [Function.update_apply, r3])
      (by simp [Function.update_apply, m32]) (by omega) ?_
    by_cases hall : ∀ l < k, v (al l) = 1
    · rw [if_pos hall] at m33
      refine wp_blt_f' (hP.get 24 rfl) (x := 1) (y := 1) (by simp [Function.update_apply, m33])
        (by simp [Function.update_apply, r1]) (by norm_num) ?_
      by_cases hq1 : q < 2
      · refine wp_blt_t' (hP.get 25 rfl) (x := (q : ℤ)) (y := 2) (by simp [Function.update_apply, m30])
          (by simp [Function.update_apply, r4]) (by omega) ?_
        refine wp_add' (hP.get 29 rfl) (x := φ) (y := 4) (by simp [Function.update_apply, r26])
          (by simp [Function.update_apply, r6]) (r := φ + ((4 : ℕ) : ℤ)) (by norm_num) ?_
        refine wp_jmp (hP.get 30 rfl) ?_
        refine WP.done ⟨rfl, by simp, by rw [diagPh, if_neg hk0, if_pos hall, if_pos hq1]; simp, fun l hl => by
          simp [Function.update_apply, show V + l ≠ 31 by omega, show V + l ≠ 26 by omega, rV l hl],
          fun a ha haV => by simp [Function.update_apply, ha.1, ha.2.2.2.2.2.1, frm a ha haV], by omega⟩
      · refine wp_blt_f' (hP.get 25 rfl) (x := (q : ℤ)) (y := 2) (by simp [Function.update_apply, m30])
          (by simp [Function.update_apply, r4]) (by omega) ?_
        by_cases hq2 : q < 3
        · refine wp_blt_t' (hP.get 26 rfl) (x := (q : ℤ)) (y := 3) (by simp [Function.update_apply, m30])
            (by simp [Function.update_apply, r5]) (by omega) ?_
          refine wp_add' (hP.get 31 rfl) (x := φ) (y := 2) (by simp [Function.update_apply, r26])
            (by simp [Function.update_apply, r4]) (r := φ + ((2 : ℕ) : ℤ)) (by norm_num) ?_
          refine wp_jmp (hP.get 32 rfl) ?_
          refine WP.done ⟨rfl, by simp, by rw [diagPh, if_neg hk0, if_pos hall, if_neg hq1, if_pos hq2]; simp, fun l hl => by
            simp [Function.update_apply, show V + l ≠ 31 by omega, show V + l ≠ 26 by omega, rV l hl],
            fun a ha haV => by simp [Function.update_apply, ha.1, ha.2.2.2.2.2.1, frm a ha haV], by omega⟩
        · refine wp_blt_f' (hP.get 26 rfl) (x := (q : ℤ)) (y := 3) (by simp [Function.update_apply, m30])
            (by simp [Function.update_apply, r5]) (by omega) ?_
          refine wp_add' (hP.get 27 rfl) (x := φ) (y := 1) (by simp [Function.update_apply, r26])
            (by simp [Function.update_apply, r1]) (r := φ + ((1 : ℕ) : ℤ)) (by norm_num) ?_
          refine wp_jmp (hP.get 28 rfl) ?_
          refine WP.done ⟨rfl, by simp, by rw [diagPh, if_neg hk0, if_pos hall, if_neg hq1, if_neg hq2]; simp, fun l hl => by
            simp [Function.update_apply, show V + l ≠ 31 by omega, show V + l ≠ 26 by omega, rV l hl],
            fun a ha haV => by simp [Function.update_apply, ha.1, ha.2.2.2.2.2.1, frm a ha haV], by omega⟩
    · rw [if_neg hall] at m33
      refine wp_blt_t' (hP.get 24 rfl) (x := 0) (y := 1) (by simp [Function.update_apply, m33])
        (by simp [Function.update_apply, r1]) (by norm_num) ?_
      refine WP.done ⟨rfl, by simp, ?_, fun l hl => by simp [Function.update_apply, show V + l ≠ 31 by omega, rV l hl],
        fun a ha haV => by simp [Function.update_apply, ha.2.2.2.2.2.1, frm a ha haV], by omega⟩
      simp [Function.update_apply, r26, diagPh, hk0, hall]

end gate

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-! ## Lists stored in memory -/

/-- The list `l` sits in memory from address `a` on. -/
def ListAt (mem : ℕ → ℤ) (a : ℕ) (l : List ℤ) : Prop :=
  ∀ j (h : j < l.length), mem (a + j) = l[j]

theorem ListAt.append {mem : ℕ → ℤ} {a : ℕ} {l1 l2 : List ℤ} :
    ListAt mem a (l1 ++ l2) ↔ ListAt mem a l1 ∧ ListAt mem (a + l1.length) l2 := by
  constructor
  · intro h
    refine ⟨fun j hj => by rw [h j (by simp; omega), List.getElem_append_left hj], fun j hj => ?_⟩
    rw [add_assoc, h (l1.length + j) (by simp; omega), List.getElem_append_right (by omega)]
    simp
  · rintro ⟨h1, h2⟩ j hj
    by_cases hj1 : j < l1.length
    · rw [h1 j hj1, List.getElem_append_left hj1]
    · have := h2 (j - l1.length) (by simp at hj; omega)
      rw [show a + l1.length + (j - l1.length) = a + j by omega] at this
      rw [this, List.getElem_append_right (by omega)]

theorem ListAt.cons {mem : ℕ → ℤ} {a : ℕ} {x : ℤ} {l : List ℤ} :
    ListAt mem a (x :: l) ↔ mem a = x ∧ ListAt mem (a + 1) l := by
  have := @ListAt.append mem a [x] l
  simp only [List.singleton_append] at this
  rw [this]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by simpa using h1 0 (by simp), by simpa using h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun j hj => by simp at hj; subst hj; simpa using h1, by simpa using h2⟩

theorem ListAt.frame {mem mem' : ℕ → ℤ} {a : ℕ} {l : List ℤ} (h : ListAt mem a l)
    (hf : ∀ j < l.length, mem' (a + j) = mem (a + j)) : ListAt mem' a l :=
  fun j hj => by rw [hf j hj, h j hj]

theorem flatMap_single_eq_map {α β : Type} (f : α → β) (l : List α) :
    (l.flatMap fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

/-! ## RAM-level semantics of gates -/

/-- State update of a gate on bit strings stored as `ℕ`-valued functions. -/
def gAct {n : ℕ} : Gate n → (ℕ → ℕ) → (ℕ → ℕ)
  | .X i, v => Function.update v i (1 - v i)
  | .CNOT c t, v => Function.update v t ((v t + v c) % 2)
  | .Diag _ _, v => v

/-- Phase increment (exponent of `ζ`) of a gate. -/
def gPh {n : ℕ} : Gate n → (ℕ → ℕ) → ℕ
  | .X _, _ => 0
  | .CNOT _ _, _ => 0
  | .Diag q a, v => diagPh q a.card (∀ j ∈ a, v j = 1)

theorem diagPh_congr (q k : ℕ) {P P' : Prop} [Decidable P] [Decidable P'] (h : P ↔ P') :
    diagPh q k P = diagPh q k P' := by
  unfold diagPh; by_cases hP : P
  · have : P' := h.1 hP; simp [hP, this]
  · have : ¬ P' := fun h' => hP (h.2 h'); simp [hP, this]

/-- Well-formedness used by the gate block: `CNOT` with distinct qubits. -/
def gateWF {n : ℕ} : Gate n → Prop
  | .X _ => True
  | .CNOT c t => c ≠ t
  | .Diag _ _ => True

theorem encGate_length_le {n : ℕ} (g : Gate n) : 2 ≤ (encGate g).length := by
  cases g <;> simp [encGate]

section gate
variable {O : Oracles} {P : Program} {b : ℕ}

theorem gateCode_spec (hP : CodeAt P b (gateCode b)) (mem : ℕ → ℤ) (n G V : ℕ) (φ : ℤ) (g : Gate n)
    (v : ℕ → ℕ) (hg : gateWF g)
    (h1 : mem 1 = 1) (h3 : mem 3 = 0) (h4 : mem 4 = 2) (h5 : mem 5 = 3) (h6 : mem 6 = 4)
    (h31 : mem 31 = G) (h25 : mem 25 = V) (h26 : mem 26 = φ) (hG : 64 ≤ G) (hV : 64 ≤ V)
    (hGV : G + (encGate g).length ≤ V ∨ V + n ≤ G)
    (henc : ListAt mem G (encGate g))
    (hv : ∀ l < n, mem (V + l) = v l) (hvb : ∀ l < n, v l ≤ 1) :
    WP O P b mem (fun pc' mem' tt => pc' = b + 54 ∧ mem' 31 = ((G + (encGate g).length : ℕ) : ℤ) ∧
      mem' 26 = φ + (gPh g v : ℕ) ∧
      (∀ l < n, mem' (V + l) = (gAct g v l : ℤ)) ∧
      (∀ a, GateFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem a) ∧
      tt ≤ 9 * (encGate g).length + 24) := by
  cases g with
  | X i =>
    have h0 := henc 0 (by simp [encGate]); have h1' := henc 1 (by simp [encGate])
    simp [encGate] at h0 h1'
    refine (gateCode_X hP mem n G V i φ v h1 h4 h31 h25 h26 hG hV
      (fun l hl => by simp [encGate] at hGV; omega) h0 h1' i.2 hv hvb).mono ?_
    rintro pc' mem' t ⟨rfl, m31, m26, mV, mfr, ht⟩
    exact ⟨rfl, by simpa [encGate] using m31, by simpa [gPh] using m26, fun l hl => by simpa [gAct] using mV l hl,
      mfr, by simp [encGate]; omega⟩
  | CNOT c t =>
    have h0 := henc 0 (by simp [encGate]); have h1' := henc 1 (by simp [encGate])
    have h2' := henc 2 (by simp [encGate])
    simp [encGate] at h0 h1' h2'
    have hct : (c : ℕ) ≠ t := fun h => hg (Fin.ext h)
    refine (gateCode_CNOT hP mem n G V c t φ v h1 h4 h5 h31 h25 h26 hG hV
      (fun l hl => by simp [encGate] at hGV; omega) h0 h1' h2' c.2 t.2 hct hv hvb).mono ?_
    rintro pc' mem' tt ⟨rfl, m31, m26, mV, mfr, ht⟩
    exact ⟨rfl, by simpa [encGate] using m31, by simpa [gPh] using m26, fun l hl => by simpa [gAct] using mV l hl,
      mfr, by simp [encGate]; omega⟩
  | Diag q a =>
    have h0 := henc 0 (by simp [encGate]); have h1' := henc 1 (by simp [encGate])
    have h2' := henc 2 (by simp [encGate])
    simp [encGate] at h0 h1' h2'
    set sl := a.sort (· ≤ ·) with hsl
    have hlen : sl.length = a.card := Finset.length_sort _
    let al : ℕ → ℕ := fun j => if h : j < sl.length then ((sl[j] : Fin n) : ℕ) else 0
    have hal : ∀ j < a.card, mem (G + 3 + j) = al j := by
      intro j hj
      have henc' : ListAt mem G ([2, (q : ℤ), (a.card : ℤ)] ++ sl.map (fun j : Fin n => ((j : ℕ) : ℤ))) := by
        simp only [encGate] at henc; simp [flatMap_single_eq_map, List.map_map] at henc
        exact henc
      have hA := (ListAt.append.1 henc').2 j (by simp; omega)
      simp only [List.length_cons, List.length_nil, List.getElem_map] at hA
      rw [show G + 3 + j = G + (0 + 1 + 1 + 1) + j by omega, hA]
      simp [al, show j < sl.length by omega]
    have halb : ∀ j < a.card, al j < n := by
      intro j hj; simp only [al, show j < sl.length by omega, dite_true]; exact (sl[j]).2
    have hiff : (∀ l < a.card, v (al l) = 1) ↔ (∀ j ∈ a, v j = 1) := by
      constructor
      · intro h j hj
        have hm : j ∈ sl := (Finset.mem_sort _).2 hj
        obtain ⟨l, hl, hle⟩ := List.getElem_of_mem hm
        have := h l (by omega)
        simp only [al, hl, dite_true, hle] at this
        exact this
      · intro h l hl
        simp only [al, show l < sl.length by omega, dite_true]
        exact h _ ((Finset.mem_sort _).1 (List.getElem_mem _))
    refine (gateCode_Diag hP mem n G V q a.card φ al v h1 h3 h4 h5 h6 h31 h25 h26 hG hV
      (fun l hl j hj => by simp [encGate] at hGV; omega) h0 h1' h2' hal halb hv hvb).mono ?_
    rintro pc' mem' tt ⟨rfl, m31, m26, mV, mfr, ht⟩
    refine ⟨rfl, by rw [m31]; simp [encGate]; ring, ?_, fun l hl => by simpa [gAct] using mV l hl,
      mfr, by simp [encGate]; omega⟩
    rw [m26, gPh, diagPh_congr q a.card hiff]

end gate

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

theorem ListAt.flatten {mem : ℕ → ℤ} {a : ℕ} {ls : List (List ℤ)} (h : ListAt mem a ls.flatten) :
    ∀ i (hi : i < ls.length), ListAt mem (a + ((ls.take i).map List.length).sum) ls[i] := by
  induction ls generalizing a with
  | nil => intro i hi; simp at hi
  | cons l ls ih =>
    intro i hi
    rw [List.flatten_cons, ListAt.append] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := ih h.2 i (by simpa using hi)
      simpa [List.take_succ_cons, add_assoc] using this

/-- `x` as an `ℕ`-valued bit function. -/
def bitN {n : ℕ} (x : Bits n) (i : ℕ) : ℕ := if h : i < n then (x ⟨i, h⟩).val else 0

theorem bitN_le {n : ℕ} (x : Bits n) (i : ℕ) : bitN x i ≤ 1 := by
  unfold bitN; split_ifs
  · have := ZMod.val_lt (x ⟨i, by assumption⟩); omega
  · omega

/-- RAM-level action of a Pauli string on (phase, bits). -/
def pStep {n : ℕ} (p : PauliString n) (st : ℤ × (ℕ → ℕ)) : ℤ × (ℕ → ℕ) :=
  (st.1 + 2 * (p.phase.val : ℤ) + 4 * (zcnt (bitN p.z) st.2 n : ℤ), fun i => (st.2 i + bitN p.x i) % 2)

/-- RAM-level action of a gate. -/
def gStep {n : ℕ} (g : Gate n) (st : ℤ × (ℕ → ℕ)) : ℤ × (ℕ → ℕ) :=
  (st.1 + (gPh g st.2 : ℤ), gAct g st.2)

/-- RAM-level action of a layer (gates in list order). -/
def layStep {n : ℕ} (L : Layer n) (st : ℤ × (ℕ → ℕ)) : ℤ × (ℕ → ℕ) :=
  L.foldl (fun s g => gStep g s) st

/-- Fault `j` of a configuration (identity beyond range). -/
def eAt {n T : ℕ} (e : FaultConfig n T) (j : ℕ) : PauliString n :=
  if h : j < T + 1 then e ⟨j, h⟩ else ⟨0, 0, 0⟩

/-- Step `j` of the noisy circuit: layer `j - 1` (if `j > 0`), then fault `j`. -/
def circStep {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (j : ℕ) (st : ℤ × (ℕ → ℕ)) :
    ℤ × (ℕ → ℕ) :=
  pStep (eAt e j) (if j = 0 then st else layStep (layerAt C (j - 1)) st)

/-- The first `j` steps of the noisy circuit. -/
def circPre {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (j : ℕ) (st : ℤ × (ℕ → ℕ)) :
    ℤ × (ℕ → ℕ) :=
  (List.range j).foldl (fun s i => circStep C e i s) st

theorem circPre_succ {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (j : ℕ) (st : ℤ × (ℕ → ℕ)) :
    circPre C e (j + 1) st = circStep C e j (circPre C e j st) := by
  simp [circPre, List.range_succ, List.foldl_append]

theorem layStep_take_succ {n : ℕ} (L : Layer n) (i : ℕ) (hi : i < L.length) (st : ℤ × (ℕ → ℕ)) :
    layStep (L.take (i + 1)) st = gStep L[i] (layStep (L.take i) st) := by
  rw [layStep, layStep, List.take_succ_eq_append_getElem hi, List.foldl_append]
  rfl

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-! ## Block: the noisy circuit `U_e` (faults interleaved with the layers)

Registers: `31` = pointer into the circuit encoding, `24` = pointer to the current fault,
`25`/`26` state base / phase, `8` = `2n+1`; `35` = `T`, `36` = step `j`, `37` = gates of the
current layer, `38` = gate index. -/
def circCode (c : ℕ) : List Instr :=
  [ .load 35 31, .add 31 31 1, .const 36 0, .blt 35 36 (c + 101), .blt 3 36 (c + 6), .jmp (c + 67),
    .load 37 31, .add 31 31 1, .const 38 0, .blt 38 37 (c + 11), .jmp (c + 67) ] ++
  gateCode (c + 11) ++ [ .add 38 38 1, .jmp (c + 9) ] ++ pauliCode (c + 67) ++
  [ .add 24 24 8, .add 36 36 1, .jmp (c + 3) ]

theorem circCode_length (c : ℕ) : (circCode c).length = 101 := rfl

theorem circCode_gate {P : Program} {c : ℕ} (hP : CodeAt P c (circCode c)) :
    CodeAt P (c + 11) (gateCode (c + 11)) := by
  have h := hP.append_right (c1 := [ .load 35 31, .add 31 31 1, .const 36 0, .blt 35 36 (c + 101),
    .blt 3 36 (c + 6), .jmp (c + 67), .load 37 31, .add 31 31 1, .const 38 0, .blt 38 37 (c + 11),
    .jmp (c + 67) ])
  exact h.append_left

theorem circCode_pauli {P : Program} {c : ℕ} (hP : CodeAt P c (circCode c)) :
    CodeAt P (c + 67) (pauliCode (c + 67)) := by
  have h := hP.append_right (c1 := [ .load 35 31, .add 31 31 1, .const 36 0, .blt 35 36 (c + 101),
    .blt 3 36 (c + 6), .jmp (c + 67), .load 37 31, .add 31 31 1, .const 38 0, .blt 38 37 (c + 11),
    .jmp (c + 67) ])
  have h2 := h.append_right (c1 := gateCode (c + 11))
  have h3 := h2.append_right (c1 := [ .add 38 38 1, .jmp (c + 9) ])
  have h4 := h3.append_left (c1 := pauliCode (c + 67)) (c2 := [ .add 24 24 8, .add 36 36 1, .jmp (c + 3) ])
  have e : c + [Instr.load 35 31, Instr.add 31 31 1, Instr.const 36 0, Instr.blt 35 36 (c + 101),
    Instr.blt 3 36 (c + 6), Instr.jmp (c + 67), Instr.load 37 31, Instr.add 31 31 1, Instr.const 38 0,
    Instr.blt 38 37 (c + 11), Instr.jmp (c + 67)].length + (gateCode (c + 11)).length +
    [Instr.add 38 38 1, Instr.jmp (c + 9)].length = c + 67 := by
    simp only [List.length_cons, List.length_nil, gateCode_length]
  rw [e] at h4; exact h4

/-- Offset of gate `i` inside the gate list of a layer encoding. -/
def gateOff {n : ℕ} (L : Layer n) (i : ℕ) : ℕ := ((L.take i).map (fun g => (encGate g).length)).sum

theorem gateOff_succ {n : ℕ} (L : Layer n) (i : ℕ) (hi : i < L.length) :
    gateOff L (i + 1) = gateOff L i + (encGate L[i]).length := by
  rw [gateOff, gateOff, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append]
  simp

theorem gateOff_mono {n : ℕ} (L : Layer n) {i j : ℕ} (h : i ≤ j) : gateOff L i ≤ gateOff L j := by
  unfold gateOff
  exact ((List.take_sublist_take_left h).map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem listAt_flatten_gate {mem : ℕ → ℤ} {n Lst : ℕ} {L : Layer n} (h : ListAt mem Lst ((L.map encGate).flatten))
    (i : ℕ) (hi : i < L.length) : ListAt mem (Lst + gateOff L i) (encGate L[i]) := by
  have := h.flatten i (by simpa using hi)
  rw [← List.map_take, List.map_map] at this
  simpa [gateOff, Function.comp_def] using this

theorem encGate_length_le' {n : ℕ} (g : Gate n) : (encGate g).length ≤ n + 3 := by
  cases g with
  | X i => simp [encGate]
  | CNOT c t => simp [encGate]
  | Diag q a => simp [encGate]; have := Finset.card_le_univ a; simp at this; omega

theorem gStep_bits {n : ℕ} (g : Gate n) (st : ℤ × (ℕ → ℕ)) (h : ∀ l < n, st.2 l ≤ 1) :
    ∀ l < n, (gStep g st).2 l ≤ 1 := by
  intro l hl
  cases g with
  | X i =>
    simp only [gStep, gAct]
    by_cases hli : l = i
    · subst hli; simp
    · rw [Function.update_of_ne hli]; exact h l hl
  | CNOT c t =>
    simp only [gStep, gAct]
    by_cases hlt : l = t
    · subst hlt; simp; omega
    · rw [Function.update_of_ne hlt]; exact h l hl
  | Diag q a => exact h l hl

theorem layStep_bits {n : ℕ} (L : Layer n) : ∀ (st : ℤ × (ℕ → ℕ)), (∀ l < n, st.2 l ≤ 1) →
    ∀ l < n, (layStep L st).2 l ≤ 1 := by
  induction L with
  | nil => intro st h; simpa [layStep] using h
  | cons g L ih =>
    intro st h
    have := ih (gStep g st) (gStep_bits g st h)
    simpa [layStep] using this

theorem pStep_bits {n : ℕ} (p : PauliString n) (st : ℤ × (ℕ → ℕ)) :
    ∀ l < n, (pStep p st).2 l ≤ 1 := by
  intro l hl; simp only [pStep]; omega

/-- Registers the circuit block may change (besides the state bits). -/
def CircFrame (a : ℕ) : Prop := a ≠ 19 ∧ a ≠ 20 ∧ a ≠ 21 ∧ a ≠ 22 ∧ a ≠ 23 ∧ a ≠ 24 ∧
  a ≠ 26 ∧ a ≠ 27 ∧ a ≠ 28 ∧ a ≠ 29 ∧ a ≠ 30 ∧ a ≠ 31 ∧ a ≠ 32 ∧ a ≠ 33 ∧ a ≠ 34 ∧ a ≠ 35 ∧
  a ≠ 36 ∧ a ≠ 37 ∧ a ≠ 38

theorem CircFrame.of_lt {a : ℕ} (h : 38 < a) : CircFrame a := by
  unfold CircFrame; omega

section circ
variable {O : Oracles} {P : Program} {c : ℕ}

theorem circCode_gloop (hP : CodeAt P c (circCode c)) (mem0 : ℕ → ℤ) (n V Lst : ℕ) (L : Layer n)
    (st : ℤ × (ℕ → ℕ)) (hV : 64 ≤ V) (hL : 64 ≤ Lst)
    (hWF : ∀ g ∈ L, gateWF g)
    (h1 : mem0 1 = 1) (h3 : mem0 3 = 0) (h4 : mem0 4 = 2) (h5 : mem0 5 = 3) (h6 : mem0 6 = 4)
    (h25 : mem0 25 = V)
    (hdisj : Lst + gateOff L L.length ≤ V ∨ V + n ≤ Lst)
    (henc : ListAt mem0 Lst ((L.map encGate).flatten))
    (hstb : ∀ l < n, st.2 l ≤ 1) :
    ∀ j m, (j ≤ L.length ∧ m 38 = ((L.length - j : ℕ) : ℤ) ∧ m 37 = (L.length : ℤ) ∧
        m 31 = ((Lst + gateOff L (L.length - j) : ℕ) : ℤ) ∧
        m 26 = (layStep (L.take (L.length - j)) st).1 ∧
        (∀ l < n, m (V + l) = ((layStep (L.take (L.length - j)) st).2 l : ℤ)) ∧
        ∀ a, GateFrame a → a ≠ 38 → (∀ l < n, a ≠ V + l) → m a = mem0 a) →
      WP O P (c + 9) m (fun pc' mem' tt => (pc' = c + 67 ∧ mem' 31 = ((Lst + gateOff L L.length : ℕ) : ℤ) ∧
        mem' 26 = (layStep L st).1 ∧ (∀ l < n, mem' (V + l) = ((layStep L st).2 l : ℤ)) ∧
        ∀ a, GateFrame a → a ≠ 38 → (∀ l < n, a ≠ V + l) → mem' a = mem0 a) ∧
        tt ≤ j * (9 * n + 55) + 2) := by
  apply wp_loop _ _ (9 * n + 55) 2
  · rintro j m ⟨hj, m38, m37, m31, m26, mV, mfr⟩
    have hi : L.length - (j + 1) < L.length := by omega
    set i := L.length - (j + 1) with hi_def
    have fr : ∀ a, a < 26 → m a = mem0 a := fun a ha => mfr a (by unfold GateFrame; omega) (by omega)
      (fun l _ => by omega)
    have hg := hWF L[i] (List.getElem_mem hi)
    have hoff : gateOff L (i + 1) ≤ gateOff L L.length := gateOff_mono L (by omega)
    have hgs := gateOff_succ L i hi
    have hglen := encGate_length_le' L[i]
    have hencg : ListAt m (Lst + gateOff L i) (encGate L[i]) :=
      ListAt.frame (listAt_flatten_gate henc i hi) (fun j hj => mfr _ (by unfold GateFrame; omega) (by omega)
        (fun l hl => by omega))
    have hstb' := layStep_bits (L.take i) st hstb
    refine wp_blt_t' (hP.get 9 rfl) m38 m37 (by omega) ?_
    refine ((gateCode_spec (circCode_gate hP) m n (Lst + gateOff L i) V _ L[i]
      (layStep (L.take i) st).2 hg (fr 1 (by omega) ▸ h1) (fr 3 (by omega) ▸ h3) (fr 4 (by omega) ▸ h4)
      (fr 5 (by omega) ▸ h5) (fr 6 (by omega) ▸ h6) m31 (fr 25 (by omega) ▸ h25) m26 (by omega) hV
      (by omega) hencg mV hstb').bind ?_)
    rintro pc' m' tt ⟨rfl, m31', m26', mV', mfr', htt⟩
    have g38 : m' 38 = ((L.length - (j + 1) : ℕ) : ℤ) := by
      rw [mfr' 38 (by unfold GateFrame; omega) (fun l _ => by omega), m38]
    have g1 : m' 1 = 1 := by rw [mfr' 1 (by unfold GateFrame; omega) (fun l _ => by omega), fr 1 (by omega), h1]
    refine wp_add' (hP.get 65 rfl) g38 g1 rfl ?_
    refine wp_jmp (hP.get 66 rfl) ?_
    have hn : L.length - j = i + 1 := by omega
    refine WP.done ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · simp [Function.update_apply]; omega
    · simp [Function.update_apply, mfr' 37 (by unfold GateFrame; omega) (fun l _ => by omega), m37]
    · simp [Function.update_apply, m31', hn, hgs]; ring
    · simp [Function.update_apply, m26', hn, layStep_take_succ L i hi, gStep]
    · intro l hl
      simp [Function.update_apply, show V + l ≠ 38 by omega, mV' l hl, hn, layStep_take_succ L i hi, gStep]
    · intro a ha a38 aV
      simp [Function.update_apply, a38, mfr' a ha aV, mfr a ha a38 aV]
  · rintro m ⟨hj, m38, m37, m31, m26, mV, mfr⟩
    refine wp_blt_f' (hP.get 9 rfl) m38 m37 (by simp) ?_
    refine wp_jmp (hP.get 10 rfl) ?_
    refine WP.done ⟨⟨rfl, by simpa using m31, by simpa using m26, fun l hl => by simpa using mV l hl, mfr⟩,
      by omega⟩

/-- Offset of layer `j` inside the layer list of a circuit encoding. -/
def layOff {n : ℕ} (C : Circuit n) (j : ℕ) : ℕ := ((C.take j).map (fun L => (encLayer L).length)).sum

theorem layOff_succ {n : ℕ} (C : Circuit n) (j : ℕ) (hj : j < C.length) :
    layOff C (j + 1) = layOff C j + (encLayer C[j]).length := by
  rw [layOff, layOff, List.take_succ_eq_append_getElem hj, List.map_append, List.sum_append]
  simp

theorem layOff_mono {n : ℕ} (C : Circuit n) {i j : ℕ} (h : i ≤ j) : layOff C i ≤ layOff C j := by
  unfold layOff
  exact ((List.take_sublist_take_left h).map _).sum_le_sum (fun _ _ => Nat.zero_le _)

theorem layOff_length {n : ℕ} (C : Circuit n) : 1 + layOff C C.length = (encCircuit C).length := by
  simp [layOff, encCircuit, List.length_flatten, List.map_map, Function.comp_def]; omega

theorem encLayer_length {n : ℕ} (L : Layer n) : (encLayer L).length = 1 + gateOff L L.length := by
  simp [encLayer, gateOff, List.length_flatten, List.map_map, Function.comp_def]; omega

theorem listAt_layer {mem : ℕ → ℤ} {n G0 : ℕ} {C : Circuit n} (h : ListAt mem G0 (encCircuit C))
    (j : ℕ) (hj : j < C.length) : ListAt mem (G0 + 1 + layOff C j) (encLayer C[j]) := by
  have h1 := (ListAt.append.1 (show ListAt mem G0 ([(C.length : ℤ)] ++ (C.map encLayer).flatten) from h)).2
  have := h1.flatten j (by simpa using hj)
  rw [← List.map_take, List.map_map] at this
  simpa [layOff, Function.comp_def] using this

theorem listAt_encPauli {mem : ℕ → ℤ} {n p : ℕ} {q : PauliString n} (h : ListAt mem p (encPauli q)) :
    mem p = q.phase.val ∧ (∀ i < n, mem (p + 1 + i) = bitN q.x i) ∧
      (∀ i < n, mem (p + 1 + n + i) = bitN q.z i) := by
  have h' : ListAt mem p ([(q.phase.val : ℤ)] ++ (encBits q.x ++ encBits q.z)) := by
    simpa [encPauli] using h
  rw [ListAt.append, ListAt.append] at h'
  obtain ⟨h0, hx, hz⟩ := h'
  refine ⟨by simpa using h0 0 (by simp), fun i hi => ?_, fun i hi => ?_⟩
  · have := hx i (by simp [encBits]; exact hi)
    simp [encBits, bitN, hi] at this ⊢; exact this
  · have := hz i (by simp [encBits]; exact hi)
    simp [encBits, bitN, hi, add_assoc] at this ⊢; simpa [add_assoc] using this

theorem encPauli_length {n : ℕ} (q : PauliString n) : (encPauli q).length = 2 * n + 1 := by
  simp [encPauli, encBits]; ring

theorem listAt_encFault {mem : ℕ → ℤ} {n T F0 : ℕ} {e : FaultConfig n T} (h : ListAt mem F0 (encFault e))
    (j : ℕ) (hj : j < T + 1) : ListAt mem (F0 + j * (2 * n + 1)) (encPauli (eAt e j)) := by
  have := h.flatten j (by simpa using hj)
  have e1 : ((List.take j (List.ofFn fun j => encPauli (e j))).map List.length).sum = j * (2 * n + 1) := by
    rw [List.map_take, List.map_ofFn]
    have : (List.length ∘ fun j => encPauli (e j)) = fun _ => 2 * n + 1 := by
      funext j; simp [encPauli_length]
    rw [this, List.ofFn_const, List.take_replicate, List.sum_replicate, smul_eq_mul, Nat.min_eq_left (by omega)]
  rw [e1, List.getElem_ofFn] at this
  simpa [eAt, hj] using this

theorem encFault_length {n T : ℕ} (e : FaultConfig n T) : (encFault e).length = (T + 1) * (2 * n + 1) := by
  simp [encFault, List.length_flatten, List.map_ofFn, Function.comp_def, encPauli_length, List.sum_ofFn]; ring

theorem circPre_bits {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (st : ℤ × (ℕ → ℕ))
    (h : ∀ l < n, st.2 l ≤ 1) : ∀ j, ∀ l < n, (circPre C e j st).2 l ≤ 1 := by
  intro j
  cases j with
  | zero => simpa [circPre] using h
  | succ j => rw [circPre_succ]; exact pStep_bits _ _

theorem circCode_loop (hP : CodeAt P c (circCode c)) (mem0 : ℕ → ℤ) (n V G0 F0 Gmax : ℕ) (C : Circuit n)
    (e : FaultConfig n C.length) (st : ℤ × (ℕ → ℕ)) (hV : 64 ≤ V) (hG0 : 64 ≤ G0) (hF0 : 64 ≤ F0)
    (hAD : ∀ L ∈ C, ∀ g ∈ L, gateWF g) (hGmax : ∀ L ∈ C, L.length ≤ Gmax)
    (h1 : mem0 1 = 1) (h3 : mem0 3 = 0) (h4 : mem0 4 = 2) (h5 : mem0 5 = 3) (h6 : mem0 6 = 4)
    (h7 : mem0 7 = n) (h8 : mem0 8 = ((2 * n + 1 : ℕ) : ℤ)) (h25 : mem0 25 = V)
    (hdC : G0 + (encCircuit C).length ≤ V ∨ V + n ≤ G0)
    (hdF : F0 + (C.length + 1) * (2 * n + 1) ≤ V ∨ V + n ≤ F0)
    (hC : ListAt mem0 G0 (encCircuit C)) (hF : ListAt mem0 F0 (encFault e))
    (hstb : ∀ l < n, st.2 l ≤ 1) :
    ∀ r m, (r ≤ C.length + 1 ∧ m 36 = ((C.length + 1 - r : ℕ) : ℤ) ∧ m 35 = (C.length : ℤ) ∧
        m 31 = ((G0 + 1 + layOff C (C.length + 1 - r - 1) : ℕ) : ℤ) ∧
        m 24 = ((F0 + (C.length + 1 - r) * (2 * n + 1) : ℕ) : ℤ) ∧
        m 26 = (circPre C e (C.length + 1 - r) st).1 ∧
        (∀ l < n, m (V + l) = ((circPre C e (C.length + 1 - r) st).2 l : ℤ)) ∧
        ∀ a, CircFrame a → (∀ l < n, a ≠ V + l) → m a = mem0 a) →
      WP O P (c + 3) m (fun pc' mem' tt => (pc' = c + 101 ∧
        mem' 31 = ((G0 + 1 + layOff C C.length : ℕ) : ℤ) ∧
        mem' 24 = ((F0 + (C.length + 1) * (2 * n + 1) : ℕ) : ℤ) ∧
        mem' 26 = (circPre C e (C.length + 1) st).1 ∧
        (∀ l < n, mem' (V + l) = ((circPre C e (C.length + 1) st).2 l : ℤ)) ∧
        ∀ a, CircFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem0 a) ∧
        tt ≤ r * (Gmax * (9 * n + 55) + 30 * n + 60) + 1) := by
  apply wp_loop _ _ (Gmax * (9 * n + 55) + 30 * n + 60) 1
  · rintro r m ⟨hr, m36, m35, m31, m24, m26, mV, mfr⟩
    have hj : C.length + 1 - (r + 1) ≤ C.length := by omega
    set j := C.length + 1 - (r + 1) with hj_def
    have fr : ∀ a, a < 19 → m a = mem0 a := fun a ha => mfr a (by unfold CircFrame; omega) (fun l _ => by omega)
    have r1 := (fr 1 (by omega)).trans h1
    have r3 := (fr 3 (by omega)).trans h3
    have r4 := (fr 4 (by omega)).trans h4
    have r7 := (fr 7 (by omega)).trans h7
    have r8 := (fr 8 (by omega)).trans h8
    have r25 : m 25 = V := (mfr 25 (by unfold CircFrame; omega) (fun l _ => by omega)).trans h25
    have hcb := circPre_bits C e st hstb j
    -- the common tail: from the fault block back to the loop head
    have tail : ∀ (m2 : ℕ → ℤ) (st' : ℤ × (ℕ → ℕ)) (sft : ℕ), sft ≤ Gmax * (9 * n + 55) + 7 →
        st' = (if j = 0 then circPre C e j st else layStep (layerAt C (j - 1)) (circPre C e j st)) →
        m2 36 = (j : ℤ) → m2 35 = (C.length : ℤ) → m2 31 = ((G0 + 1 + layOff C j : ℕ) : ℤ) →
        m2 24 = ((F0 + j * (2 * n + 1) : ℕ) : ℤ) → m2 26 = st'.1 →
        (∀ l < n, m2 (V + l) = (st'.2 l : ℤ)) →
        (∀ a, CircFrame a → (∀ l < n, a ≠ V + l) → m2 a = mem0 a) →
        WP O P (c + 67) m2 (fun pc' mem' tt => (fun pc' mem' tt => pc' = c + 3 ∧
          (r ≤ C.length + 1 ∧ mem' 36 = ((C.length + 1 - r : ℕ) : ℤ) ∧ mem' 35 = (C.length : ℤ) ∧
            mem' 31 = ((G0 + 1 + layOff C (C.length + 1 - r - 1) : ℕ) : ℤ) ∧
            mem' 24 = ((F0 + (C.length + 1 - r) * (2 * n + 1) : ℕ) : ℤ) ∧
            mem' 26 = (circPre C e (C.length + 1 - r) st).1 ∧
            (∀ l < n, mem' (V + l) = ((circPre C e (C.length + 1 - r) st).2 l : ℤ)) ∧
            ∀ a, CircFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem0 a) ∧
          tt ≤ Gmax * (9 * n + 55) + 30 * n + 60) pc' mem' (tt + sft)) := by
      intro m2 st' sft hsft hst' m36' m35' m31' m24' m26' mV' mfr'
      have fr2 : ∀ a, a < 19 → m2 a = mem0 a := fun a ha => mfr' a (by unfold CircFrame; omega)
        (fun l _ => by omega)
      have hst'b : ∀ l < n, st'.2 l ≤ 1 := by
        rw [hst']; split_ifs
        · exact hcb
        · exact layStep_bits _ _ hcb
      have hPj := listAt_encPauli (listAt_encFault hF j (by omega))
      obtain ⟨hk, hx, hz⟩ := hPj
      have hfr : ∀ a, (F0 ≤ a ∧ a < F0 + (C.length + 1) * (2 * n + 1)) → m2 a = mem0 a := by
        intro a ha
        exact mfr' a (by unfold CircFrame; omega) (fun l hl => by
          rcases hdF with h | h <;> omega)
      have hjb : (j + 1) * (2 * n + 1) ≤ (C.length + 1) * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
      have hjb' : j * (2 * n + 1) + (2 * n + 1) = (j + 1) * (2 * n + 1) := by ring
      refine (pauliCode_spec (circCode_pauli hP) m2 n (eAt e j).phase.val (F0 + j * (2 * n + 1)) V st'.1
        (bitN (eAt e j).x) (bitN (eAt e j).z) st'.2 (by rw [fr2 1 (by omega), h1]) (by rw [fr2 4 (by omega), h4])
        (by rw [fr2 6 (by omega), h6]) (by rw [fr2 7 (by omega), h7]) m24'
        (by rw [mfr' 25 (by unfold CircFrame; omega) (fun l _ => by omega), h25]) m26' (by omega) hV
        (by rcases hdF with h | h <;> [right; left] <;> omega)
        (by rw [hfr _ ⟨by omega, by omega⟩, hk])
        (fun i hi => by rw [hfr _ ⟨by omega, by omega⟩, hx i hi])
        (fun i hi => by rw [hfr _ ⟨by omega, by omega⟩, hz i hi])
        mV' (fun i _ => bitN_le _ _) (fun i _ => bitN_le _ _) hst'b).bind ?_
      rintro pc' m3 t3 ⟨rfl, m26'', mV'', mfr'', ht3⟩
      have g24 : m3 24 = ((F0 + j * (2 * n + 1) : ℕ) : ℤ) := by
        rw [mfr'' 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), m24']
      have g8 : m3 8 = ((2 * n + 1 : ℕ) : ℤ) := by
        rw [mfr'' 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), fr2 8 (by omega), h8]
      have g36 : m3 36 = (j : ℤ) := by
        rw [mfr'' 36 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), m36']
      have g1 : m3 1 = 1 := by
        rw [mfr'' 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), fr2 1 (by omega), h1]
      refine wp_add' (hP.get 98 rfl) g24 g8 (r := ((F0 + (j + 1) * (2 * n + 1) : ℕ) : ℤ)) (by push_cast; ring) ?_
      refine wp_add' (hP.get 99 rfl) (x := (j : ℤ)) (y := 1) (by simp [Function.update_apply, g36]) (by simp [Function.update_apply, g1])
        (r := ((j + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
      refine wp_jmp (hP.get 100 rfl) ?_
      have hn : C.length + 1 - r = j + 1 := by omega
      have hn1 : C.length + 1 - r - 1 = j := by omega
      have hstep : circPre C e (j + 1) st = pStep (eAt e j) st' := by
        rw [circPre_succ, hst']; rfl
      refine WP.done ⟨rfl, ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
      · simp [Function.update_apply, hn]
      · simp [Function.update_apply]
        rw [mfr'' 35 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), m35']
      · simp [Function.update_apply, hn1]
        rw [mfr'' 31 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun l _ => by omega), m31']
        push_cast; ring
      · simp [Function.update_apply, hn]
      · simp [Function.update_apply, hn, hstep, pStep, m26'']
      · intro l hl
        simp [Function.update_apply, show V + l ≠ 36 by omega, show V + l ≠ 24 by omega, hn, hstep, pStep, mV'' l hl]
      · intro a ha aV
        have h36 : a ≠ 36 := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h24 : a ≠ 24 := ha.2.2.2.2.2.1
        simp [Function.update_apply, h36, h24]
        rw [mfr'' a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.2.1 aV, mfr' a ha aV]
    have hj0 : C.length + 1 - (r + 1) - 1 = j - 1 := by omega
    rw [hj0] at m31
    refine wp_blt_f' (hP.get 3 rfl) m35 m36 (by omega) ?_
    by_cases hjz : j = 0
    · refine wp_blt_f' (hP.get 4 rfl) r3 m36 (by omega) ?_
      refine wp_jmp (hP.get 5 rfl) ?_
      exact tail m (circPre C e j st) 3 (by omega) (by simp [hjz]) m36 m35
        (by rw [m31, hjz]) m24 m26 mV mfr
    · refine wp_blt_t' (hP.get 4 rfl) r3 m36 (by omega) ?_
      have hjl : j - 1 < C.length := by omega
      set L := C[j - 1] with hL
      have hLay : layerAt C (j - 1) = L := by simp [layerAt, hjl, hL]
      have hlay := listAt_layer hC (j - 1) hjl
      rw [← hL] at hlay
      have hlay' : ListAt mem0 (G0 + 1 + layOff C (j - 1)) ([(L.length : ℤ)] ++ (L.map encGate).flatten) := hlay
      rw [ListAt.append] at hlay'
      obtain ⟨hl0, hlg⟩ := hlay'
      have hl0' : mem0 (G0 + 1 + layOff C (j - 1)) = L.length := by simpa using hl0 0 (by simp)
      have hoffj := layOff_succ C (j - 1) hjl
      rw [show j - 1 + 1 = j by omega, ← hL, encLayer_length] at hoffj
      have hlo := layOff_mono C (show j ≤ C.length by omega)
      have hlt := layOff_length C
      have hLm : L.length ≤ Gmax := hGmax L (List.getElem_mem hjl)
      have rl : m (G0 + 1 + layOff C (j - 1)) = L.length := by
        rw [mfr _ (by unfold CircFrame; omega) (fun l _ => by rcases hdC with h | h <;> omega), hl0']
      refine wp_load' (hP.get 6 rfl) m31 rl ?_
      refine wp_add' (hP.get 7 rfl) (x := ((G0 + 1 + layOff C (j - 1) : ℕ) : ℤ)) (y := 1)
        (by simp [Function.update_apply, m31]) (by simp [Function.update_apply, r1])
        (r := ((G0 + 1 + layOff C (j - 1) + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
      refine wp_const (hP.get 8 rfl) (by norm_num) ?_
      have hstb' := hcb
      set Lst := G0 + 1 + layOff C (j - 1) + 1 with hLst
      set me := Function.update (Function.update (Function.update m 37 (L.length : ℤ)) 31 (Lst : ℤ)) 38 0
        with hme
      have meq : ∀ a, a ≠ 37 → a ≠ 31 → a ≠ 38 → me a = m a := by
        intro a h37 h31 h38; simp [hme, Function.update_apply, h37, h31, h38]
      have hlg' : ListAt me Lst ((L.map encGate).flatten) := by
        refine ListAt.frame (by simpa [hLst, add_assoc] using hlg) (fun i hi => ?_)
        have hi' : i < gateOff L L.length := by
          simpa [gateOff, List.length_flatten, List.map_map, Function.comp_def] using hi
        rw [meq _ (by omega) (by omega) (by omega)]
        exact mfr _ (by unfold CircFrame; omega) (fun l _ => by rcases hdC with h | h <;> omega)
      refine (circCode_gloop hP me n V Lst L (circPre C e j st) hV (by omega)
        (hAD L (List.getElem_mem hjl)) (by rw [meq 1 (by decide) (by decide) (by decide), r1])
        (by rw [meq 3 (by decide) (by decide) (by decide), r3]) (by rw [meq 4 (by decide) (by decide) (by decide), r4])
        (by rw [meq 5 (by decide) (by decide) (by decide), fr 5 (by omega), h5])
        (by rw [meq 6 (by decide) (by decide) (by decide), fr 6 (by omega), h6])
        (by rw [meq 25 (by decide) (by decide) (by decide), r25])
        (by rcases hdC with h | h <;> [left; right] <;> omega)
        hlg' hstb' L.length me ⟨le_refl _, by simp [hme], by simp [hme, Function.update_apply],
          by simp [hme, Function.update_apply, gateOff], by simp [meq 26 (by decide) (by decide) (by decide), m26, layStep],
          fun l hl => by rw [meq _ (by omega) (by omega) (by omega), mV l hl]; simp [layStep],
          fun a _ _ _ => rfl⟩).bind ?_
      rintro pc' m2 t2 ⟨⟨rfl, m31', m26', mV', mfr'⟩, ht2⟩
      have g36 : m2 36 = (j : ℤ) := by
        rw [mfr' 36 (by unfold GateFrame; omega) (by omega) (fun l _ => by omega),
          meq 36 (by decide) (by decide) (by decide), m36]
      have g35 : m2 35 = (C.length : ℤ) := by
        rw [mfr' 35 (by unfold GateFrame; omega) (by omega) (fun l _ => by omega),
          meq 35 (by decide) (by decide) (by decide), m35]
      have g24 : m2 24 = ((F0 + j * (2 * n + 1) : ℕ) : ℤ) := by
        rw [mfr' 24 (by unfold GateFrame; omega) (by omega) (fun l _ => by omega),
          meq 24 (by decide) (by decide) (by decide), m24]
      have ht2' : t2 ≤ L.length * (9 * n + 55) + 2 := ht2
      have := Nat.mul_le_mul_right (9 * n + 55) hLm
      refine (tail m2 (layStep L (circPre C e j st)) (t2 + 5) (by omega) (by simp [hjz, hLay]) g36 g35
        (by rw [m31']; congr 1; omega) g24 m26' mV' ?_).mono ?_
      · intro a ha aV
        have h38 : a ≠ 38 := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        have h37 : a ≠ 37 := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h31 : a ≠ 31 := ha.2.2.2.2.2.2.2.2.2.2.2.1
        rw [mfr' a ⟨ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.1, h31, ha.2.2.2.2.2.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩ h38 aV, meq a h37 h31 h38, mfr a ha aV]
      · rintro pc'' m'' t'' ⟨h1, h2, h3⟩; exact ⟨h1, h2, by omega⟩
  · rintro m ⟨hr, m36, m35, m31, m24, m26, mV, mfr⟩
    refine wp_blt_t' (hP.get 3 rfl) m35 m36 (by omega) ?_
    exact WP.done ⟨⟨rfl, by simpa using m31, by simpa using m24, by simpa using m26,
      fun l hl => by simpa using mV l hl, mfr⟩, by omega⟩

theorem circCode_spec (hP : CodeAt P c (circCode c)) (mem0 : ℕ → ℤ) (n V G0 F0 Gmax : ℕ) (C : Circuit n)
    (e : FaultConfig n C.length) (st : ℤ × (ℕ → ℕ)) (hV : 64 ≤ V) (hG0 : 64 ≤ G0) (hF0 : 64 ≤ F0)
    (hAD : ∀ L ∈ C, ∀ g ∈ L, gateWF g) (hGmax : ∀ L ∈ C, L.length ≤ Gmax)
    (h1 : mem0 1 = 1) (h3 : mem0 3 = 0) (h4 : mem0 4 = 2) (h5 : mem0 5 = 3) (h6 : mem0 6 = 4)
    (h7 : mem0 7 = n) (h8 : mem0 8 = ((2 * n + 1 : ℕ) : ℤ)) (h25 : mem0 25 = V)
    (h31 : mem0 31 = G0) (h24 : mem0 24 = F0) (h26 : mem0 26 = st.1)
    (hv : ∀ l < n, mem0 (V + l) = (st.2 l : ℤ))
    (hdC : G0 + (encCircuit C).length ≤ V ∨ V + n ≤ G0)
    (hdF : F0 + (C.length + 1) * (2 * n + 1) ≤ V ∨ V + n ≤ F0)
    (hC : ListAt mem0 G0 (encCircuit C)) (hF : ListAt mem0 F0 (encFault e))
    (hstb : ∀ l < n, st.2 l ≤ 1) :
    WP O P c mem0 (fun pc' mem' tt => pc' = c + 101 ∧
        mem' 31 = ((G0 + (encCircuit C).length : ℕ) : ℤ) ∧
        mem' 24 = ((F0 + (C.length + 1) * (2 * n + 1) : ℕ) : ℤ) ∧
        mem' 26 = (circPre C e (C.length + 1) st).1 ∧
        (∀ l < n, mem' (V + l) = ((circPre C e (C.length + 1) st).2 l : ℤ)) ∧
        (∀ a, CircFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem0 a) ∧
        tt ≤ (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + 4) := by
  have hT : mem0 G0 = (C.length : ℤ) := by simpa [encCircuit] using hC 0 (by simp [encCircuit])
  refine wp_load' (hP.get 0 rfl) h31 hT ?_
  refine wp_add' (hP.get 1 rfl) (x := (G0 : ℤ)) (y := 1) (by simp [Function.update_apply, h31])
    (by simp [Function.update_apply, h1]) (r := ((G0 + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_const (hP.get 2 rfl) (by norm_num) ?_
  refine (circCode_loop hP mem0 n V G0 F0 Gmax C e st hV hG0 hF0 hAD hGmax h1 h3 h4 h5 h6 h7 h8 h25
    hdC hdF hC hF hstb (C.length + 1) _ ⟨le_refl _, by simp, by simp [Function.update_apply],
      by simp [Function.update_apply, layOff], by simp [Function.update_apply, h24],
      by simp [Function.update_apply, h26, circPre],
      fun l hl => by simp [Function.update_apply, show V + l ≠ 36 by omega, show V + l ≠ 31 by omega,
        show V + l ≠ 35 by omega, hv l hl, circPre],
      fun a ha aV => by
        have h36 : a ≠ 36 := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h35 : a ≠ 35 := ha.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have h31 : a ≠ 31 := ha.2.2.2.2.2.2.2.2.2.2.2.1
        simp [Function.update_apply, h36, h35, h31]⟩).mono ?_
  rintro pc' m' t' ⟨⟨rfl, m31, m24, m26, mV, mfr⟩, ht⟩
  refine ⟨rfl, ?_, m24, m26, mV, mfr, by omega⟩
  rw [m31, ← layOff_length C]; push_cast; ring

end circ

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem listAt_ofFn_pauli {mem : ℕ → ℤ} {n k F0 : ℕ} {f : Fin k → PauliString n}
    (h : ListAt mem F0 (List.ofFn (fun j => encPauli (f j))).flatten)
    (j : ℕ) (hj : j < k) : ListAt mem (F0 + j * (2 * n + 1)) (encPauli (f ⟨j, hj⟩)) := by
  have := h.flatten j (by simpa using hj)
  have e1 : ((List.take j (List.ofFn fun j => encPauli (f j))).map List.length).sum = j * (2 * n + 1) := by
    rw [List.map_take, List.map_ofFn]
    have : (List.length ∘ fun j => encPauli (f j)) = fun _ => 2 * n + 1 := by
      funext j; simp [encPauli_length]
    rw [this, List.ofFn_const, List.take_replicate, List.sum_replicate, smul_eq_mul, Nat.min_eq_left (by omega)]
  rw [e1, List.getElem_ofFn] at this
  exact this

/-! ## Block: copy `n` bits from `[47]` to `[25]` -/
def copyCode (b : ℕ) : List Instr :=
  [ .const 39 0, .blt 39 7 (b + 3), .jmp (b + 9), .add 46 47 39, .load 46 46, .add 49 25 39,
    .store 49 46, .add 39 39 1, .jmp (b + 1) ]

theorem copyCode_length (b : ℕ) : (copyCode b).length = 9 := rfl

section blocks
variable {O : Oracles} {P : Program}

theorem copyCode_spec {b : ℕ} (hP : CodeAt P b (copyCode b)) (mem : ℕ → ℤ) (n X V : ℕ) (x : ℕ → ℕ)
    (h1 : mem 1 = 1) (h7 : mem 7 = n) (h47 : mem 47 = X) (h25 : mem 25 = V) (hX : 64 ≤ X) (hV : 64 ≤ V)
    (hd : X + n ≤ V ∨ V + n ≤ X) (hx : ∀ i < n, mem (X + i) = x i) :
    WP O P b mem (fun pc' mem' tt => pc' = b + 9 ∧ (∀ i < n, mem' (V + i) = x i) ∧
      (∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → (∀ i < n, a ≠ V + i) → mem' a = mem a) ∧ tt ≤ 7 * n + 3) := by
  refine wp_const (hP.get 0 rfl) (by norm_num) ?_
  refine (wp_loop (O := O) (P := P) (pc := b + 1)
    (fun j m => j ≤ n ∧ m 39 = ((n - j : ℕ) : ℤ) ∧ (∀ i < n - j, m (V + i) = x i) ∧
      ∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → (∀ i < n - j, a ≠ V + i) → m a = mem a)
    (fun pc' mem' => pc' = b + 9 ∧ (∀ i < n, mem' (V + i) = x i) ∧
      (∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → (∀ i < n, a ≠ V + i) → mem' a = mem a)) 7 2 ?_ ?_ n _
    ⟨le_refl _, by simp, fun i hi => by omega, fun a a39 _ _ _ => by simp [Function.update_apply, a39]⟩).mono ?_
  · rintro j m ⟨hj, m39, mV, mfr⟩
    have hi : n - (j + 1) < n := by omega
    set i := n - (j + 1) with hi_def
    have fr : ∀ a, a < 39 → a ≠ 25 ∨ True → (a < 39) → m a = mem a := fun a ha _ _ =>
      mfr a (by omega) (by omega) (by omega) (fun l _ => by omega)
    have r7 : m 7 = n := (fr 7 (by omega) (Or.inr trivial) (by omega)).trans h7
    have r1 : m 1 = 1 := (fr 1 (by omega) (Or.inr trivial) (by omega)).trans h1
    have r25 : m 25 = V := (fr 25 (by omega) (Or.inr trivial) (by omega)).trans h25
    have r47 : m 47 = X := (mfr 47 (by omega) (by omega) (by omega) (fun l _ => by omega)).trans h47
    have rx : m (X + i) = x i := (mfr _ (by omega) (by omega) (by omega) (fun l hl => by
      rcases hd with h | h <;> omega)).trans (hx i hi)
    refine wp_blt_t' (hP.get 1 rfl) m39 r7 (by omega) ?_
    refine wp_add' (hP.get 3 rfl) r47 m39 (r := ((X + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 4 rfl) (v := (x i : ℤ)) upd_eq (by simp [Function.update_apply, show X + i ≠ 46 by omega, rx]) ?_
    refine wp_add' (hP.get 5 rfl) (x := (V : ℤ)) (y := (i : ℤ)) (by simp [Function.update_apply, r25])
      (by simp [Function.update_apply, m39]) (r := ((V + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_store' (hP.get 6 rfl) (a := V + i) (v := (x i : ℤ)) upd_eq (by simp [Function.update_apply]) ?_
    refine wp_add' (hP.get 7 rfl) (x := (i : ℤ)) (y := 1)
      (by simp [Function.update_apply, show (39:ℕ) ≠ V + i by omega, m39])
      (by simp [Function.update_apply, show (1:ℕ) ≠ V + i by omega, r1]) rfl ?_
    refine wp_jmp (hP.get 8 rfl) ?_
    refine WP.done ⟨rfl, ⟨by omega, by simp [Function.update_apply]; omega, ?_, ?_⟩, by omega⟩
    · intro l hl
      by_cases hli : l = i
      · rw [hli]; simp [Function.update_apply, show V + i ≠ 39 by omega]
      · simp [Function.update_apply, show V + l ≠ 39 by omega, show V + l ≠ 49 by omega,
          show V + l ≠ 46 by omega, hli, mV l (by omega)]
    · intro a a39 a46 a49 aV
      simp [Function.update_apply, a39, a46, a49, aV i (by omega)]
      exact mfr a a39 a46 a49 (fun l hl => aV l (by omega))
  · rintro m ⟨hj, m39, mV, mfr⟩
    have r7 : m 7 = n := (mfr 7 (by omega) (by omega) (by omega) (fun l _ => by omega)).trans h7
    refine wp_blt_f' (hP.get 1 rfl) m39 r7 (by simp) ?_
    refine wp_jmp (hP.get 2 rfl) ?_
    exact WP.done ⟨⟨rfl, fun i hi => mV i (by omega), fun a a39 a46 a49 aV => mfr a a39 a46 a49
      (fun l hl => aV l (by omega))⟩, le_refl _⟩
  · rintro pc' m' t ⟨h, ht⟩; exact ⟨h.1, h.2.1, h.2.2, by omega⟩

end blocks

/-! ## Block: count mismatches between `[12]` and `[13]` into register `43` -/
def cmpCode (b : ℕ) : List Instr :=
  [ .const 39 0, .blt 39 7 (b + 3), .jmp (b + 13), .add 46 12 39, .load 46 46, .add 49 13 39,
    .load 49 49, .blt 46 49 (b + 10), .blt 49 46 (b + 10), .jmp (b + 11), .add 43 43 1,
    .add 39 39 1, .jmp (b + 1) ]

theorem cmpCode_length (b : ℕ) : (cmpCode b).length = 13 := rfl

/-- Number of positions `i < j` where `v` and `w` differ. -/
def mism (v w : ℕ → ℕ) (j : ℕ) : ℕ := ((Finset.range j).filter (fun i => v i ≠ w i)).card

theorem mism_succ (v w : ℕ → ℕ) (j : ℕ) :
    mism v w (j + 1) = mism v w j + (if v j ≠ w j then 1 else 0) := by
  unfold mism; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

section blocks2
variable {O : Oracles} {P : Program}

theorem cmpCode_spec {b : ℕ} (hP : CodeAt P b (cmpCode b)) (mem : ℕ → ℤ) (n V W : ℕ) (F : ℤ) (v w : ℕ → ℕ)
    (h1 : mem 1 = 1) (h7 : mem 7 = n) (h12 : mem 12 = V) (h13 : mem 13 = W) (h43 : mem 43 = F)
    (hV : 64 ≤ V) (hW : 64 ≤ W)
    (hv : ∀ i < n, mem (V + i) = v i) (hw : ∀ i < n, mem (W + i) = w i) :
    WP O P b mem (fun pc' mem' tt => pc' = b + 13 ∧ mem' 43 = F + (mism v w n : ℤ) ∧
      (∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → a ≠ 43 → mem' a = mem a) ∧ tt ≤ 12 * n + 3) := by
  refine wp_const (hP.get 0 rfl) (by norm_num) ?_
  refine (wp_loop (O := O) (P := P) (pc := b + 1)
    (fun j m => j ≤ n ∧ m 39 = ((n - j : ℕ) : ℤ) ∧ m 43 = F + (mism v w (n - j) : ℤ) ∧
      ∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → a ≠ 43 → m a = mem a)
    (fun pc' mem' => pc' = b + 13 ∧ mem' 43 = F + (mism v w n : ℤ) ∧
      (∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → a ≠ 43 → mem' a = mem a)) 10 2 ?_ ?_ n _
    ⟨le_refl _, by simp, by simp [Function.update_apply, h43, mism],
      fun a a39 _ _ _ => by simp [Function.update_apply, a39]⟩).mono ?_
  · rintro j m ⟨hj, m39, m43, mfr⟩
    have hi : n - (j + 1) < n := by omega
    set i := n - (j + 1) with hi_def
    have r7 : m 7 = n := (mfr 7 (by omega) (by omega) (by omega) (by omega)).trans h7
    have r1 : m 1 = 1 := (mfr 1 (by omega) (by omega) (by omega) (by omega)).trans h1
    have r12 : m 12 = V := (mfr 12 (by omega) (by omega) (by omega) (by omega)).trans h12
    have r13 : m 13 = W := (mfr 13 (by omega) (by omega) (by omega) (by omega)).trans h13
    have rv : m (V + i) = v i := (mfr _ (by omega) (by omega) (by omega) (by omega)).trans (hv i hi)
    have rw' : m (W + i) = w i := (mfr _ (by omega) (by omega) (by omega) (by omega)).trans (hw i hi)
    have hn : n - j = i + 1 := by omega
    refine wp_blt_t' (hP.get 1 rfl) m39 r7 (by omega) ?_
    refine wp_add' (hP.get 3 rfl) r12 m39 (r := ((V + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 4 rfl) (v := (v i : ℤ)) upd_eq (by simp [Function.update_apply, show V + i ≠ 46 by omega, rv]) ?_
    refine wp_add' (hP.get 5 rfl) (x := (W : ℤ)) (y := (i : ℤ)) (by simp [Function.update_apply, r13])
      (by simp [Function.update_apply, m39]) (r := ((W + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 6 rfl) (v := (w i : ℤ)) upd_eq
      (by simp [Function.update_apply, show W + i ≠ 46 by omega, show W + i ≠ 49 by omega, rw']) ?_
    have fin : ∀ (mm : ℕ → ℤ) (d sft : ℕ), sft ≤ 8 → d = (if v i ≠ w i then 1 else 0) →
        mm 39 = (i : ℤ) → mm 1 = 1 → mm 43 = F + (mism v w i : ℤ) + d →
        (∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → a ≠ 43 → mm a = mem a) →
        WP O P (b + 11) mm (fun pc' mem' tt => (fun pc' mem' tt => pc' = b + 1 ∧
          (j ≤ n ∧ mem' 39 = ((n - j : ℕ) : ℤ) ∧ mem' 43 = F + (mism v w (n - j) : ℤ) ∧
            ∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → a ≠ 43 → mem' a = mem a) ∧ tt ≤ 10) pc' mem' (tt + sft)) := by
      intro mm d sft hsft hd mm39 mm1 mm43 mmfr
      refine wp_add' (hP.get 11 rfl) mm39 mm1 rfl ?_
      refine wp_jmp (hP.get 12 rfl) ?_
      refine WP.done ⟨rfl, ⟨by omega, by simp [Function.update_apply]; omega, ?_, ?_⟩, by omega⟩
      · simp only [Function.update_apply, show (43:ℕ) ≠ 39 by decide, if_false]
        rw [mm43, hn, mism_succ, hd]; push_cast; ring
      · intro a a39 a46 a49 a43; simp [Function.update_apply, a39, mmfr a a39 a46 a49 a43]
    by_cases hc : v i = w i
    · refine wp_blt_f' (hP.get 7 rfl) (x := (v i : ℤ)) (y := (w i : ℤ)) (by simp [Function.update_apply])
        upd_eq (by omega) ?_
      refine wp_blt_f' (hP.get 8 rfl) (x := (w i : ℤ)) (y := (v i : ℤ)) upd_eq (by simp [Function.update_apply])
        (by omega) ?_
      refine wp_jmp (hP.get 9 rfl) ?_
      exact fin _ 0 8 (by norm_num) (by simp [hc]) (by simp [Function.update_apply, m39])
        (by simp [Function.update_apply, r1]) (by simp [Function.update_apply, m43])
        (fun a a39 a46 a49 a43 => by simp [Function.update_apply, a46, a49, mfr a a39 a46 a49 a43])
    · have fin2 : ∀ (mm : ℕ → ℤ) (sft : ℕ), sft ≤ 7 → mm 39 = (i : ℤ) → mm 1 = 1 →
          mm 43 = F + (mism v w i : ℤ) → (∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → a ≠ 43 → mm a = mem a) →
          WP O P (b + 10) mm (fun pc' mem' tt => (fun pc' mem' tt => pc' = b + 1 ∧
            (j ≤ n ∧ mem' 39 = ((n - j : ℕ) : ℤ) ∧ mem' 43 = F + (mism v w (n - j) : ℤ) ∧
              ∀ a, a ≠ 39 → a ≠ 46 → a ≠ 49 → a ≠ 43 → mem' a = mem a) ∧ tt ≤ 10) pc' mem' (tt + sft)) := by
        intro mm sft hsft mm39 mm1 mm43 mmfr
        refine wp_add' (hP.get 10 rfl) mm43 mm1 rfl ?_
        refine (fin _ 1 (sft + 1) (by omega) (by simp [hc]) ?_ ?_ ?_ ?_).mono
          (fun pc' mem' tt h => by rwa [show tt + 1 + sft = tt + (sft + 1) by omega])
        · simp [Function.update_apply, mm39]
        · simp [Function.update_apply, mm1]
        · simp [Function.update_apply]
        · intro a a39 a46 a49 a43; simp [Function.update_apply, a43, mmfr a a39 a46 a49 a43]
      by_cases hlt : (v i : ℤ) < w i
      · refine wp_blt_t' (hP.get 7 rfl) (x := (v i : ℤ)) (y := (w i : ℤ)) (by simp [Function.update_apply])
          upd_eq hlt ?_
        exact fin2 _ 6 (by norm_num) (by simp [Function.update_apply, m39]) (by simp [Function.update_apply, r1])
          (by simp [Function.update_apply, m43])
          (fun a a39 a46 a49 a43 => by simp [Function.update_apply, a46, a49, mfr a a39 a46 a49 a43])
      · refine wp_blt_f' (hP.get 7 rfl) (x := (v i : ℤ)) (y := (w i : ℤ)) (by simp [Function.update_apply])
          upd_eq hlt ?_
        refine wp_blt_t' (hP.get 8 rfl) (x := (w i : ℤ)) (y := (v i : ℤ)) upd_eq (by simp [Function.update_apply])
          (by omega) ?_
        exact fin2 _ 7 (by norm_num) (by simp [Function.update_apply, m39]) (by simp [Function.update_apply, r1])
          (by simp [Function.update_apply, m43])
          (fun a a39 a46 a49 a43 => by simp [Function.update_apply, a46, a49, mfr a a39 a46 a49 a43])
  · rintro m ⟨hj, m39, m43, mfr⟩
    have r7 : m 7 = n := (mfr 7 (by omega) (by omega) (by omega) (by omega)).trans h7
    refine wp_blt_f' (hP.get 1 rfl) m39 r7 (by simp) ?_
    refine wp_jmp (hP.get 2 rfl) ?_
    exact WP.done ⟨⟨rfl, by simpa using m43, mfr⟩, le_refl _⟩
  · rintro pc' m' t ⟨h, ht⟩; exact ⟨h.1, h.2.1, h.2.2, by omega⟩

end blocks2

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-! ## Block: for `i < cnt`, if bit `i` is set apply Pauli `i` (and a sign `ζ⁴` if sign bit `i`)

Registers (parameters): `rc` = count, `rb` = address of the list header (Paulis start at `rb + 1`),
`rbit` = base of the selection bits, `rsg` = base of the sign bits. Uses `39, 40, 46`. -/
def ploopCode (b rc rb rbit rsg : ℕ) : List Instr :=
  [ .const 39 0, .add 40 rb 1, .blt 39 rc (b + 4), .jmp (b + 46), .add 46 rbit 39, .load 46 46,
    .blt 46 1 (b + 43), .add 24 40 3 ] ++ pauliCode (b + 8) ++
  [ .add 46 rsg 39, .load 46 46, .blt 46 1 (b + 43), .add 26 26 6, .add 40 40 8, .add 39 39 1,
    .jmp (b + 2) ]

theorem ploopCode_length (b rc rb rbit rsg : ℕ) : (ploopCode b rc rb rbit rsg).length = 46 := rfl

theorem ploopCode_pauli {P : Program} {b rc rb rbit rsg : ℕ} (hP : CodeAt P b (ploopCode b rc rb rbit rsg)) :
    CodeAt P (b + 8) (pauliCode (b + 8)) := by
  have h := hP.append_right (c1 := [ .const 39 0, .add 40 rb 1, .blt 39 rc (b + 4), .jmp (b + 46),
    .add 46 rbit 39, .load 46 46, .blt 46 1 (b + 43), .add 24 40 3 ])
  exact h.append_left

/-- Pauli `i` of a family (identity beyond range). -/
def qAt {n k : ℕ} (Q : Fin k → PauliString n) (i : ℕ) : PauliString n :=
  if h : i < k then Q ⟨i, h⟩ else ⟨0, 0, 0⟩

/-- One step of the selection loop. -/
def selStep {n k : ℕ} (Q : Fin k → PauliString n) (rb sb : ℕ → ℕ) (i : ℕ) (s : ℤ × (ℕ → ℕ)) :
    ℤ × (ℕ → ℕ) :=
  if rb i = 1 then (if sb i = 1 then ((pStep (qAt Q i) s).1 + 4, (pStep (qAt Q i) s).2)
    else pStep (qAt Q i) s) else s

/-- The first `j` steps of the selection loop. -/
def selPre {n k : ℕ} (Q : Fin k → PauliString n) (rb sb : ℕ → ℕ) (j : ℕ) (st : ℤ × (ℕ → ℕ)) :
    ℤ × (ℕ → ℕ) :=
  (List.range j).foldl (fun s i => selStep Q rb sb i s) st

theorem selPre_succ {n k : ℕ} (Q : Fin k → PauliString n) (rb sb : ℕ → ℕ) (j : ℕ) (st : ℤ × (ℕ → ℕ)) :
    selPre Q rb sb (j + 1) st = selStep Q rb sb j (selPre Q rb sb j st) := by
  simp [selPre, List.range_succ, List.foldl_append]

theorem selPre_bits {n k : ℕ} (Q : Fin k → PauliString n) (rb sb : ℕ → ℕ) (st : ℤ × (ℕ → ℕ))
    (h : ∀ l < n, st.2 l ≤ 1) : ∀ j, ∀ l < n, (selPre Q rb sb j st).2 l ≤ 1 := by
  intro j
  induction j with
  | zero => simpa [selPre] using h
  | succ j ih =>
    rw [selPre_succ]; unfold selStep
    split_ifs
    · exact pStep_bits _ _
    · exact pStep_bits _ _
    · exact ih

/-- Registers the selection loop may change (besides the state bits). -/
def PFrame (a : ℕ) : Prop := a ≠ 19 ∧ a ≠ 20 ∧ a ≠ 21 ∧ a ≠ 22 ∧ a ≠ 23 ∧ a ≠ 24 ∧ a ≠ 26 ∧
  a ≠ 39 ∧ a ≠ 40 ∧ a ≠ 46

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

section ploop
variable {O : Oracles} {P : Program}

theorem ploopCode_spec {b rc rb rbit rsg : ℕ} (hP : CodeAt P b (ploopCode b rc rb rbit rsg))
    (hrc : PFrame rc) (hrb : PFrame rb) (hrbit : PFrame rbit) (hrsg : PFrame rsg)
    (hlt : rc < 64 ∧ rb < 64 ∧ rbit < 64 ∧ rsg < 64)
    (mem : ℕ → ℤ) (n k base BB SB V : ℕ) (Q : Fin k → PauliString n) (rbf sbf : ℕ → ℕ)
    (st : ℤ × (ℕ → ℕ))
    (h1 : mem 1 = 1) (h3 : mem 3 = 0) (h4 : mem 4 = 2) (h6 : mem 6 = 4) (h7 : mem 7 = n)
    (h8 : mem 8 = ((2 * n + 1 : ℕ) : ℤ)) (h25 : mem 25 = V) (h26 : mem 26 = st.1)
    (hv : ∀ l < n, mem (V + l) = (st.2 l : ℤ)) (hvb : ∀ l < n, st.2 l ≤ 1)
    (hmc : mem rc = k) (hmb : mem rb = base) (hmbit : mem rbit = BB) (hmsg : mem rsg = SB)
    (hQ : ListAt mem (base + 1) (List.ofFn (fun j => encPauli (Q j))).flatten)
    (hbits : ∀ i < k, mem (BB + i) = rbf i) (hsg : ∀ i < k, mem (SB + i) = sbf i)
    (hrbb : ∀ i < k, rbf i ≤ 1) (hsbb : ∀ i < k, sbf i ≤ 1)
    (hV : 64 ≤ V) (hbase : 64 ≤ base) (hBB : 64 ≤ BB) (hSB : 64 ≤ SB)
    (hdQ : base + 1 + k * (2 * n + 1) ≤ V ∨ V + n ≤ base + 1)
    (hdB : BB + k ≤ V ∨ V + n ≤ BB) (hdS : SB + k ≤ V ∨ V + n ≤ SB) :
    WP O P b mem (fun pc' mem' tt => pc' = b + 46 ∧
      mem' 26 = (selPre Q rbf sbf k st).1 ∧
      (∀ l < n, mem' (V + l) = ((selPre Q rbf sbf k st).2 l : ℤ)) ∧
      (∀ a, PFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem a) ∧
      tt ≤ k * (30 * n + 60) + 4) := by
  obtain ⟨hlc, hlb, hlbit, hlsg⟩ := hlt
  refine wp_const (hP.get 0 rfl) (by norm_num) ?_
  refine wp_add' (hP.get 1 rfl) (x := (base : ℤ)) (y := 1)
    (by simp [Function.update_apply, show rb ≠ 39 from hrb.2.2.2.2.2.2.2.1, hmb])
    (by simp [Function.update_apply, h1]) (r := ((base + 1 + 0 * (2 * n + 1) : ℕ) : ℤ)) (by simp) ?_
  refine (wp_loop (O := O) (P := P) (pc := b + 2)
    (fun j m => j ≤ k ∧ m 39 = ((k - j : ℕ) : ℤ) ∧ m 40 = ((base + 1 + (k - j) * (2 * n + 1) : ℕ) : ℤ) ∧
      m 26 = (selPre Q rbf sbf (k - j) st).1 ∧
      (∀ l < n, m (V + l) = ((selPre Q rbf sbf (k - j) st).2 l : ℤ)) ∧
      ∀ a, PFrame a → (∀ l < n, a ≠ V + l) → m a = mem a)
    (fun pc' mem' => pc' = b + 46 ∧ mem' 26 = (selPre Q rbf sbf k st).1 ∧
      (∀ l < n, mem' (V + l) = ((selPre Q rbf sbf k st).2 l : ℤ)) ∧
      (∀ a, PFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem a)) (30 * n + 60) 2 ?_ ?_ k _
    ⟨le_refl _, by simp, by simp [Function.update_apply],
      by simp [Function.update_apply, h26, selPre],
      fun l hl => by simp [Function.update_apply, show V + l ≠ 40 by omega, show V + l ≠ 39 by omega, hv l hl, selPre],
      fun a ha aV => by simp [Function.update_apply, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1]⟩).mono ?_
  · rintro j m ⟨hj, m39, m40, m26, mV, mfr⟩
    have hi : k - (j + 1) < k := by omega
    set i := k - (j + 1) with hi_def
    have hn : k - j = i + 1 := by omega
    have fr : ∀ a, PFrame a → a < 64 → m a = mem a := fun a ha hlt => mfr a ha (fun l _ => by omega)
    have pf : ∀ a, a < 19 → PFrame a := fun a ha => by unfold PFrame; omega
    have r1 := (fr 1 (pf 1 (by omega)) (by omega)).trans h1
    have r3 := (fr 3 (pf 3 (by omega)) (by omega)).trans h3
    have r6 := (fr 6 (pf 6 (by omega)) (by omega)).trans h6
    have r8 := (fr 8 (pf 8 (by omega)) (by omega)).trans h8
    have rc' := (fr rc hrc hlc).trans hmc
    have rbit' := (fr rbit hrbit hlbit).trans hmbit
    have rsg' := (fr rsg hrsg hlsg).trans hmsg
    have rbi : m (BB + i) = rbf i := (mfr _ (by unfold PFrame; omega) (fun l hl => by rcases hdB with h | h <;> omega)).trans (hbits i hi)
    have rsi : m (SB + i) = sbf i := (mfr _ (by unfold PFrame; omega) (fun l hl => by rcases hdS with h | h <;> omega)).trans (hsg i hi)
    have hcur := selPre_bits Q rbf sbf st hvb i
    have hrbi := hrbb i hi
    have hsbi := hsbb i hi
    -- common tail from `b + 43`
    have tail : ∀ (mm : ℕ → ℤ) (st' : ℤ × (ℕ → ℕ)) (sft : ℕ), sft ≤ 30 * n + 56 →
        st' = selPre Q rbf sbf (i + 1) st → mm 39 = (i : ℤ) → mm 1 = 1 →
        mm 40 = ((base + 1 + i * (2 * n + 1) : ℕ) : ℤ) → mm 8 = ((2 * n + 1 : ℕ) : ℤ) → mm 26 = st'.1 →
        (∀ l < n, mm (V + l) = (st'.2 l : ℤ)) → (∀ a, PFrame a → (∀ l < n, a ≠ V + l) → mm a = mem a) →
        WP O P (b + 43) mm (fun pc' mem' tt => (fun pc' mem' tt => pc' = b + 2 ∧
          (j ≤ k ∧ mem' 39 = ((k - j : ℕ) : ℤ) ∧ mem' 40 = ((base + 1 + (k - j) * (2 * n + 1) : ℕ) : ℤ) ∧
            mem' 26 = (selPre Q rbf sbf (k - j) st).1 ∧
            (∀ l < n, mem' (V + l) = ((selPre Q rbf sbf (k - j) st).2 l : ℤ)) ∧
            ∀ a, PFrame a → (∀ l < n, a ≠ V + l) → mem' a = mem a) ∧ tt ≤ 30 * n + 60) pc' mem' (tt + sft)) := by
      intro mm st' sft hsft hst mm39 mm1 mm40 mm8 mm26 mmV mmfr
      refine wp_add' (hP.get 43 rfl) mm40 mm8 (r := ((base + 1 + (i + 1) * (2 * n + 1) : ℕ) : ℤ))
        (by push_cast; ring) ?_
      refine wp_add' (hP.get 44 rfl) (x := (i : ℤ)) (y := 1) (by simp [Function.update_apply, mm39])
        (by simp [Function.update_apply, mm1]) rfl ?_
      refine wp_jmp (hP.get 45 rfl) ?_
      refine WP.done ⟨rfl, ⟨by omega, by simp [Function.update_apply]; omega, by simp [Function.update_apply, hn],
        by simp [Function.update_apply, mm26, hn, hst], fun l hl => by
          simp [Function.update_apply, show V + l ≠ 39 by omega, show V + l ≠ 40 by omega, mmV l hl, hn, hst],
        fun a ha aV => by simp [Function.update_apply, ha.2.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.1, mmfr a ha aV]⟩,
        by omega⟩
    refine wp_blt_t' (hP.get 2 rfl) m39 rc' (by omega) ?_
    refine wp_add' (hP.get 4 rfl) rbit' m39 (r := ((BB + i : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_load' (hP.get 5 rfl) (v := (rbf i : ℤ)) upd_eq
      (by simp [Function.update_apply, show BB + i ≠ 46 by omega, rbi]) ?_
    by_cases hr0 : rbf i = 0
    · refine wp_blt_t' (hP.get 6 rfl) (y := 1) upd_eq (by simp [Function.update_apply, r1]) (by omega) ?_
      refine (tail _ (selPre Q rbf sbf i st) 4 (by omega) (by rw [selPre_succ, selStep, if_neg (by omega)])
        (by simp [Function.update_apply, m39]) (by simp [Function.update_apply, r1])
        (by simp [Function.update_apply, m40]) (by simp [Function.update_apply, r8])
        (by simp [Function.update_apply, m26])
        (fun l hl => by simp [Function.update_apply, show V + l ≠ 46 by omega, mV l hl])
        (fun a ha aV => by simp [Function.update_apply, ha.2.2.2.2.2.2.2.2.2, mfr a ha aV])).mono
        (fun pc' mem' tt h => ⟨h.1, h.2.1, by omega⟩)
    · have hr1 : rbf i = 1 := by omega
      refine wp_blt_f' (hP.get 6 rfl) (y := 1) upd_eq (by simp [Function.update_apply, r1]) (by omega) ?_
      refine wp_add' (hP.get 7 rfl) (x := ((base + 1 + i * (2 * n + 1) : ℕ) : ℤ)) (y := 0)
        (by simp [Function.update_apply, m40]) (by simp [Function.update_apply, r3])
        (r := ((base + 1 + i * (2 * n + 1) : ℕ) : ℤ)) (by simp) ?_
      have hqi : qAt Q i = Q ⟨i, hi⟩ := by simp [qAt, hi]
      have hPi := listAt_encPauli (listAt_ofFn_pauli hQ i hi)
      obtain ⟨hk, hx, hz⟩ := hPi
      have hib : i * (2 * n + 1) + (2 * n + 1) ≤ k * (2 * n + 1) := by
        have := Nat.mul_le_mul_right (2 * n + 1) (show i + 1 ≤ k by omega); linarith
      have hfr : ∀ a, (base + 1 ≤ a ∧ a < base + 1 + k * (2 * n + 1)) →
          Function.update (Function.update (Function.update m 46 ((BB + i : ℕ) : ℤ)) 46 (rbf i : ℤ)) 24 ((base + 1 + i * (2 * n + 1) : ℕ) : ℤ) a = mem a := by
        intro a ha
        simp [Function.update_apply, show a ≠ 24 by omega, show a ≠ 46 by omega]
        exact mfr a (by unfold PFrame; omega) (fun l hl => by rcases hdQ with h | h <;> omega)
      refine (pauliCode_spec (ploopCode_pauli hP) _ n (qAt Q i).phase.val (base + 1 + i * (2 * n + 1)) V
        (selPre Q rbf sbf i st).1 (bitN (qAt Q i).x) (bitN (qAt Q i).z) (selPre Q rbf sbf i st).2
        (by simp [Function.update_apply, r1]) (by simp [Function.update_apply, (fr 4 (pf 4 (by omega)) (by omega)).trans h4])
        (by simp [Function.update_apply, r6]) (by simp [Function.update_apply, (fr 7 (pf 7 (by omega)) (by omega)).trans h7])
        (by simp [Function.update_apply]) (by simp [Function.update_apply, (fr 25 (by unfold PFrame; omega) (by omega)).trans h25])
        (by simp [Function.update_apply, m26]) (by omega) hV (by rcases hdQ with h | h <;> [right; left] <;> omega)
        (by rw [hfr _ ⟨by omega, by omega⟩, hqi, hk])
        (fun l hl => by rw [hfr _ ⟨by omega, by omega⟩, hqi, hx l hl])
        (fun l hl => by rw [hfr _ ⟨by omega, by omega⟩, hqi, hz l hl])
        (fun l hl => by simp [Function.update_apply, show V + l ≠ 24 by omega, show V + l ≠ 46 by omega, mV l hl])
        (fun l _ => bitN_le _ _) (fun l _ => bitN_le _ _) hcur).bind ?_
      rintro pc' m2 t2 ⟨rfl, m26', mV', mfr', ht2⟩
      have g : ∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 → a < 64 →
          m2 a = Function.update (Function.update (Function.update m 46 ((BB + i : ℕ) : ℤ)) 46 (rbf i : ℤ)) 24 ((base + 1 + i * (2 * n + 1) : ℕ) : ℤ) a :=
        fun a h19 h20 h21 h22 h23 h26 hlt => mfr' a h19 h20 h21 h22 h23 h26 (fun l _ => by omega)
      have g39 : m2 39 = (i : ℤ) := by rw [g 39 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [Function.update_apply, m39]
      have g1 : m2 1 = 1 := by rw [g 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [Function.update_apply, r1]
      have g40 : m2 40 = ((base + 1 + i * (2 * n + 1) : ℕ) : ℤ) := by rw [g 40 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [Function.update_apply, m40]
      have g8 : m2 8 = ((2 * n + 1 : ℕ) : ℤ) := by rw [g 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [Function.update_apply, r8]
      have g6 : m2 6 = 4 := by rw [g 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [Function.update_apply, r6]
      have grsg : m2 rsg = SB := by
        rw [g rsg hrsg.1 hrsg.2.1 hrsg.2.2.1 hrsg.2.2.2.1 hrsg.2.2.2.2.1 hrsg.2.2.2.2.2.2.1 hlsg]
        simp [Function.update_apply, hrsg.2.2.2.2.2.1, hrsg.2.2.2.2.2.2.2.2.2, rsg']
      have gsi : m2 (SB + i) = sbf i := by
        rw [mfr' _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun l hl => by rcases hdS with h | h <;> omega)]
        simp [Function.update_apply, show SB + i ≠ 24 by omega, show SB + i ≠ 46 by omega, rsi]
      have gfr : ∀ a, PFrame a → (∀ l < n, a ≠ V + l) → m2 a = mem a := by
        intro a ha aV
        rw [mfr' a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2.1 ha.2.2.2.2.2.2.1 aV]
        simp [Function.update_apply, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2, mfr a ha aV]
      have hps : pStep (qAt Q i) (selPre Q rbf sbf i st) =
          ((selPre Q rbf sbf i st).1 + 2 * ((qAt Q i).phase.val : ℤ) + 4 * (zcnt (bitN (qAt Q i).z) (selPre Q rbf sbf i st).2 n : ℤ),
           fun l => ((selPre Q rbf sbf i st).2 l + bitN (qAt Q i).x l) % 2) := rfl
      refine wp_add' (hP.get 39 rfl) grsg g39 (r := ((SB + i : ℕ) : ℤ)) (by push_cast; ring) ?_
      refine wp_load' (hP.get 40 rfl) (v := (sbf i : ℤ)) upd_eq (by simp [Function.update_apply, show SB + i ≠ 46 by omega, gsi]) ?_
      by_cases hs0 : sbf i = 0
      · refine wp_blt_t' (hP.get 41 rfl) (y := 1) upd_eq (by simp [Function.update_apply, g1]) (by omega) ?_
        refine (tail _ (pStep (qAt Q i) (selPre Q rbf sbf i st)) (t2 + 8) (by omega)
          (by rw [selPre_succ, selStep, if_pos hr1, if_neg (by omega)])
          (by simp [Function.update_apply, g39]) (by simp [Function.update_apply, g1])
          (by simp [Function.update_apply, g40]) (by simp [Function.update_apply, g8])
          (by simp [Function.update_apply, m26', hps])
          (fun l hl => by simp [Function.update_apply, show V + l ≠ 46 by omega, mV' l hl, hps])
          (fun a ha aV => by simp [Function.update_apply, ha.2.2.2.2.2.2.2.2.2, gfr a ha aV])).mono
          (fun pc' mem' tt h => ⟨h.1, h.2.1, by omega⟩)
      · have hs1 : sbf i = 1 := by omega
        refine wp_blt_f' (hP.get 41 rfl) (y := 1) upd_eq (by simp [Function.update_apply, g1]) (by omega) ?_
        refine wp_add' (hP.get 42 rfl) (x := (pStep (qAt Q i) (selPre Q rbf sbf i st)).1) (y := 4)
          (by simp [Function.update_apply, m26', hps]) (by simp [Function.update_apply, g6]) rfl ?_
        refine (tail _ ((pStep (qAt Q i) (selPre Q rbf sbf i st)).1 + 4, (pStep (qAt Q i) (selPre Q rbf sbf i st)).2)
          (t2 + 9) (by omega)
          (by rw [selPre_succ, selStep, if_pos hr1, if_pos hs1])
          (by simp [Function.update_apply, g39]) (by simp [Function.update_apply, g1])
          (by simp [Function.update_apply, g40]) (by simp [Function.update_apply, g8])
          (by simp [Function.update_apply, hps])
          (fun l hl => by simp [Function.update_apply, show V + l ≠ 46 by omega, show V + l ≠ 26 by omega, mV' l hl, hps])
          (fun a ha aV => by simp [Function.update_apply, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2.2.2, gfr a ha aV])).mono
          (fun pc' mem' tt h => ⟨h.1, h.2.1, by omega⟩)
  · rintro m ⟨hj, m39, m40, m26, mV, mfr⟩
    refine wp_blt_f' (hP.get 2 rfl) m39 ((mfr rc hrc (fun l _ => by omega)).trans hmc) (by simp) ?_
    refine wp_jmp (hP.get 3 rfl) ?_
    exact WP.done ⟨⟨rfl, by simpa using m26, fun l hl => by simpa using mV l hl, mfr⟩, le_refl _⟩
  · rintro pc' m' t ⟨h, ht⟩; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, by omega⟩

end ploop

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem CodeAt.sub {P : Program} {b : ℕ} {code : List Instr} (h : CodeAt P b code) (i : ℕ) (B : List Instr)
    (hB : (code.drop i).take B.length = B) : CodeAt P (b + i) B := by
  intro j hj
  have hl : i + j < code.length := by
    have := congrArg List.length hB
    simp at this; omega
  rw [add_assoc, h (i + j) hl]
  conv_rhs => rw [← hB]
  rw [List.getElem?_take_of_lt hj, List.getElem?_drop]

theorem CodeAt.flatten {P : Program} {b : ℕ} {ls : List (List Instr)} (h : CodeAt P b ls.flatten) :
    ∀ i (hi : i < ls.length), CodeAt P (b + ((ls.take i).map List.length).sum) ls[i] := by
  induction ls generalizing b with
  | nil => intro i hi; simp at hi
  | cons l ls ih =>
    intro i hi
    rw [List.flatten_cons] at h
    cases i with
    | zero => simpa using h.append_left
    | succ i =>
      have := ih h.append_right i (by simpa using hi)
      simpa [List.take_succ_cons, add_assoc] using this

/-! ## Block: one amplitude pass (noisy branch on `VA`, ideal branch on `WA`) -/
def passBlocks (b : ℕ) : List (List Instr) :=
  [ [ .add 48 41 9, .add 47 48 7, .add 25 12 3, .const 26 0 ],
    copyCode (b + 4), ploopCode (b + 13) 7 10 48 18, [ .add 31 2 1, .add 24 17 3 ],
    circCode (b + 61), ploopCode (b + 162) 9 11 41 14, [ .add 24 15 3 ], pauliCode (b + 209),
    [ .add 42 26 3, .add 25 13 3, .const 26 0 ], copyCode (b + 243), [ .add 31 2 1, .add 24 18 3 ],
    circCode (b + 254), cmpCode (b + 355),
    [ .add 46 44 44, .add 46 46 46, .add 46 46 44, .add 46 46 44, .add 46 46 44, .add 46 46 42,
      .add 49 26 26, .add 49 49 49, .add 49 49 26, .add 49 49 26, .add 49 49 26, .add 44 46 49 ] ]

def passCode (b : ℕ) : List Instr := (passBlocks b).flatten

theorem passCode_length (b : ℕ) : (passCode b).length = 380 := by
  simp [passCode, passBlocks, copyCode_length, ploopCode_length, circCode_length, pauliCode_length,
    cmpCode_length]

section pass
variable {P : Program} {b : ℕ}
theorem passCode_blk (h : CodeAt P b (passCode b)) (i : ℕ) (hi : i < 14) :
    CodeAt P (b + (((passBlocks b).take i).map List.length).sum) (passBlocks b)[i] :=
  CodeAt.flatten h i (by simp [passBlocks]; omega)
theorem passCode_c1 (h : CodeAt P b (passCode b)) : CodeAt P (b + 4) (copyCode (b + 4)) := by
  simpa [passBlocks] using passCode_blk h 1 (by norm_num)
theorem passCode_s (h : CodeAt P b (passCode b)) : CodeAt P (b + 13) (ploopCode (b + 13) 7 10 48 18) := by
  simpa [passBlocks, copyCode_length] using passCode_blk h 2 (by norm_num)
theorem passCode_k1 (h : CodeAt P b (passCode b)) : CodeAt P (b + 61) (circCode (b + 61)) := by
  simpa [passBlocks, copyCode_length, ploopCode_length] using passCode_blk h 4 (by norm_num)
theorem passCode_m (h : CodeAt P b (passCode b)) : CodeAt P (b + 162) (ploopCode (b + 162) 9 11 41 14) := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length] using passCode_blk h 5 (by norm_num)
theorem passCode_p (h : CodeAt P b (passCode b)) : CodeAt P (b + 209) (pauliCode (b + 209)) := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length] using passCode_blk h 7 (by norm_num)
theorem passCode_c2 (h : CodeAt P b (passCode b)) : CodeAt P (b + 243) (copyCode (b + 243)) := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length, pauliCode_length] using
    passCode_blk h 9 (by norm_num)
theorem passCode_k2 (h : CodeAt P b (passCode b)) : CodeAt P (b + 254) (circCode (b + 254)) := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length, pauliCode_length] using
    passCode_blk h 11 (by norm_num)
theorem passCode_cmp (h : CodeAt P b (passCode b)) : CodeAt P (b + 355) (cmpCode (b + 355)) := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length, pauliCode_length] using
    passCode_blk h 12 (by norm_num)
theorem passCode_i0 (h : CodeAt P b (passCode b)) :
    CodeAt P b [ .add 48 41 9, .add 47 48 7, .add 25 12 3, .const 26 0 ] := by
  simpa [passBlocks] using passCode_blk h 0 (by norm_num)
theorem passCode_i3 (h : CodeAt P b (passCode b)) : CodeAt P (b + 59) [ .add 31 2 1, .add 24 17 3 ] := by
  simpa [passBlocks, copyCode_length, ploopCode_length] using passCode_blk h 3 (by norm_num)
theorem passCode_i6 (h : CodeAt P b (passCode b)) : CodeAt P (b + 208) [ .add 24 15 3 ] := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length] using passCode_blk h 6 (by norm_num)
theorem passCode_i8 (h : CodeAt P b (passCode b)) :
    CodeAt P (b + 240) [ .add 42 26 3, .add 25 13 3, .const 26 0 ] := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length, pauliCode_length] using
    passCode_blk h 8 (by norm_num)
theorem passCode_i10 (h : CodeAt P b (passCode b)) : CodeAt P (b + 252) [ .add 31 2 1, .add 24 18 3 ] := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length, pauliCode_length] using
    passCode_blk h 10 (by norm_num)
theorem passCode_i13 (h : CodeAt P b (passCode b)) :
    CodeAt P (b + 368) [ .add 46 44 44, .add 46 46 46, .add 46 46 44, .add 46 46 44, .add 46 46 44,
      .add 46 46 42, .add 49 26 26, .add 49 49 49, .add 49 49 26, .add 49 49 26, .add 49 49 26,
      .add 44 46 49 ] := by
  simpa [passBlocks, copyCode_length, ploopCode_length, circCode_length, pauliCode_length, cmpCode_length] using
    passCode_blk h 13 (by norm_num)
end pass

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-- Cells a pass never changes. -/
def Keep (IB n : ℕ) (a : ℕ) : Prop :=
  a < 19 ∨ a = 41 ∨ (IB ≤ a ∧ (a < 2 * IB ∨ 2 * IB + n ≤ a) ∧ (a < 3 * IB ∨ 3 * IB + n ≤ a))

/-- The zero fault configuration. -/
def eZero (n T : ℕ) : FaultConfig n T := fun _ => ⟨0, 0, 0⟩

theorem listAt_eZero {mem : ℕ → ℤ} {n T Z : ℕ} (h : ∀ i < (T + 1) * (2 * n + 1), mem (Z + i) = 0) :
    ListAt mem Z (encFault (eZero n T)) := by
  intro j hj
  have hj' := hj
  rw [encFault_length] at hj'
  rw [h j hj']
  have hmem : ∀ x ∈ encFault (eZero n T), x = 0 := by
    intro x hx
    simp only [encFault, List.mem_flatten, List.mem_ofFn] at hx
    obtain ⟨l, ⟨i, rfl⟩, hx⟩ := hx
    simp [eZero, encPauli, encBits, List.mem_ofFn] at hx
    tauto
  exact (hmem _ (List.getElem_mem hj)).symm

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

section pass3
variable {O : Oracles} {P : Program} {b : ℕ}

set_option maxHeartbeats 4000000 in
theorem passCode_tail (hP : CodeAt P b (passCode b)) (mem : ℕ → ℤ)
    (n IB QB m Gmax : ℕ) (C : Circuit n) (xb v : ℕ → ℕ) (F TP φ : ℤ)
    (hAD : ∀ L ∈ C, ∀ g ∈ L, gateWF g) (hGmax : ∀ L ∈ C, L.length ≤ Gmax)
    (h1 : mem 1 = 1) (h2 : mem 2 = IB) (h3 : mem 3 = 0) (h4 : mem 4 = 2) (h5 : mem 5 = 3) (h6 : mem 6 = 4)
    (h7 : mem 7 = n) (h8 : mem 8 = ((2 * n + 1 : ℕ) : ℤ)) (h12 : mem 12 = ((2 * IB : ℕ) : ℤ))
    (h13 : mem 13 = ((3 * IB : ℕ) : ℤ))
    (h18 : mem 18 = ((7 * IB + (C.length + 1) * (2 * n + 1) : ℕ) : ℤ))
    (h26 : mem 26 = φ) (h43 : mem 43 = F) (h44 : mem 44 = TP) (h47 : mem 47 = ((QB + m + n : ℕ) : ℤ))
    (hIB : 64 ≤ IB) (hn : 2 * n + 1 ≤ IB)
    (hC : ListAt mem (IB + 1) (encCircuit C)) (hCL : IB + 1 + (encCircuit C).length ≤ 2 * IB)
    (hZ : ∀ i < (C.length + 1) * (2 * n + 1), mem (7 * IB + (C.length + 1) * (2 * n + 1) + i) = 0)
    (hQB : 4 * IB ≤ QB ∧ QB + m + 2 * n ≤ 5 * IB)
    (hxb : ∀ i < n, mem (QB + m + n + i) = xb i) (hxbb : ∀ i < n, xb i ≤ 1)
    (hv : ∀ i < n, mem (2 * IB + i) = v i) :
    WP O P (b + 240) mem (fun pc' mem' tt => pc' = b + 380 ∧
      mem' 44 = 7 * TP + φ + 7 * (circPre C (eZero n C.length) (C.length + 1) (0, xb)).1 ∧
      mem' 43 = F + (mism v (circPre C (eZero n C.length) (C.length + 1) (0, xb)).2 n : ℤ) ∧
      (∀ a, Keep IB n a → mem' a = mem a) ∧
      tt ≤ (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + 20 * n + 40) := by
  obtain ⟨hQB1, hQB2⟩ := hQB
  set NE := (C.length + 1) * (2 * n + 1) with hNE
  have hNEn : 2 * n + 1 ≤ NE := by rw [hNE]; nlinarith
  -- step 8: save the phase, switch to the ideal branch
  have hP8 := passCode_i8 hP
  refine wp_add' (hP8.get 0 rfl) h26 h3 (r := φ) (by simp) ?_
  refine wp_add' (hP8.get 1 rfl) (x := ((3 * IB : ℕ) : ℤ)) (y := 0) (by simp [Function.update_apply, h13])
    (by simp [Function.update_apply, h3]) (r := ((3 * IB : ℕ) : ℤ)) (by simp) ?_
  refine wp_const (hP8.get 2 rfl) (by norm_num) ?_
  set m8 := Function.update (Function.update (Function.update mem 42 φ) 25 ((3 * IB : ℕ) : ℤ)) 26 0 with hm8
  have e8 : ∀ a, a ≠ 42 → a ≠ 25 → a ≠ 26 → m8 a = mem a := by
    intro a h42 h25 h26; simp [hm8, Function.update_apply, h42, h25, h26]
  -- step 9: copy x into WA
  refine (copyCode_spec (passCode_c2 hP) m8 n (QB + m + n) (3 * IB) xb
    (by rw [e8 1 (by decide) (by decide) (by decide), h1]) (by rw [e8 7 (by decide) (by decide) (by decide), h7])
    (by rw [e8 47 (by decide) (by decide) (by decide), h47]) (by simp [hm8, Function.update_apply]) (by omega) (by omega)
    (by omega) (fun i hi => by rw [e8 _ (by omega) (by omega) (by omega), hxb i hi])).bind ?_
  rintro pc9 m9 t9 ⟨rfl, m9W, m9fr, ht9⟩
  have e9 : ∀ a, a ≠ 42 → a ≠ 25 → a ≠ 26 → a ≠ 39 → a ≠ 46 → a ≠ 49 → (∀ i < n, a ≠ 3 * IB + i) →
      m9 a = mem a := fun a h42 h25 h26 h39 h46 h49 hW => (m9fr a h39 h46 h49 hW).trans (e8 a h42 h25 h26)
  -- step 10: circuit pointer and the zero faults
  have hP10 := passCode_i10 hP
  refine wp_add' (hP10.get 0 rfl)
    ((e9 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h2)
    ((e9 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h1)
    (r := ((IB + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP10.get 1 rfl) (x := ((7 * IB + NE : ℕ) : ℤ)) (y := 0)
    (by simp [Function.update_apply,
      (e9 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h18])
    (by simp [Function.update_apply,
      (e9 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h3])
    (r := ((7 * IB + NE : ℕ) : ℤ)) (by simp) ?_
  set m10 := Function.update (Function.update m9 31 ((IB + 1 : ℕ) : ℤ)) 24 ((7 * IB + NE : ℕ) : ℤ) with hm10
  have e10 : ∀ a, a ≠ 31 → a ≠ 24 → m10 a = m9 a := by
    intro a h31 h24; simp [hm10, Function.update_apply, h31, h24]
  have r10 : ∀ a, a < 19 → m10 a = mem a := fun a ha => by
    rw [e10 a (by omega) (by omega), e9 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i _ => by omega)]
  have hCf : ListAt m10 (IB + 1) (encCircuit C) := ListAt.frame hC (fun j hj => by
    rw [e10 _ (by omega) (by omega), e9 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i _ => by omega)])
  have hZf : ListAt m10 (7 * IB + NE) (encFault (eZero n C.length)) := listAt_eZero (fun i hi => by
    rw [e10 _ (by omega) (by omega), e9 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun i _ => by omega), hZ i hi])
  -- step 11: the ideal circuit on WA
  refine (circCode_spec (passCode_k2 hP) m10 n (3 * IB) (IB + 1) (7 * IB + NE) Gmax C (eZero n C.length) (0, xb)
    (by omega) (by omega) (by omega) hAD hGmax
    ((r10 1 (by omega)).trans h1) ((r10 3 (by omega)).trans h3) ((r10 4 (by omega)).trans h4)
    ((r10 5 (by omega)).trans h5) ((r10 6 (by omega)).trans h6) ((r10 7 (by omega)).trans h7)
    ((r10 8 (by omega)).trans h8)
    (by rw [e10 25 (by decide) (by decide), m9fr 25 (by decide) (by decide) (by decide) (fun i _ => by omega)];
        simp [hm8, Function.update_apply])
    (by simp [hm10, Function.update_apply]) (by simp [hm10, Function.update_apply])
    (by rw [e10 26 (by decide) (by decide), m9fr 26 (by decide) (by decide) (by decide) (fun i _ => by omega)];
        simp [hm8, Function.update_apply])
    (fun l hl => by rw [e10 _ (by omega) (by omega), m9W l hl])
    (by left; omega) (by right; omega) hCf hZf hxbb).bind ?_
  rintro pc11 m11 t11 ⟨rfl, m11_31, m11_24, m11ph, m11W, m11fr, ht11⟩
  have cfr : ∀ a, (a < 19 ∨ 38 < a ∨ a = 25) → CircFrame a := by intro a ha; unfold CircFrame; omega
  have e11 : ∀ a, (a < 19 ∨ 38 < a) → a ≠ 42 → a ≠ 39 → a ≠ 46 → a ≠ 49 → (∀ i < n, a ≠ 3 * IB + i) →
      m11 a = mem a := fun a ha h42 h39 h46 h49 hW => by
    rw [m11fr a (cfr a (by omega)) hW, e10 a (by omega) (by omega),
      e9 a h42 (by omega) (by omega) h39 h46 h49 hW]
  have g11_42 : m11 42 = φ := by
    rw [m11fr 42 (cfr 42 (by omega)) (fun i _ => by omega), e10 42 (by decide) (by decide),
      m9fr 42 (by decide) (by decide) (by decide) (fun i _ => by omega)]; simp [hm8, Function.update_apply]
  set wst := circPre C (eZero n C.length) (C.length + 1) (0, xb) with hwst
  -- step 12: compare the two branches
  refine (cmpCode_spec (passCode_cmp hP) m11 n (2 * IB) (3 * IB) F v wst.2
    ((e11 1 (by omega) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h1)
    ((e11 7 (by omega) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h7)
    ((e11 12 (by omega) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h12)
    ((e11 13 (by omega) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h13)
    ((e11 43 (by omega) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h43)
    (by omega) (by omega)
    (fun i hi => by rw [e11 _ (by omega) (by omega) (by omega) (by omega) (by omega) (fun j _ => by omega), hv i hi])
    m11W).bind ?_
  rintro pc12 m12 t12 ⟨rfl, m12_43, m12fr, ht12⟩
  -- step 13: TP := 7 TP + φ + 7 ψ
  have hP13 := passCode_i13 hP
  have g44 : m12 44 = TP := by
    rw [m12fr 44 (by decide) (by decide) (by decide) (by decide),
      e11 44 (by omega) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega), h44]
  have g42 : m12 42 = φ := by rw [m12fr 42 (by decide) (by decide) (by decide) (by decide), g11_42]
  have g26 : m12 26 = wst.1 := by rw [m12fr 26 (by decide) (by decide) (by decide) (by decide), m11ph]
  refine wp_add' (hP13.get 0 rfl) g44 g44 (r := 2 * TP) (by ring) ?_
  refine wp_add' (hP13.get 1 rfl) upd_eq upd_eq (r := 4 * TP) (by ring) ?_
  refine wp_add' (hP13.get 2 rfl) (y := TP) upd_eq (by simp [Function.update_apply, g44]) (r := 5 * TP) (by ring) ?_
  refine wp_add' (hP13.get 3 rfl) (y := TP) upd_eq (by simp [Function.update_apply, g44]) (r := 6 * TP) (by ring) ?_
  refine wp_add' (hP13.get 4 rfl) (y := TP) upd_eq (by simp [Function.update_apply, g44]) (r := 7 * TP) (by ring) ?_
  refine wp_add' (hP13.get 5 rfl) (y := φ) upd_eq (by simp [Function.update_apply, g42]) (r := 7 * TP + φ) rfl ?_
  refine wp_add' (hP13.get 6 rfl) (x := wst.1) (y := wst.1) (by simp [Function.update_apply, g26])
    (by simp [Function.update_apply, g26]) (r := 2 * wst.1) (by ring) ?_
  refine wp_add' (hP13.get 7 rfl) upd_eq upd_eq (r := 4 * wst.1) (by ring) ?_
  refine wp_add' (hP13.get 8 rfl) (y := wst.1) upd_eq (by simp [Function.update_apply, g26]) (r := 5 * wst.1) (by ring) ?_
  refine wp_add' (hP13.get 9 rfl) (y := wst.1) upd_eq (by simp [Function.update_apply, g26]) (r := 6 * wst.1) (by ring) ?_
  refine wp_add' (hP13.get 10 rfl) (y := wst.1) upd_eq (by simp [Function.update_apply, g26]) (r := 7 * wst.1) (by ring) ?_
  refine wp_add' (hP13.get 11 rfl) (x := 7 * TP + φ) (by simp [Function.update_apply]) upd_eq rfl ?_
  refine WP.done ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply]
  · simp [Function.update_apply, m12_43]
  · intro a ha
    have h44 : a ≠ 44 := by unfold Keep at ha; omega
    have h46 : a ≠ 46 := by unfold Keep at ha; omega
    have h49 : a ≠ 49 := by unfold Keep at ha; omega
    simp only [Function.update_apply, h44, h46, h49, if_false]
    rw [m12fr a (by unfold Keep at ha; omega) h46 h49 (by unfold Keep at ha; omega),
      e11 a (by unfold Keep at ha; omega) (by unfold Keep at ha; omega) (by unfold Keep at ha; omega) h46 h49
        (fun i hi => by unfold Keep at ha; omega)]
  · omega

end pass3

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

section pass2
variable {O : Oracles} {P : Program} {b : ℕ}

set_option maxHeartbeats 4000000 in
theorem passCode_spec (hP : CodeAt P b (passCode b)) (mem : ℕ → ℤ)
    (n m IB L pS pM QB Gmax : ℕ) (C : Circuit n) (e : FaultConfig n C.length)
    (S : Fin n → PauliString n) (M : Fin m → PauliString n) (Ps : PauliString n)
    (sb rb ab xb : ℕ → ℕ) (F TP : ℤ)
    (hAD : ∀ L ∈ C, ∀ g ∈ L, gateWF g) (hGmax : ∀ L ∈ C, L.length ≤ Gmax)
    (h1 : mem 1 = 1) (h2 : mem 2 = IB) (h3 : mem 3 = 0) (h4 : mem 4 = 2) (h5 : mem 5 = 3) (h6 : mem 6 = 4)
    (h7 : mem 7 = n) (h8 : mem 8 = ((2 * n + 1 : ℕ) : ℤ)) (h9 : mem 9 = m) (h10 : mem 10 = pS)
    (h11 : mem 11 = pM) (h12 : mem 12 = ((2 * IB : ℕ) : ℤ)) (h13 : mem 13 = ((3 * IB : ℕ) : ℤ))
    (h14 : mem 14 = ((4 * IB : ℕ) : ℤ)) (h15 : mem 15 = ((5 * IB : ℕ) : ℤ))
    (h17 : mem 17 = ((7 * IB : ℕ) : ℤ)) (h18 : mem 18 = ((7 * IB + (C.length + 1) * (2 * n + 1) : ℕ) : ℤ))
    (h41 : mem 41 = QB) (h43 : mem 43 = F) (h44 : mem 44 = TP)
    (hIB : 64 ≤ IB) (hL : L ≤ IB) (hn : 2 * n + 1 ≤ IB) (hm : 3 * m + 4 * n ≤ IB)
    (hC : ListAt mem (IB + 1) (encCircuit C)) (hCL : 1 + (encCircuit C).length ≤ L)
    (hS : ListAt mem pS (encPaulis S)) (hSL : IB ≤ pS ∧ pS + 1 + n * (2 * n + 1) ≤ IB + L)
    (hM : ListAt mem pM (encPaulis M)) (hML : IB ≤ pM ∧ pM + 1 + m * (2 * n + 1) ≤ IB + L)
    (hE : ListAt mem (7 * IB) (encFault e))
    (hZ : ∀ i < (C.length + 1) * (2 * n + 1), mem (7 * IB + (C.length + 1) * (2 * n + 1) + i) = 0)
    (hPs : ListAt mem (5 * IB) (encPauli Ps))
    (hQB : 4 * IB + m ≤ QB ∧ QB + m + 2 * n ≤ 4 * IB + 3 * m + 4 * n)
    (hsb : ∀ i < m, mem (4 * IB + i) = sb i) (hrb : ∀ i < m, mem (QB + i) = rb i)
    (hab : ∀ i < n, mem (QB + m + i) = ab i) (hxb : ∀ i < n, mem (QB + m + n + i) = xb i)
    (hsbb : ∀ i < m, sb i ≤ 1) (hrbb : ∀ i < m, rb i ≤ 1) (habb : ∀ i < n, ab i ≤ 1) (hxbb : ∀ i < n, xb i ≤ 1) :
    WP O P b mem (fun pc' mem' tt => pc' = b + 380 ∧
      mem' 44 = 7 * TP + (pStep Ps (selPre M rb sb m (circPre C e (C.length + 1)
          (selPre S ab (fun _ => 0) n (0, xb))))).1 + 7 * (circPre C (eZero n C.length) (C.length + 1) (0, xb)).1 ∧
      mem' 43 = F + (mism (pStep Ps (selPre M rb sb m (circPre C e (C.length + 1)
          (selPre S ab (fun _ => 0) n (0, xb))))).2 (circPre C (eZero n C.length) (C.length + 1) (0, xb)).2 n : ℤ) ∧
      (∀ a, Keep IB n a → mem' a = mem a) ∧
      tt ≤ 2 * (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + (n + m) * (30 * n + 60) + 100 * n + 200) := by
  obtain ⟨hQB1, hQB2⟩ := hQB
  obtain ⟨hS1, hS2⟩ := hSL
  obtain ⟨hM1, hM2⟩ := hML
  set NE := (C.length + 1) * (2 * n + 1) with hNE
  have hNEn : 2 * n + 1 ≤ NE := by rw [hNE]; nlinarith
  have hP0 := passCode_i0 hP
  -- step 0: set the bit bases and the state registers
  refine wp_add' (hP0.get 0 rfl) h41 h9 (r := ((QB + m : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP0.get 1 rfl) (x := ((QB + m : ℕ) : ℤ)) (y := (n : ℤ)) upd_eq
    (by simp [Function.update_apply, h7]) (r := ((QB + m + n : ℕ) : ℤ))
    (by push_cast; ring) ?_
  refine wp_add' (hP0.get 2 rfl) (x := ((2 * IB : ℕ) : ℤ)) (y := 0) (by simp [Function.update_apply, h12])
    (by simp [Function.update_apply, h3])
    (r := ((2 * IB : ℕ) : ℤ)) (by simp) ?_
  refine wp_const (hP0.get 3 rfl) (by norm_num) ?_
  set m0 := Function.update (Function.update (Function.update (Function.update mem 48 ((QB + m : ℕ) : ℤ)) 47
    ((QB + m + n : ℕ) : ℤ)) 25 ((2 * IB : ℕ) : ℤ)) 26 0 with hm0
  have e0 : ∀ a, a ≠ 48 → a ≠ 47 → a ≠ 25 → a ≠ 26 → m0 a = mem a := by
    intro a h48 h47 h25 h26; simp [hm0, Function.update_apply, h48, h47, h25, h26]
  -- step 1: copy x into VA
  refine (copyCode_spec (passCode_c1 hP) m0 n (QB + m + n) (2 * IB) xb
    (by rw [e0 1 (by decide) (by decide) (by decide) (by decide), h1])
    (by rw [e0 7 (by decide) (by decide) (by decide) (by decide), h7])
    (by simp [hm0, Function.update_apply]) (by simp [hm0, Function.update_apply]) (by omega) (by omega)
    (by omega) (fun i hi => by rw [e0 _ (by omega) (by omega) (by omega) (by omega), hxb i hi])).bind ?_
  rintro pc1 m1 t1 ⟨rfl, m1V, m1fr, ht1⟩
  have e1 : ∀ a, a ≠ 48 → a ≠ 47 → a ≠ 25 → a ≠ 26 → a ≠ 39 → a ≠ 46 → a ≠ 49 → (∀ i < n, a ≠ 2 * IB + i) →
      m1 a = mem a := fun a h48 h47 h25 h26 h39 h46 h49 hV => (m1fr a h39 h46 h49 hV).trans (e0 a h48 h47 h25 h26)
  have r1 : ∀ a, a < 19 → a ≠ 25 → m1 a = mem a := fun a ha h25 =>
    e1 a (by omega) (by omega) h25 (by omega) (by omega) (by omega) (by omega) (fun i _ => by omega)
  have g25 : m1 25 = ((2 * IB : ℕ) : ℤ) := by
    rw [m1fr 25 (by decide) (by decide) (by decide) (fun i _ => by omega)]; simp [hm0, Function.update_apply]
  have g26 : m1 26 = 0 := by
    rw [m1fr 26 (by decide) (by decide) (by decide) (fun i _ => by omega)]; simp [hm0, Function.update_apply]
  have g48 : m1 48 = ((QB + m : ℕ) : ℤ) := by
    rw [m1fr 48 (by decide) (by decide) (by decide) (fun i _ => by omega)]; simp [hm0, Function.update_apply]
  have g47 : m1 47 = ((QB + m + n : ℕ) : ℤ) := by
    rw [m1fr 47 (by decide) (by decide) (by decide) (fun i _ => by omega)]; simp [hm0, Function.update_apply]
  have big1 : ∀ a, IB ≤ a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → m1 a = mem a := fun a ha hV =>
    e1 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i _ => by omega)
  have hSf : ListAt mem (pS + 1) (List.ofFn (fun j => encPauli (S j))).flatten := by
    have := (ListAt.append.1 (show ListAt mem pS ([(n : ℤ)] ++ (List.ofFn fun j => encPauli (S j)).flatten) from hS)).2
    simpa using this
  have hSflen : (List.ofFn (fun j => encPauli (S j))).flatten.length = n * (2 * n + 1) := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, encPauli_length, List.sum_ofFn]
  -- step 2: the stabilizer-tableau product `S^a`
  refine (ploopCode_spec (passCode_s hP) (by unfold PFrame; omega) (by unfold PFrame; omega)
    (by unfold PFrame; omega) (by unfold PFrame; omega) (by omega) m1 n n pS (QB + m) (7 * IB + NE) (2 * IB)
    S ab (fun _ => 0) (0, xb) ((r1 1 (by omega) (by omega)).trans h1) ((r1 3 (by omega) (by omega)).trans h3)
    ((r1 4 (by omega) (by omega)).trans h4) ((r1 6 (by omega) (by omega)).trans h6)
    ((r1 7 (by omega) (by omega)).trans h7) ((r1 8 (by omega) (by omega)).trans h8) g25 g26
    (fun l hl => m1V l hl) hxbb ((r1 7 (by omega) (by omega)).trans h7) ((r1 10 (by omega) (by omega)).trans h10)
    g48 ((r1 18 (by omega) (by omega)).trans h18)
    (ListAt.frame hSf (fun j hj => by rw [hSflen] at hj; exact big1 _ (by omega) (by omega)))
    (fun i hi => by rw [big1 _ (by omega) (by omega), hab i hi])
    (fun i hi => by rw [big1 _ (by omega) (by omega), hZ i (by omega)]; simp)
    habb (fun _ _ => by norm_num) (by omega) (by omega) (by omega) (by omega)
    (by left; omega) (by right; omega) (by right; omega)).bind ?_
  rintro pc2 m2 t2 ⟨rfl, m2ph, m2V, m2fr, ht2⟩
  have pfr : ∀ a, (a < 19 ∨ 46 < a ∨ a = 25 ∨ a = 41 ∨ a = 42 ∨ a = 43 ∨ a = 44 ∨ a = 45) → PFrame a := by
    intro a ha; unfold PFrame; omega
  have big2 : ∀ a, IB ≤ a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → m2 a = mem a := fun a ha hV =>
    (m2fr a (pfr a (by omega)) (fun i _ => by omega)).trans (big1 a ha hV)
  have r2 : ∀ a, a < 19 → a ≠ 25 → m2 a = mem a := fun a ha h25 =>
    (m2fr a (pfr a (by omega)) (fun i _ => by omega)).trans (r1 a ha h25)
  have g2_25 : m2 25 = ((2 * IB : ℕ) : ℤ) := (m2fr 25 (pfr 25 (by omega)) (fun i _ => by omega)).trans g25
  have g2_47 : m2 47 = ((QB + m + n : ℕ) : ℤ) := (m2fr 47 (pfr 47 (by omega)) (fun i _ => by omega)).trans g47
  have g2_48 : m2 48 = ((QB + m : ℕ) : ℤ) := (m2fr 48 (pfr 48 (by omega)) (fun i _ => by omega)).trans g48
  have g2_41 : m2 41 = (QB : ℤ) := (m2fr 41 (pfr 41 (by omega)) (fun i _ => by omega)).trans
    ((e1 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h41)
  have g2_43 : m2 43 = F := (m2fr 43 (pfr 43 (by omega)) (fun i _ => by omega)).trans
    ((e1 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h43)
  have g2_44 : m2 44 = TP := (m2fr 44 (pfr 44 (by omega)) (fun i _ => by omega)).trans
    ((e1 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega)).trans h44)
  set stS := selPre S ab (fun _ => 0) n (0, xb) with hstS
  have hstSb : ∀ l < n, stS.2 l ≤ 1 := selPre_bits S ab (fun _ => 0) (0, xb) hxbb n
  -- step 3: circuit pointer and fault pointer
  have hP3 := passCode_i3 hP
  refine wp_add' (hP3.get 0 rfl) ((r2 2 (by omega) (by omega)).trans h2) ((r2 1 (by omega) (by omega)).trans h1)
    (r := ((IB + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP3.get 1 rfl) (x := ((7 * IB : ℕ) : ℤ)) (y := 0)
    (by simp [Function.update_apply, (r2 17 (by omega) (by omega)).trans h17])
    (by simp [Function.update_apply, (r2 3 (by omega) (by omega)).trans h3]) (r := ((7 * IB : ℕ) : ℤ)) (by simp) ?_
  set m3 := Function.update (Function.update m2 31 ((IB + 1 : ℕ) : ℤ)) 24 ((7 * IB : ℕ) : ℤ) with hm3
  have e3 : ∀ a, a ≠ 31 → a ≠ 24 → m3 a = m2 a := by
    intro a h31 h24; simp [hm3, Function.update_apply, h31, h24]
  have hCf : ListAt m3 (IB + 1) (encCircuit C) := ListAt.frame hC (fun j hj => by
    rw [e3 _ (by omega) (by omega), big2 _ (by omega) (by omega)])
  have hEf : ListAt m3 (7 * IB) (encFault e) := ListAt.frame hE (fun j hj => by
    rw [encFault_length] at hj
    rw [e3 _ (by omega) (by omega), big2 _ (by omega) (by omega)])
  -- step 4: the noisy circuit
  refine (circCode_spec (passCode_k1 hP) m3 n (2 * IB) (IB + 1) (7 * IB) Gmax C e stS (by omega) (by omega)
    (by omega) hAD hGmax
    (by rw [e3 1 (by decide) (by decide), r2 1 (by omega) (by omega), h1])
    (by rw [e3 3 (by decide) (by decide), r2 3 (by omega) (by omega), h3])
    (by rw [e3 4 (by decide) (by decide), r2 4 (by omega) (by omega), h4])
    (by rw [e3 5 (by decide) (by decide), r2 5 (by omega) (by omega), h5])
    (by rw [e3 6 (by decide) (by decide), r2 6 (by omega) (by omega), h6])
    (by rw [e3 7 (by decide) (by decide), r2 7 (by omega) (by omega), h7])
    (by rw [e3 8 (by decide) (by decide), r2 8 (by omega) (by omega), h8])
    (by rw [e3 25 (by decide) (by decide), g2_25])
    (by simp [hm3, Function.update_apply]) (by simp [hm3, Function.update_apply])
    (by rw [e3 26 (by decide) (by decide), m2ph])
    (fun l hl => by rw [e3 _ (by omega) (by omega), m2V l hl])
    (by left; omega) (by right; omega) hCf hEf hstSb).bind ?_
  rintro pc4 m4 t4 ⟨rfl, m4_31, m4_24, m4ph, m4V, m4fr, ht4⟩
  have cfr : ∀ a, (a < 19 ∨ 38 < a ∨ a = 25) → CircFrame a := by intro a ha; unfold CircFrame; omega
  have big4 : ∀ a, IB ≤ a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → m4 a = mem a := fun a ha hV => by
    rw [m4fr a (cfr a (by omega)) (fun i _ => by omega), e3 _ (by omega) (by omega), big2 a ha hV]
  have r4 : ∀ a, a < 19 → a ≠ 25 → m4 a = mem a := fun a ha h25 => by
    rw [m4fr a (cfr a (by omega)) (fun i _ => by omega), e3 _ (by omega) (by omega), r2 a ha h25]
  have up4 : ∀ a, 38 < a → a < 64 → m4 a = m2 a := fun a ha hb => by
    rw [m4fr a (cfr a (by omega)) (fun i _ => by omega), e3 _ (by omega) (by omega)]
  have g4_25 : m4 25 = ((2 * IB : ℕ) : ℤ) := by
    rw [m4fr 25 (cfr 25 (by omega)) (fun i _ => by omega), e3 _ (by omega) (by omega), g2_25]
  set stC := circPre C e (C.length + 1) stS with hstC
  have hstCb : ∀ l < n, stC.2 l ≤ 1 := circPre_bits C e stS hstSb _
  have hMf : ListAt mem (pM + 1) (List.ofFn (fun j => encPauli (M j))).flatten := by
    have := (ListAt.append.1 (show ListAt mem pM ([(m : ℤ)] ++ (List.ofFn fun j => encPauli (M j)).flatten) from hM)).2
    simpa using this
  have hMflen : (List.ofFn (fun j => encPauli (M j))).flatten.length = m * (2 * n + 1) := by
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, encPauli_length, List.sum_ofFn]
  -- step 5: the checks `M^r` with syndrome signs
  refine (ploopCode_spec (passCode_m hP) (by unfold PFrame; omega) (by unfold PFrame; omega)
    (by unfold PFrame; omega) (by unfold PFrame; omega) (by omega) m4 n m pM QB (4 * IB) (2 * IB)
    M rb sb stC ((r4 1 (by omega) (by omega)).trans h1) ((r4 3 (by omega) (by omega)).trans h3)
    ((r4 4 (by omega) (by omega)).trans h4) ((r4 6 (by omega) (by omega)).trans h6)
    ((r4 7 (by omega) (by omega)).trans h7) ((r4 8 (by omega) (by omega)).trans h8) g4_25 m4ph
    m4V hstCb ((r4 9 (by omega) (by omega)).trans h9) ((r4 11 (by omega) (by omega)).trans h11)
    ((up4 41 (by omega) (by omega)).trans g2_41) ((r4 14 (by omega) (by omega)).trans h14)
    (ListAt.frame hMf (fun j hj => by rw [hMflen] at hj; exact big4 _ (by omega) (by omega)))
    (fun i hi => by rw [big4 _ (by omega) (by omega), hrb i hi])
    (fun i hi => by rw [big4 _ (by omega) (by omega), hsb i hi])
    hrbb hsbb (by omega) (by omega) (by omega) (by omega)
    (by left; omega) (by right; omega) (by right; omega)).bind ?_
  rintro pc5 m5 t5 ⟨rfl, m5ph, m5V, m5fr, ht5⟩
  have big5 : ∀ a, IB ≤ a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → m5 a = mem a := fun a ha hV =>
    (m5fr a (pfr a (by omega)) (fun i _ => by omega)).trans (big4 a ha hV)
  have r5 : ∀ a, a < 19 → a ≠ 25 → m5 a = mem a := fun a ha h25 =>
    (m5fr a (pfr a (by omega)) (fun i _ => by omega)).trans (r4 a ha h25)
  have up5 : ∀ a, 46 < a → a < 64 → m5 a = m2 a := fun a ha hb =>
    (m5fr a (pfr a (by omega)) (fun i _ => by omega)).trans (up4 a (by omega) hb)
  have g5_25 : m5 25 = ((2 * IB : ℕ) : ℤ) := (m5fr 25 (pfr 25 (by omega)) (fun i _ => by omega)).trans g4_25
  set stM := selPre M rb sb m stC with hstM
  have hstMb : ∀ l < n, stM.2 l ≤ 1 := selPre_bits M rb sb stC hstCb m
  -- step 6: the decoder's Pauli
  have hP6 := passCode_i6 hP
  refine wp_add' (hP6.get 0 rfl) ((r5 15 (by omega) (by omega)).trans h15) ((r5 3 (by omega) (by omega)).trans h3)
    (r := ((5 * IB : ℕ) : ℤ)) (by simp) ?_
  obtain ⟨hPk, hPx, hPz⟩ := listAt_encPauli hPs
  refine (pauliCode_spec (passCode_p hP) (Function.update m5 24 ((5 * IB : ℕ) : ℤ)) n Ps.phase.val (5 * IB) (2 * IB)
    stM.1 (bitN Ps.x) (bitN Ps.z) stM.2
    (by simp [Function.update_apply, (r5 1 (by omega) (by omega)).trans h1])
    (by simp [Function.update_apply, (r5 4 (by omega) (by omega)).trans h4])
    (by simp [Function.update_apply, (r5 6 (by omega) (by omega)).trans h6])
    (by simp [Function.update_apply, (r5 7 (by omega) (by omega)).trans h7])
    (by simp [Function.update_apply]) (by simp [Function.update_apply, g5_25])
    (by simp [Function.update_apply, m5ph]) (by omega) (by omega) (by left; omega)
    (by rw [upd_ne (show 5 * IB ≠ 24 by omega), big5 (5 * IB) (by omega) (by omega)]; exact hPk)
    (fun i hi => by rw [upd_ne (show 5 * IB + 1 + i ≠ 24 by omega), big5 _ (by omega) (by omega)]; exact hPx i hi)
    (fun i hi => by rw [upd_ne (show 5 * IB + 1 + n + i ≠ 24 by omega), big5 _ (by omega) (by omega)]; exact hPz i hi)
    (fun l hl => by simp [Function.update_apply, show 2 * IB + l ≠ 24 by omega, m5V l hl])
    (fun _ _ => bitN_le _ _) (fun _ _ => bitN_le _ _) hstMb).bind ?_
  rintro pc7 m7 t7 ⟨rfl, m7ph, m7V, m7fr, ht7⟩
  have e7 : ∀ a, a ≠ 19 → a ≠ 20 → a ≠ 21 → a ≠ 22 → a ≠ 23 → a ≠ 26 → a ≠ 24 → (∀ i < n, a ≠ 2 * IB + i) →
      m7 a = m5 a := fun a h19 h20 h21 h22 h23 h26 h24 hV => by
    rw [m7fr a h19 h20 h21 h22 h23 h26 hV]; simp [Function.update_apply, h24]
  have r7 : ∀ a, a < 19 → a ≠ 25 → m7 a = mem a := fun a ha h25 => by
    rw [e7 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i _ => by omega),
      r5 a ha h25]
  have big7 : ∀ a, IB ≤ a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → m7 a = mem a := fun a ha hV => by
    rw [e7 a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun i _ => by omega),
      big5 a ha hV]
  have hps : pStep Ps stM = (stM.1 + 2 * (Ps.phase.val : ℤ) + 4 * (zcnt (bitN Ps.z) stM.2 n : ℤ),
      fun l => (stM.2 l + bitN Ps.x l) % 2) := rfl
  refine ((passCode_tail hP m7 n IB QB m Gmax C xb (pStep Ps stM).2 F TP (pStep Ps stM).1 hAD hGmax
    ((r7 1 (by omega) (by omega)).trans h1) ((r7 2 (by omega) (by omega)).trans h2)
    ((r7 3 (by omega) (by omega)).trans h3) ((r7 4 (by omega) (by omega)).trans h4)
    ((r7 5 (by omega) (by omega)).trans h5) ((r7 6 (by omega) (by omega)).trans h6)
    ((r7 7 (by omega) (by omega)).trans h7) ((r7 8 (by omega) (by omega)).trans h8)
    ((r7 12 (by omega) (by omega)).trans h12) ((r7 13 (by omega) (by omega)).trans h13)
    ((r7 18 (by omega) (by omega)).trans h18) (by rw [m7ph, hps])
    (by rw [e7 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega),
      m5fr 43 (pfr 43 (by omega)) (fun i _ => by omega), up4 43 (by omega) (by omega), g2_43])
    (by rw [e7 44 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega),
      m5fr 44 (pfr 44 (by omega)) (fun i _ => by omega), up4 44 (by omega) (by omega), g2_44])
    (by rw [e7 47 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega),
      up5 47 (by omega) (by omega), g2_47]) hIB hn
    (ListAt.frame hC (fun j hj => big7 _ (by omega) (by omega))) (by omega)
    (fun i hi => by rw [big7 _ (by omega) (by omega), hZ i hi]) ⟨by omega, by omega⟩
    (fun i hi => by rw [big7 _ (by omega) (by omega), hxb i hi]) hxbb
    (fun i hi => by rw [m7V i hi, hps])).mono ?_)
  rintro pc' m' t' ⟨rfl, m'44, m'43, m'fr, ht'⟩
  refine ⟨rfl, m'44, m'43, fun a ha => ?_, ?_⟩
  · rw [m'fr a ha]
    unfold Keep at ha
    rcases ha with ha | ha | ⟨ha1, ha2, ha3⟩
    · exact r7 a ha (by omega)
    · subst ha
      rw [e7 41 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (fun i _ => by omega),
        m5fr 41 (pfr 41 (by omega)) (fun i _ => by omega), up4 41 (by omega) (by omega), g2_41, h41]
    · exact big7 a ha1 ha2
  · rw [show 2 * (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) =
        2 * ((C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60)) by ring,
      show (n + m) * (30 * n + 60) = n * (30 * n + 60) + m * (30 * n + 60) by ring]
    generalize (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) = A at *
    generalize n * (30 * n + 60) = B at *
    generalize m * (30 * n + 60) = D at *
    omega

end pass2

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

/-! ## Monomial action of the circuit pieces on computational basis states -/

/-- The basis vector `|v⟩`. -/
noncomputable def ev {n : ℕ} (v : Bits n) : Vec n := fun u => if u = v then 1 else 0

/-- Bits stored as naturals, read mod 2. -/
def bitsOf {n : ℕ} (vN : ℕ → ℕ) : Bits n := fun i => ((vN i : ℕ) : ZMod 2)

/-- The vector represented by a RAM state `(φ, v)` with an extra scalar `g`: `g ζ^φ |v⟩`. -/
noncomputable def vecOf {n : ℕ} (g : ℂ) (st : ℤ × (ℕ → ℕ)) : Vec n :=
  (g * zeta8 ^ st.1) • ev (bitsOf (n := n) st.2)

theorem zeta8_ne : zeta8 ≠ 0 := Complex.exp_ne_zero _

theorem zeta8_sq : zeta8 ^ 2 = Complex.I := by
  rw [zeta8, ← Complex.exp_nat_mul]
  have : ((2 : ℕ) : ℂ) * (↑Real.pi * Complex.I / 4) = ↑Real.pi / 2 * Complex.I := by push_cast; ring
  rw [this, Complex.exp_mul_I]
  simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]

theorem zeta8_four : zeta8 ^ 4 = -1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, zeta8_sq, Complex.I_sq]

theorem zeta8_eight : zeta8 ^ 8 = 1 := by
  rw [show (8 : ℕ) = 4 * 2 from rfl, pow_mul, zeta8_four]; norm_num

theorem norm_zeta8 : ‖zeta8‖ = 1 := by
  rw [zeta8, Complex.norm_exp]
  simp

theorem mulVec_ev {n : ℕ} (W : Op n) (v : Bits n) : W *ᵥ ev v = fun u => W u v := by
  funext u; simp [Matrix.mulVec, dotProduct, ev]

theorem mulVec_vecOf {n : ℕ} (W : Op n) (g : ℂ) (st : ℤ × (ℕ → ℕ)) :
    W *ᵥ vecOf g st = (g * zeta8 ^ st.1) • (fun u => W u (bitsOf st.2)) := by
  rw [vecOf, Matrix.mulVec_smul, mulVec_ev]

theorem bitsOf_ext {n : ℕ} {v w : ℕ → ℕ} (h : ∀ i < n, v i = w i) : bitsOf (n := n) v = bitsOf w := by
  funext i; simp [bitsOf, h i i.2]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem pauliMat_apply {n : ℕ} (p : PauliString n) (u w : Bits n) :
    pauliMat p u w = Complex.I ^ p.phase.val * (if u = w + p.x then signOf (p.z ⬝ᵥ w) else 0) := by
  simp only [pauliMat, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, xMat, zMat, Matrix.diagonal_apply]
  congr 1
  rw [Finset.sum_eq_single w]
  · simp
  · intro y _ hy; simp [hy]
  · simp

theorem bitN_cast {n : ℕ} (x : Bits n) (i : Fin n) : ((bitN x i : ℕ) : ZMod 2) = x i := by
  simp [bitN, i.2, ZMod.natCast_zmod_val]

theorem bitsOf_add {n : ℕ} (vN : ℕ → ℕ) (x : Bits n) :
    bitsOf (n := n) (fun i => (vN i + bitN x i) % 2) = bitsOf vN + x := by
  funext i
  simp only [bitsOf, Pi.add_apply]
  rw [ZMod.natCast_mod, Nat.cast_add, bitN_cast]

theorem dot_eq_zcnt {n : ℕ} (z : Bits n) (vN : ℕ → ℕ) (hv : ∀ i < n, vN i ≤ 1) :
    z ⬝ᵥ bitsOf (n := n) vN = ((zcnt (bitN z) vN n : ℕ) : ZMod 2) := by
  have hterm : ∀ i : Fin n, z i * bitsOf (n := n) vN i =
      ((if bitN z i = 1 ∧ vN i = 1 then 1 else 0 : ℕ) : ZMod 2) := by
    intro i
    have hz := bitN_cast z i
    have hzb := bitN_le z i
    have hvb := hv i i.2
    simp only [bitsOf]
    rw [← hz]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hzb with h1 | h1 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hvb with h2 | h2 <;> simp [h1, h2]
  unfold dotProduct zcnt
  simp_rw [hterm]
  rw [← Nat.cast_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun i => if bitN z i = 1 ∧ vN i = 1 then 1 else 0) n, Finset.sum_boole]
  simp

theorem signOf_natCast (c : ℕ) : signOf ((c : ℕ) : ZMod 2) = (-1 : ℂ) ^ c := by
  unfold signOf
  rcases Nat.even_or_odd c with h | h
  · rw [h.neg_one_pow, if_pos]; obtain ⟨k, rfl⟩ := h
    rw [Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 from rfl, zero_mul]
  · rw [h.neg_one_pow, if_neg]; obtain ⟨k, rfl⟩ := h
    rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]; decide

theorem pauli_vecOf {n : ℕ} (p : PauliString n) (g : ℂ) (st : ℤ × (ℕ → ℕ)) (hb : ∀ i < n, st.2 i ≤ 1) :
    pauliMat p *ᵥ vecOf (n := n) g st = vecOf g (pStep p st) := by
  rw [mulVec_vecOf]
  funext u
  simp only [Pi.smul_apply, smul_eq_mul, pauliMat_apply, vecOf, ev, pStep]
  rw [bitsOf_add, dot_eq_zcnt _ _ hb, signOf_natCast]
  split_ifs with h
  · rw [zpow_add₀ zeta8_ne, zpow_add₀ zeta8_ne]
    rw [show (2 * (p.phase.val : ℤ)) = ((2 * p.phase.val : ℕ) : ℤ) by push_cast; ring,
      show (4 * (zcnt (bitN p.z) st.2 n : ℤ)) = ((4 * zcnt (bitN p.z) st.2 n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, pow_mul, pow_mul, zeta8_sq, zeta8_four]
    ring
  · simp

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

/-- Scalar (global-phase) factor of a gate: only `U_{q,∅}` contributes. -/
noncomputable def gscal {n : ℕ} : Gate n → ℂ
  | .Diag q a => if a = ∅ then Complex.exp (2 * Real.pi * Complex.I / (2 : ℂ) ^ q) else 1
  | _ => 1

theorem vecOf_congr {n : ℕ} {g g' : ℂ} {st st' : ℤ × (ℕ → ℕ)} (hg : g * zeta8 ^ st.1 = g' * zeta8 ^ st'.1)
    (hv : bitsOf (n := n) st.2 = bitsOf st'.2) : vecOf (n := n) g st = vecOf g' st' := by
  unfold vecOf; rw [hg, hv]

theorem bitsOf_update_X {n : ℕ} (vN : ℕ → ℕ) (i : Fin n) (hb : vN i ≤ 1) :
    bitsOf (n := n) (Function.update vN (i : ℕ) (1 - vN i)) = bitsOf vN + unitBits i := by
  funext j
  simp only [bitsOf, Pi.add_apply, unitBits]
  by_cases hj : j = i
  · subst hj; simp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h | h <;> rw [h] <;> decide
  · have : (j : ℕ) ≠ i := fun h => hj (Fin.ext h)
    simp [Function.update_of_ne this, Pi.single_apply, hj]

theorem bitsOf_update_CNOT {n : ℕ} (vN : ℕ → ℕ) (c t : Fin n) (hct : c ≠ t) :
    bitsOf (n := n) (Function.update vN (t : ℕ) ((vN t + vN c) % 2)) =
      bitsOf vN + (bitsOf (n := n) vN c) • unitBits t := by
  funext j
  simp only [bitsOf, Pi.add_apply, Pi.smul_apply, unitBits, smul_eq_mul]
  by_cases hj : j = t
  · subst hj; simp [ZMod.natCast_mod]
  · have : (j : ℕ) ≠ t := fun h => hj (Fin.ext h)
    simp [Function.update_of_ne this, Pi.single_apply, hj]

theorem zeta8_pow (k : ℕ) : zeta8 ^ k = Complex.exp (k * (Real.pi * Complex.I / 4)) := by
  rw [zeta8, ← Complex.exp_nat_mul]

theorem prod_bits {n : ℕ} (a : Finset (Fin n)) (vN : ℕ → ℕ) (hb : ∀ i < n, vN i ≤ 1) :
    (∏ j ∈ a, (((bitsOf (n := n) vN j).val : ℕ) : ℂ)) = if ∀ j ∈ a, vN j = 1 then 1 else 0 := by
  have hval : ∀ j : Fin n, (((bitsOf (n := n) vN j).val : ℕ) : ℂ) = if vN j = 1 then 1 else 0 := by
    intro j
    have := hb j j.2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h | h
    · simp [bitsOf, h]
    · simp only [bitsOf, h, if_true, Nat.cast_one]
      rw [show ((1 : ZMod 2)).val = 1 from rfl, Nat.cast_one]
  simp_rw [hval]
  split_ifs with h
  · exact Finset.prod_eq_one (fun j hj => by simp [h j hj])
  · push_neg at h
    obtain ⟨j, hj, hj1⟩ := h
    exact Finset.prod_eq_zero hj (by simp [hj1])

theorem gate_vecOf {n : ℕ} (G : Gate n) (hG : G.IsAD 3) (g : ℂ) (st : ℤ × (ℕ → ℕ))
    (hb : ∀ i < n, st.2 i ≤ 1) :
    Gate.mat G *ᵥ vecOf (n := n) g st = vecOf (g * gscal G) (gStep G st) := by
  rw [mulVec_vecOf]
  cases G with
  | X i =>
    funext u
    simp only [Gate.mat, xGate, xMat, Pi.smul_apply, smul_eq_mul, vecOf, ev, gStep, gPh, gAct, gscal]
    rw [bitsOf_update_X _ i (hb i i.2)]
    simp
  | CNOT c t =>
    funext u
    have hct : c ≠ t := hG
    simp only [Gate.mat, cnotGate, Pi.smul_apply, smul_eq_mul, vecOf, ev, gStep, gPh, gAct, gscal]
    rw [bitsOf_update_CNOT _ c t hct]
    simp
  | Diag q a =>
    funext u
    obtain ⟨hq1, hlev⟩ := hG
    simp only [diagGenLevel] at hlev
    simp only [Gate.mat, diagGenMat, Matrix.diagonal_apply, Pi.smul_apply, smul_eq_mul, vecOf, ev, gStep,
      gPh, gAct, gscal]
    split_ifs with hu ha
    · subst hu ha
      simp [diagPh]; ring
    · subst hu
      have hcard : 1 ≤ a.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 ha)
      have hq3 : q ≤ 3 := by omega
      rw [prod_bits a st.2 hb]
      have hk : a.card ≠ 0 := by omega
      by_cases hall : ∀ j ∈ a, st.2 j = 1
      · simp only [diagPh, hk, if_false, if_pos hall, mul_one]
        rw [zpow_add₀ zeta8_ne, zpow_natCast]
        have key : ∀ d : ℕ, zeta8 ^ d = Complex.exp ((2 * ↑Real.pi * Complex.I) / 2 ^ q) →
            g * zeta8 ^ st.1 * Complex.exp ((2 * ↑Real.pi * Complex.I) / 2 ^ q) =
              g * (zeta8 ^ st.1 * zeta8 ^ d) := by
          intro d hd; rw [hd]; ring
        apply key
        rw [zeta8_pow]
        interval_cases q <;> simp <;> congr 1 <;> push_cast <;> ring
      · simp only [diagPh, hk, if_false, if_neg hall, mul_zero, zero_div, Complex.exp_zero]
        simp
    · simp
    · simp

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem seqProd_foldl {n : ℕ} (l : List (Op n)) (X : Op n) :
    l.foldl (fun acc g => g * acc) X = seqProd l * X := by
  induction l generalizing X with
  | nil => simp [seqProd]
  | cons A l ih =>
    simp only [List.foldl_cons, seqProd] at ih ⊢
    rw [ih, ih (A * 1), mul_one, mul_assoc]

theorem seqProd_cons {n : ℕ} (A : Op n) (l : List (Op n)) : seqProd (A :: l) = seqProd l * A := by
  rw [seqProd, List.foldl_cons, seqProd_foldl, mul_one]

theorem seqProd_vec {n : ℕ} {ι : Type} (l : List ι) (F : ι → Op n)
    (step : ι → ℤ × (ℕ → ℕ) → ℤ × (ℕ → ℕ)) (sc : ι → ℂ)
    (h : ∀ i ∈ l, ∀ g st, (∀ j < n, st.2 j ≤ 1) → F i *ᵥ vecOf (n := n) g st = vecOf (g * sc i) (step i st))
    (hb : ∀ i ∈ l, ∀ st : ℤ × (ℕ → ℕ), (∀ j < n, st.2 j ≤ 1) → ∀ j < n, (step i st).2 j ≤ 1) :
    ∀ g st, (∀ j < n, st.2 j ≤ 1) →
      seqProd (l.map F) *ᵥ vecOf (n := n) g st = vecOf (g * (l.map sc).prod) (l.foldl (fun s i => step i s) st) := by
  induction l with
  | nil => intro g st _; simp [seqProd]
  | cons i l ih =>
    intro g st hst
    rw [List.map_cons, seqProd_cons, ← Matrix.mulVec_mulVec, h i (by simp) g st hst,
      ih (fun i' hi' => h i' (by simp [hi'])) (fun i' hi' => hb i' (by simp [hi'])) _ _
        (hb i (by simp) st hst)]
    simp [List.foldl_cons, mul_assoc]

theorem finRange_map_val (k : ℕ) : (List.finRange k).map (fun j : Fin k => (j : ℕ)) = List.range k := by
  apply List.ext_getElem <;> simp

theorem foldl_finRange {α : Type} (k : ℕ) (f : ℕ → α → α) (st : α) :
    (List.finRange k).foldl (fun s (j : Fin k) => f j s) st = (List.range k).foldl (fun s j => f j s) st := by
  rw [← finRange_map_val, List.foldl_map]

/-- Scalar factor of a layer. -/
noncomputable def lscal {n : ℕ} (L : Layer n) : ℂ := (L.map gscal).prod

theorem layer_vecOf {n : ℕ} (L : Layer n) (hL : ∀ G ∈ L, G.IsAD 3) (g : ℂ) (st : ℤ × (ℕ → ℕ))
    (hb : ∀ i < n, st.2 i ≤ 1) :
    layerMat L *ᵥ vecOf (n := n) g st = vecOf (g * lscal L) (layStep L st) :=
  seqProd_vec L Gate.mat gStep gscal (fun G hG g st hst => gate_vecOf G (hL G hG) g st hst)
    (fun G _ st hst => gStep_bits G st hst) g st hb

/-- Scalar factor of a circuit (product over its layers). -/
noncomputable def cscal {n : ℕ} (C : Circuit n) : ℂ :=
  ((List.finRange (C.length + 1)).map (fun j : Fin (C.length + 1) =>
    if (j : ℕ) = 0 then (1 : ℂ) else lscal (layerAt C ((j : ℕ) - 1)))).prod

theorem noisy_vecOf {n : ℕ} (C : Circuit n) (hC : C.IsAD 3) (e : FaultConfig n C.length) (g : ℂ)
    (st : ℤ × (ℕ → ℕ)) (hb : ∀ i < n, st.2 i ≤ 1) :
    noisyMat C e *ᵥ vecOf (n := n) g st = vecOf (g * cscal C) (circPre C e (C.length + 1) st) := by
  have hlay : ∀ j, ∀ G ∈ layerAt C j, G.IsAD 3 := by
    intro j G hG
    unfold layerAt at hG
    by_cases hj : j < C.length
    · rw [List.getD_eq_getElem _ _ hj] at hG; exact hC _ (List.getElem_mem hj) G hG
    · rw [List.getD_eq_default _ _ (by omega)] at hG; simp at hG
  rw [noisyMat, List.ofFn_eq_map]
  rw [seqProd_vec (List.finRange (C.length + 1)) _ (fun (j : Fin (C.length + 1)) s => circStep C e j s)
    (fun j : Fin (C.length + 1) => if (j : ℕ) = 0 then (1 : ℂ) else lscal (layerAt C ((j : ℕ) - 1)))
    ?_ ?_ g st hb]
  · rw [foldl_finRange (C.length + 1) (fun j s => circStep C e j s) st]
    rfl
  · intro j _ g' st' hst'
    rw [← Matrix.mulVec_mulVec]
    have heAt : eAt e j = e j := by simp [eAt, j.2]
    have hcs : circStep C e j st' = pStep (e j) (if (j : ℕ) = 0 then st' else layStep (layerAt C ((j : ℕ) - 1)) st') := by
      rw [circStep, heAt]
    rw [hcs]
    by_cases hj : (j : ℕ) = 0
    · simp only [hj, if_true, Matrix.one_mulVec, mul_one]
      rw [pauli_vecOf _ _ _ hst']
    · simp only [hj, if_false]
      rw [layer_vecOf _ (hlay _) _ _ hst', pauli_vecOf _ _ _ (layStep_bits _ _ hst')]
  · intro j _ st' hst'
    exact pStep_bits _ _

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem bitN_eq_one {n : ℕ} (x : Bits n) (i : Fin n) : bitN x i = 1 ↔ x i ≠ 0 := by
  have h := bitN_cast x i
  have hb := bitN_le x i
  constructor
  · intro h1; rw [h1] at h; rw [← h]; decide
  · intro h0
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hb with h2 | h2
    · rw [h2] at h; exact absurd h.symm h0
    · exact h2

theorem sel_vecOf {n k : ℕ} (Q : Fin k → PauliString n) (rv sv : Fin k → ZMod 2) (g : ℂ) (st : ℤ × (ℕ → ℕ))
    (hb : ∀ i < n, st.2 i ≤ 1) :
    seqProd (List.ofFn fun i => if rv i = 0 then (1 : Op n) else signOf (sv i) • pauliMat (Q i)) *ᵥ
      vecOf (n := n) g st = vecOf g (selPre Q (bitN rv) (bitN sv) k st) := by
  rw [List.ofFn_eq_map]
  rw [seqProd_vec (List.finRange k) _ (fun (i : Fin k) s => selStep Q (bitN rv) (bitN sv) i s) (fun _ => (1 : ℂ))
    ?_ ?_ g st hb]
  · rw [foldl_finRange k (fun i s => selStep Q (bitN rv) (bitN sv) i s) st]
    simp [selPre]
  · intro i _ g' st' hst'
    have hq : qAt Q i = Q i := by simp [qAt, i.2]
    simp only [selStep, hq, mul_one]
    by_cases hr : rv i = 0
    · have : ¬ bitN rv i = 1 := by rw [bitN_eq_one]; exact fun h => h hr
      simp [hr, this]
    · have hr1 : bitN rv i = 1 := (bitN_eq_one rv i).2 hr
      simp only [hr, if_false, hr1, if_true]
      rw [Matrix.smul_mulVec, pauli_vecOf _ _ _ hst']
      by_cases hs : sv i = 0
      · have : ¬ bitN sv i = 1 := by rw [bitN_eq_one]; exact fun h => h hs
        simp [hs, this, signOf]
      · have hs1 : bitN sv i = 1 := (bitN_eq_one sv i).2 hs
        simp only [hs1, if_true, signOf, hs, if_false]
        unfold vecOf
        rw [smul_smul]
        congr 1
        rw [zpow_add₀ zeta8_ne, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, zeta8_four]
        ring
  · intro i _ st' hst'
    unfold selStep
    split_ifs
    · exact pStep_bits _ _
    · exact pStep_bits _ _
    · exact hst'

theorem pauliMat_zero {n : ℕ} : pauliMat (⟨0, 0, 0⟩ : PauliString n) = 1 := by
  ext u w
  rw [pauliMat_apply]
  simp [Matrix.one_apply, signOf]

theorem circuitMat_eq_noisy {n : ℕ} (C : Circuit n) : circuitMat C = noisyMat C (eZero n C.length) := by
  rw [noisyMat, circuitMat, List.ofFn_succ]
  simp only [eZero, pauliMat_zero, one_mul, Fin.val_zero, if_true, Fin.val_succ, Nat.add_sub_cancel,
    Nat.succ_ne_zero, if_false]
  rw [seqProd_cons, mul_one]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [layerAt, List.getD_eq_getElem]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem norm_gscal {n : ℕ} (G : Gate n) : ‖gscal G‖ = 1 := by
  cases G with
  | X i => simp [gscal]
  | CNOT c t => simp [gscal]
  | Diag q a =>
    simp only [gscal]
    split_ifs
    · rw [Complex.norm_exp]
      have : (2 * ↑Real.pi * Complex.I / (2 : ℂ) ^ q).re = 0 := by
        rw [show (2 : ℂ) ^ q = ((2 ^ q : ℝ) : ℂ) by push_cast; rfl]
        rw [Complex.div_ofReal_re]; simp
      rw [this, Real.exp_zero]
    · simp

theorem norm_prod_one {l : List ℂ} (h : ∀ z ∈ l, ‖z‖ = 1) : ‖l.prod‖ = 1 := by
  induction l with
  | nil => simp
  | cons z l ih => rw [List.prod_cons, norm_mul, h z (by simp), ih (fun w hw => h w (by simp [hw])), one_mul]

theorem norm_lscal {n : ℕ} (L : Layer n) : ‖lscal L‖ = 1 :=
  norm_prod_one (fun z hz => by
    obtain ⟨G, _, rfl⟩ := List.mem_map.1 hz; exact norm_gscal G)

theorem norm_cscal {n : ℕ} (C : Circuit n) : ‖cscal C‖ = 1 :=
  norm_prod_one (fun z hz => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 hz
    split_ifs
    · simp
    · exact norm_lscal _)

theorem bitsOf_bitN {n : ℕ} (x : Bits n) : bitsOf (n := n) (bitN x) = x := by
  funext i; exact bitN_cast x i

theorem ev_eq_vecOf {n : ℕ} (x : Bits n) : ev x = vecOf (n := n) 1 (0, bitN x) := by
  simp [vecOf, bitsOf_bitN]

theorem star_vecOf_dot {n : ℕ} (c1 c2 : ℂ) (s1 s2 : ℤ × (ℕ → ℕ)) :
    star (vecOf (n := n) c1 s1) ⬝ᵥ vecOf (n := n) c2 s2 =
      star (c1 * zeta8 ^ s1.1) * (c2 * zeta8 ^ s2.1) *
        (if bitsOf (n := n) s1.2 = bitsOf (n := n) s2.2 then 1 else 0) := by
  simp only [vecOf, ev, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (bitsOf (n := n) s2.2)]
  · by_cases h : bitsOf (n := n) s1.2 = bitsOf (n := n) s2.2
    · simp [h]
    · simp [h, Ne.symm h]
  · intro b _ hb; simp [hb]
  · simp

theorem diag_adj_mul {n : ℕ} (U Y : Op n) (x : Bits n) :
    (Uᴴ * Y) x x = star (U *ᵥ ev x) ⬝ᵥ (Y *ᵥ ev x) := by
  simp [Matrix.mul_apply, mulVec_ev, dotProduct, Matrix.conjTranspose_apply]

theorem star_zeta_mul {c : ℂ} (hc : ‖c‖ = 1) (a b : ℤ) :
    star (c * zeta8 ^ a) * (c * zeta8 ^ b) = zeta8 ^ (b - a) := by
  have hz : star zeta8 = zeta8⁻¹ := by
    have h1 : zeta8 * star zeta8 = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_zeta8]; simp
    exact (eq_inv_of_mul_eq_one_right h1)
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [star_mul, star_zpow₀, hz, zpow_sub₀ zeta8_ne]
  calc zeta8⁻¹ ^ a * star c * (c * zeta8 ^ b) = (star c * c) * (zeta8 ^ b * (zeta8 ^ a)⁻¹) := by
        rw [_root_.inv_zpow]; ring
    _ = zeta8 ^ b / zeta8 ^ a := by rw [hcc, one_mul, div_eq_mul_inv]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem seqProd_concat {n : ℕ} (l : List (Op n)) (A : Op n) : seqProd (l.concat A) = A * seqProd l := by
  rw [List.concat_eq_append, seqProd, List.foldl_append]; rfl

theorem sum_zmod2 {α : Type*} [AddCommMonoid α] (f : ZMod 2 → α) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from rfl]
  simp

theorem seqProd_expand {n : ℕ} : ∀ (k : ℕ) (A : Fin k → Op n) (c : Fin k → ℂ),
    seqProd (List.ofFn fun i => (1 / 2 : ℂ) • ((1 : Op n) + c i • A i)) =
      ((1 / 2 : ℂ) ^ k) • ∑ r : Fin k → ZMod 2, seqProd (List.ofFn fun i => if r i = 0 then (1 : Op n) else c i • A i) := by
  intro k
  induction k with
  | zero => intro A c; simp [seqProd]
  | succ k ih =>
    intro A c
    rw [List.ofFn_succ', seqProd_concat, ih]
    rw [← (Fin.snocEquiv (fun _ => ZMod 2)).sum_comp]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ (b : ZMod 2) (r : Fin k → ZMod 2),
        seqProd (List.ofFn fun i => if (Fin.snocEquiv (fun _ => ZMod 2) (b, r) i : ZMod 2) = 0 then (1 : Op n)
          else c i • A i) =
        (if b = 0 then (1 : Op n) else c (Fin.last k) • A (Fin.last k)) *
          seqProd (List.ofFn fun i => if r i = 0 then (1 : Op n) else c (Fin.castSucc i) • A (Fin.castSucc i)) := by
      intro b r
      rw [List.ofFn_succ', seqProd_concat]
      congr 2
      · simp [Fin.snocEquiv, Fin.snoc_last]
      · congr 1; funext i; simp [Fin.snocEquiv, Fin.snoc_castSucc]
    simp_rw [hterm]
    rw [sum_zmod2]
    simp only [if_true, one_ne_zero, if_false, one_mul]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_sum, ← Finset.sum_add_distrib]
    congr 1; ring

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem seqProd_eq_reverse_prod {n : ℕ} (l : List (Op n)) : seqProd l = l.reverse.prod := by
  induction l with
  | nil => rfl
  | cons A l ih => rw [seqProd_cons, ih, List.reverse_cons, List.prod_append, List.prod_singleton]

theorem seqProd_ofFn_comm {n k : ℕ} (f : Fin k → Op n) (h : ∀ i j, Commute (f i) (f j)) :
    seqProd (List.ofFn f) = (List.ofFn f).prod := by
  rw [seqProd_eq_reverse_prod]
  apply List.Perm.prod_eq' (List.reverse_perm _)
  rw [List.pairwise_reverse]
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hb
  exact h j i

theorem xMat_mul {n : ℕ} (X X' : Bits n) : xMat X * xMat X' = xMat (X + X') := by
  ext u w
  simp only [Matrix.mul_apply, xMat]
  rw [Finset.sum_eq_single (w + X')]
  · simp [add_assoc, add_comm X X']
  · intro y _ hy; simp [hy]
  · simp

theorem signOf_add (a b : ZMod 2) : signOf (a + b) = signOf a * signOf b := by
  have h01 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have h2 : (1 : ZMod 2) + 1 = 0 := rfl
  have h3 : (1 : ZMod 2) ≠ 0 := by decide
  rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp [signOf, h2, h3]

theorem zMat_mul {n : ℕ} (Z Z' : Bits n) : zMat Z * zMat Z' = zMat (Z + Z') := by
  simp only [zMat, Matrix.diagonal_mul_diagonal]
  congr 1; funext y
  rw [add_dotProduct, signOf_add]

theorem zMat_xMat {n : ℕ} (Z X : Bits n) : zMat Z * xMat X = signOf (Z ⬝ᵥ X) • (xMat X * zMat Z) := by
  ext u w
  simp only [Matrix.mul_apply, zMat, xMat, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single u, Finset.sum_eq_single w]
  · by_cases h : u = w + X
    · subst h; simp [dotProduct_add, signOf_add]; ring
    · simp [h]
  · intro y _ hy; simp [hy, Ne.symm hy]
  · simp
  · intro y _ hy; simp [hy, Ne.symm hy]
  · simp

/-- `W` is a unit multiple of `X(x) Z(z)`. -/
def PL {n : ℕ} (W : Op n) (X Z : Bits n) : Prop := ∃ c : ℂ, ‖c‖ = 1 ∧ W = c • (xMat X * zMat Z)

theorem norm_signOf (b : ZMod 2) : ‖signOf b‖ = 1 := by unfold signOf; split_ifs <;> simp

theorem PL.mul {n : ℕ} {W W' : Op n} {X Z X' Z' : Bits n} (h : PL W X Z) (h' : PL W' X' Z') :
    PL (W * W') (X + X') (Z + Z') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  refine ⟨c * c' * signOf (Z ⬝ᵥ X'), by rw [norm_mul, norm_mul, hc, hc', norm_signOf]; simp, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (zMat Z),
    zMat_xMat, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, zMat_mul,
    ← Matrix.mul_assoc, xMat_mul]

theorem PL.pauli {n : ℕ} (p : PauliString n) : PL (pauliMat p) p.x p.z :=
  ⟨Complex.I ^ p.phase.val, by simp, rfl⟩

theorem xMat_zero {n : ℕ} : xMat (0 : Bits n) = 1 := by
  ext u w; simp [xMat, Matrix.one_apply]

theorem zMat_zero {n : ℕ} : zMat (0 : Bits n) = 1 := by
  simp [zMat, signOf]

theorem PL.one {n : ℕ} : PL (1 : Op n) 0 0 := ⟨1, by simp, by simp [xMat_zero, zMat_zero]⟩

theorem PL.selProd {n : ℕ} : ∀ (k : ℕ) (Q : Fin k → PauliString n) (a : Fin k → ZMod 2),
    PL (seqProd (List.ofFn fun j => if a j = 0 then (1 : Op n) else pauliMat (Q j)))
      (∑ j, a j • (Q j).x) (∑ j, a j • (Q j).z) := by
  intro k
  induction k with
  | zero => intro Q a; simpa [seqProd] using PL.one
  | succ k ih =>
    intro Q a
    rw [List.ofFn_succ', seqProd_concat, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, add_comm _ (a (Fin.last k) • _),
      add_comm _ (a (Fin.last k) • (Q (Fin.last k)).z)]
    refine PL.mul ?_ (ih (fun j => Q (Fin.castSucc j)) (fun j => a (Fin.castSucc j)))
    by_cases h : a (Fin.last k) = 0
    · simpa [h] using PL.one
    · have h1 : a (Fin.last k) = 1 := by
        have : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
        exact this _ h
      simpa [h1] using PL.pauli (Q (Fin.last k))

theorem char_sum_zero {n : ℕ} (Z : Bits n) (hZ : Z ≠ 0) : ∑ y : Bits n, signOf (Z ⬝ᵥ y) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, Z i ≠ 0 := by by_contra h; push_neg at h; exact hZ (funext h)
  have hi1 : Z i = 1 := by
    have : ∀ b : ZMod 2, b ≠ 0 → b = 1 := by decide
    exact this _ hi
  have key : ∑ y : Bits n, signOf (Z ⬝ᵥ y) = ∑ y : Bits n, signOf (Z ⬝ᵥ (y + unitBits i)) :=
    (Fintype.sum_equiv (Equiv.addRight (unitBits i)) _ _ (fun y => rfl)).symm
  have hflip : ∀ y : Bits n, signOf (Z ⬝ᵥ (y + unitBits i)) = - signOf (Z ⬝ᵥ y) := by
    intro y
    rw [dotProduct_add, signOf_add]
    have : Z ⬝ᵥ unitBits i = 1 := by simp [unitBits, dotProduct, Pi.single_apply, hi1]
    rw [this]; simp [signOf]
  simp_rw [hflip, Finset.sum_neg_distrib] at key
  have : (2 : ℂ) * ∑ y : Bits n, signOf (Z ⬝ᵥ y) = 0 := by linear_combination key
  simpa using this

theorem xz_apply {n : ℕ} (X Z : Bits n) (u w : Bits n) :
    (xMat X * zMat Z) u w = if u = w + X then signOf (Z ⬝ᵥ w) else 0 := by
  simp only [Matrix.mul_apply, xMat, zMat, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro y _ hy; simp [hy]
  · simp

theorem trace_xz {n : ℕ} (X Z : Bits n) :
    Matrix.trace (xMat X * zMat Z) = if X = 0 ∧ Z = 0 then (Fintype.card (Bits n) : ℂ) else 0 := by
  simp only [Matrix.trace, Matrix.diag, xz_apply]
  by_cases hX : X = 0
  · subst hX
    by_cases hZ : Z = 0
    · subst hZ; simp [signOf]
    · simp [hZ, char_sum_zero Z hZ]
  · have : ∀ y : Bits n, ¬ y = y + X := by
      intro y h; apply hX; have := congrArg (fun v => v - y) h; simpa using this.symm
    simp [this, hX]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem bits_add_self {n : ℕ} (X : Bits n) : X + X = 0 := by
  funext i; simp only [Pi.add_apply, Pi.zero_apply]; generalize X i = b; revert b; decide

theorem xMat_conjTranspose {n : ℕ} (X : Bits n) : (xMat X)ᴴ = xMat X := by
  ext u w
  simp only [Matrix.conjTranspose_apply, xMat]
  have : (w = u + X) ↔ (u = w + X) := by
    constructor
    · intro h; rw [h, add_assoc, bits_add_self, add_zero]
    · intro h; rw [h, add_assoc, bits_add_self, add_zero]
  by_cases h : u = w + X
  · rw [if_pos (this.2 h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; simp

theorem zMat_conjTranspose {n : ℕ} (Z : Bits n) : (zMat Z)ᴴ = zMat Z := by
  rw [zMat, Matrix.diagonal_conjTranspose]
  congr 1; funext y; simp [signOf]; split_ifs <;> simp

theorem pauli_unitary {n : ℕ} (p : PauliString n) : pauliMat p * (pauliMat p)ᴴ = 1 := by
  obtain ⟨c, hc, h⟩ := PL.pauli p
  rw [h, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, xMat_conjTranspose, zMat_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (zMat p.z), zMat_mul,
    bits_add_self, zMat_zero, Matrix.one_mul, xMat_mul, bits_add_self, xMat_zero]
  have : c * star c = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  rw [this, one_smul]

theorem pauli_sq {n : ℕ} (p : PauliString n) (hp : p.IsHerm) : pauliMat p * pauliMat p = 1 := by
  have := pauli_unitary p
  rwa [show (pauliMat p)ᴴ = pauliMat p from hp] at this

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem prod_herm_idem {n : ℕ} : ∀ (l : List (Op n)), (∀ A ∈ l, ∀ B ∈ l, Commute A B) →
    (∀ A ∈ l, Aᴴ = A ∧ A * A = A) → l.prodᴴ = l.prod ∧ l.prod * l.prod = l.prod := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons A l ih =>
    intro hc hh
    obtain ⟨ih1, ih2⟩ := ih (fun X hX Y hY => hc X (by simp [hX]) Y (by simp [hY]))
      (fun X hX => hh X (by simp [hX]))
    obtain ⟨hA1, hA2⟩ := hh A (by simp)
    have hcom : Commute A l.prod := Commute.list_prod_right _ _ (fun B hB => hc A (by simp) B (by simp [hB]))
    rw [List.prod_cons]
    constructor
    · rw [Matrix.conjTranspose_mul, ih1, hA1]; exact hcom.eq.symm
    · calc A * l.prod * (A * l.prod) = A * A * (l.prod * l.prod) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc l.prod, ← hcom.eq, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = A * l.prod := by rw [hA2, ih2]

theorem prod_fix {n : ℕ} (v : Vec n) : ∀ (l : List (Op n)), (∀ A ∈ l, A *ᵥ v = v) → l.prod *ᵥ v = v := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons A l ih =>
    intro h
    rw [List.prod_cons, ← Matrix.mulVec_mulVec, ih (fun B hB => h B (by simp [hB])), h A (by simp)]

theorem sel_one {n k : ℕ} (Q : Fin k → PauliString n) :
    seqProd (List.ofFn fun j => if (0 : Fin k → ZMod 2) j = 0 then (1 : Op n) else pauliMat (Q j)) = 1 := by
  simp only [Pi.zero_apply, if_true]
  rw [seqProd_eq_reverse_prod]
  apply List.prod_eq_one
  intro x hx
  rw [List.mem_reverse, List.mem_ofFn] at hx
  obtain ⟨_, rfl⟩ := hx; rfl

theorem trace_stab {n : ℕ} (S : Fin n → PauliString n) (hS : IsStabTableau S) :
    Matrix.trace (seqProd (List.ofFn fun j => (1 / 2 : ℂ) • ((1 : Op n) + (1 : ℂ) • pauliMat (S j)))) = 1 := by
  rw [seqProd_expand, Matrix.trace_smul, Matrix.trace_sum]
  have hterm : ∀ a : Fin n → ZMod 2, Matrix.trace (seqProd (List.ofFn fun i =>
      if a i = 0 then (1 : Op n) else (1 : ℂ) • pauliMat (S i))) = if a = 0 then (2 : ℂ) ^ n else 0 := by
    intro a
    simp only [one_smul]
    by_cases ha : a = 0
    · subst ha; rw [sel_one, if_pos rfl, Matrix.trace_one]; simp [Fintype.card_fun]
    · rw [if_neg ha]
      obtain ⟨c, _, hc⟩ := PL.selProd n S a
      rw [hc, Matrix.trace_smul, trace_xz]
      have hli := hS.2
      rw [Fintype.linearIndependent_iff] at hli
      have hne : ¬ ((∑ j, a j • (S j).x) = 0 ∧ (∑ j, a j • (S j).z) = 0) := by
        rintro ⟨hx, hz⟩
        apply ha
        funext j
        apply hli a _ j
        funext t
        cases t with
        | inl i =>
          have := congrFun hx i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          simp [PauliString.symp, Finset.sum_apply, this]
        | inr i =>
          have := congrFun hz i
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
          simp [PauliString.symp, Finset.sum_apply, this]
      rw [if_neg hne]; simp
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ (0 : Fin n → ZMod 2)]
  simp

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem herm_idem_trace_zero {n : ℕ} (Q : Op n) (h1 : Qᴴ = Q) (h2 : Q * Q = Q) (h3 : Matrix.trace Q = 0) :
    Q = 0 := by
  have ht : Matrix.trace (Q * Qᴴ) = 0 := by rw [h1, h2, h3]
  have hre : (Matrix.trace (Q * Qᴴ)).re = ∑ u, ∑ w, Complex.normSq (Q u w) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
    congr 1; funext u; congr 1; funext w
    rw [Complex.star_def, Complex.mul_conj]; simp
  rw [ht, Complex.zero_re] at hre
  have hnn : ∀ u, 0 ≤ ∑ w, Complex.normSq (Q u w) := fun u =>
    Finset.sum_nonneg (fun w _ => Complex.normSq_nonneg _)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hnn u)).1 hre.symm
  ext u w
  have h0u := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Complex.normSq_nonneg (Q u w))).1 (h0 u (by simp))
  have := h0u w (by simp)
  simpa using Complex.normSq_eq_zero.1 this

theorem stab_proj {n : ℕ} (S : Fin n → PauliString n) (ψ : Vec n) (h : IsStabState S ψ) :
    seqProd (List.ofFn fun j => (1 / 2 : ℂ) • ((1 : Op n) + (1 : ℂ) • pauliMat (S j))) =
      Matrix.vecMulVec ψ (star ψ) := by
  obtain ⟨hS, hnorm, hfix⟩ := h
  set F : Fin n → Op n := fun j => (1 / 2 : ℂ) • ((1 : Op n) + (1 : ℂ) • pauliMat (S j)) with hF
  have hcomm : ∀ i j, Commute (F i) (F j) := by
    intro i j
    have hc : Commute (pauliMat (S i)) (pauliMat (S j)) := hS.1.2 i j
    simp only [hF, one_smul]
    have h1 : Commute ((1 : Op n) + pauliMat (S i)) ((1 : Op n) + pauliMat (S j)) :=
      ((Commute.one_left _).add_right (Commute.one_left _)).add_left
        ((Commute.one_right _).add_right hc)
    exact (h1.smul_right _).smul_left _
  have hherm : ∀ j, (F j)ᴴ = F j ∧ F j * F j = F j := by
    intro j
    have hH : (pauliMat (S j))ᴴ = pauliMat (S j) := hS.1.1 j
    have hsq := pauli_sq (S j) (hS.1.1 j)
    constructor
    · simp only [hF, one_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one, hH]
      congr 1; simp
    · simp only [hF, one_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.one_mul, Matrix.mul_one, hsq]
      rw [add_comm (pauliMat (S j)) 1, ← add_smul]; norm_num
  have hP : seqProd (List.ofFn F) = (List.ofFn F).prod := seqProd_ofFn_comm F hcomm
  obtain ⟨hPH, hPP⟩ := prod_herm_idem (List.ofFn F)
    (fun A hA B hB => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA; obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hB; exact hcomm i j)
    (fun A hA => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hA; exact hherm i)
  have hPψ : (List.ofFn F).prod *ᵥ ψ = ψ := prod_fix ψ (List.ofFn F) (fun A hA => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hA
    simp only [hF, one_smul, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, hfix j]
    funext u; simp; ring)
  change seqProd (List.ofFn F) = _
  rw [hP]
  set PP := (List.ofFn F).prod
  set ρ := Matrix.vecMulVec ψ (star ψ) with hρ
  have hρH : ρᴴ = ρ := by
    ext u w; simp [hρ, Matrix.vecMulVec, Matrix.conjTranspose_apply, mul_comm]
  have hPρ : PP * ρ = ρ := by
    ext u w
    simp only [hρ, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have := congrFun hPψ u
    simp only [Matrix.mulVec, dotProduct] at this
    rw [← this, Finset.sum_mul]
    congr 1; funext y; ring
  have hρP : ρ * PP = ρ := by
    have := congrArg Matrix.conjTranspose hPρ
    rwa [Matrix.conjTranspose_mul, hρH, hPH] at this
  have hρρ : ρ * ρ = ρ := by
    ext u w
    simp only [hρ, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hs : ∑ y, star ψ y * ψ y = 1 := by simpa [dotProduct] using hnorm
    calc ∑ y, ψ u * star ψ y * (ψ y * star ψ w) = ψ u * star ψ w * ∑ y, star ψ y * ψ y := by
          rw [Finset.mul_sum]; congr 1; funext y; ring
      _ = ψ u * star ψ w := by rw [hs, mul_one]
  have htrρ : Matrix.trace ρ = 1 := by
    simp only [Matrix.trace, Matrix.diag, hρ, Matrix.vecMulVec_apply]
    have hs : ∑ y, star ψ y * ψ y = 1 := by simpa [dotProduct] using hnorm
    rw [← hs]; congr 1; funext y; ring
  have htrP : Matrix.trace PP = 1 := by rw [← hP]; exact trace_stab S hS
  have hQ := herm_idem_trace_zero (PP - ρ)
    (by rw [Matrix.conjTranspose_sub, hPH, hρH])
    (by rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, hPρ, hρP, hρρ]; abel)
    (by rw [Matrix.trace_sub, htrP, htrρ, sub_self])
  exact sub_eq_zero.1 hQ

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

/-- `S^a`: product (in list order) of the tableau elements selected by `a`. -/
noncomputable def sPow {n : ℕ} (S : Fin n → PauliString n) (a : Fin n → ZMod 2) : Op n :=
  seqProd (List.ofFn fun j => if a j = 0 then (1 : Op n) else signOf ((0 : Fin n → ZMod 2) j) • pauliMat (S j))

/-- `∏ (σ_i M_i)^{r_i}` in list order. -/
noncomputable def mPow {n m : ℕ} (M : Fin m → PauliString n) (r s : Fin m → ZMod 2) : Op n :=
  seqProd (List.ofFn fun i => if r i = 0 then (1 : Op n) else signOf (s i) • pauliMat (M i))

/-- The noisy branch computed by a pass. -/
def noisyRes {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (s r : Fin m → ZMod 2) (a x : Fin n → ZMod 2) :
    ℤ × (ℕ → ℕ) :=
  pStep Ps (selPre M (bitN r) (bitN s) m (circPre C e (C.length + 1)
    (selPre S (bitN a) (bitN (0 : Fin n → ZMod 2)) n (0, bitN x))))

/-- The ideal branch computed by a pass. -/
def idealRes {n : ℕ} (C : Circuit n) (x : Fin n → ZMod 2) : ℤ × (ℕ → ℕ) :=
  circPre C (eZero n C.length) (C.length + 1) (0, bitN x)

/-- The amplitude computed by a pass. -/
noncomputable def amp {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (s r : Fin m → ZMod 2) (a x : Fin n → ZMod 2) : ℂ :=
  if bitsOf (n := n) (noisyRes C e S M Ps s r a x).2 = bitsOf (n := n) (idealRes C x).2 then
    zeta8 ^ ((noisyRes C e S M Ps s r a x).1 - (idealRes C x).1) else 0

theorem amp_eq {n m : ℕ} (C : Circuit n) (hC : C.IsAD 3) (e : FaultConfig n C.length)
    (S : Fin n → PauliString n) (M : Fin m → PauliString n) (Ps : PauliString n) (s r : Fin m → ZMod 2)
    (a x : Fin n → ZMod 2) :
    ((circuitMat C)ᴴ * (pauliMat Ps * mPow M r s * noisyMat C e * sPow S a)) x x = amp C e S M Ps s r a x := by
  have hx : ∀ i < n, (0, bitN x).2 i ≤ 1 := fun i _ => bitN_le x i
  have hY : (pauliMat Ps * mPow M r s * noisyMat C e * sPow S a) *ᵥ ev x =
      vecOf (cscal C) (noisyRes C e S M Ps s r a x) := by
    rw [ev_eq_vecOf, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, sPow,
      sel_vecOf S a 0 1 _ hx, noisy_vecOf C hC e _ _ (selPre_bits _ _ _ _ hx _), mPow,
      sel_vecOf M r s _ _ (circPre_bits _ _ _ (selPre_bits _ _ _ _ hx _) _),
      pauli_vecOf _ _ _ (selPre_bits _ _ _ _ (circPre_bits _ _ _ (selPre_bits _ _ _ _ hx _) _) _)]
    simp [noisyRes]
  have hU : circuitMat C *ᵥ ev x = vecOf (cscal C) (idealRes C x) := by
    rw [ev_eq_vecOf, circuitMat_eq_noisy, noisy_vecOf C hC _ _ _ hx]
    simp [idealRes]
  rw [diag_adj_mul, hY, hU, star_vecOf_dot, star_zeta_mul (norm_cscal C), amp]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem braket_trace {n : ℕ} (U W : Op n) (ψ : Vec n) :
    braket (U *ᵥ ψ) W ψ = Matrix.trace (Uᴴ * W * Matrix.vecMulVec ψ (star ψ)) := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
  rfl

theorem sPow_eq {n : ℕ} (S : Fin n → PauliString n) (a : Fin n → ZMod 2) :
    sPow S a = seqProd (List.ofFn fun i => if a i = 0 then (1 : Op n) else (1 : ℂ) • pauliMat (S i)) := by
  simp [sPow, signOf]

theorem rho_expand {n : ℕ} (S : Fin n → PauliString n) (ψ : Vec n) (h : IsStabState S ψ) :
    Matrix.vecMulVec ψ (star ψ) = ((1 / 2 : ℂ) ^ n) • ∑ a : Fin n → ZMod 2, sPow S a := by
  rw [← stab_proj S ψ h, seqProd_expand]
  simp_rw [sPow_eq]

theorem synd_expand {n m : ℕ} (M : Fin m → PauliString n) (hM : IsCommutingHermitian M) (s : Fin m → ZMod 2) :
    syndProj M s = ((1 / 2 : ℂ) ^ m) • ∑ r : Fin m → ZMod 2, mPow M r s := by
  have hcomm : ∀ i j, Commute ((1 / 2 : ℂ) • ((1 : Op n) + signOf (s i) • pauliMat (M i)))
      ((1 / 2 : ℂ) • ((1 : Op n) + signOf (s j) • pauliMat (M j))) := by
    intro i j
    have hc : Commute (pauliMat (M i)) (pauliMat (M j)) := hM.2 i j
    have h1 : Commute ((1 : Op n) + signOf (s i) • pauliMat (M i)) ((1 : Op n) + signOf (s j) • pauliMat (M j)) :=
      ((Commute.one_left _).add_right (Commute.one_left _)).add_left
        ((Commute.one_right _).add_right ((hc.smul_left _).smul_right _))
    exact (h1.smul_right _).smul_left _
  rw [syndProj, ← seqProd_ofFn_comm _ hcomm, seqProd_expand]
  rfl

theorem braket_expand {n m : ℕ} (C : Circuit n) (hC : C.IsAD 3) (e : FaultConfig n C.length)
    (S : Fin n → PauliString n) (ψ : Vec n) (hS : IsStabState S ψ) (M : Fin m → PauliString n)
    (hM : IsCommutingHermitian M) (Ps : PauliString n) (s : Fin m → ZMod 2) :
    braket (idealOut C ψ) (pauliMat Ps * syndProj M s * noisyMat C e) ψ =
      ((1 / 2 : ℂ) ^ m * (1 / 2 : ℂ) ^ n) *
        ∑ r : Fin m → ZMod 2, ∑ a : Fin n → ZMod 2, ∑ x : Fin n → ZMod 2, amp C e S M Ps s r a x := by
  rw [idealOut, braket_trace, rho_expand S ψ hS, synd_expand M hM s]
  rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_smul,
    Matrix.trace_sum, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl (fun a _ => ?_))
  rw [Matrix.trace, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Matrix.diag_apply, Matrix.mul_assoc, amp_eq C hC e S M Ps s r a x]
  ring

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-! ## The program -/

def setupCode : List Instr :=
  [ .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .add 0 0 0, .store 0 1, .const 1 1, .add 0 0 1,
    .store 0 2, .add 0 0 1, .store 0 3, .add 0 0 1, .store 0 4, .add 0 0 1, .const 2 5, .const 4 61,
    .blt 2 4 18, .jmp 23, .load 3 2, .store 0 3, .add 0 0 1, .add 2 2 1, .jmp 16,
    .const 3 60, .sub 2 0 3, .sub 4 2 1, .const 3 61, .blt 3 2 29, .jmp 34, .load 5 3, .add 6 4 3,
    .store 6 5, .add 3 3 1, .jmp 27 ]

def initCode : List Instr :=
  [ .const 3 0, .const 4 2, .const 5 3, .const 6 4, .load 7 2, .add 8 7 7, .add 8 8 1, .add 12 2 2,
    .add 13 12 2, .add 14 13 2, .add 15 14 2, .add 16 15 2, .add 17 16 2, .const 46 0, .call 0 17 46 17 ]

def midA : List Instr := [ .add 18 17 46, .add 25 12 3, .const 26 0, .add 31 2 1, .add 24 18 3 ]

def midB : List Instr :=
  [ .add 10 31 3, .add 11 10 1, .const 39 0, .blt 39 7 160, .jmp 163, .add 11 11 8, .add 39 39 1, .jmp 158,
    .load 9 11, .add 49 9 9, .add 49 49 9, .add 49 49 7, .add 49 49 7, .add 49 49 7, .add 49 49 7,
    .const 39 0, .blt 39 49 173, .jmp 178, .coin 46, .add 40 14 39, .store 40 46, .add 39 39 1, .jmp 171,
    .add 46 9 3, .call 1 14 46 15, .add 46 9 3, .call 2 14 46 16,
    .const 44 0, .const 43 0, .add 41 14 9 ]

def midC : List Instr := [ .add 41 41 9, .add 41 41 7, .add 41 41 7 ]

def outCode : List Instr :=
  [ .add 50 6 6, .blt 44 50 952, .sub 44 44 50, .jmp 949, .add 51 9 7, .add 51 51 7, .load 52 16,
    .blt 44 6 959, .sub 53 44 6, .sub 54 3 1, .jmp 961, .add 53 44 3, .add 54 1 3, .add 53 53 1,
    .blt 52 1 965, .blt 3 43 965, .jmp 966, .const 54 0, .const 0 5, .const 1 0, .const 2 0, .const 3 0,
    .const 4 0, .add 5 51 3, .store 53 54, .halt ]

def progBlocks : List (List Instr) :=
  [ setupCode, initCode, midA, circCode 54, midB, passCode 185, midC, passCode 568, outCode ]

def prog : Program := progBlocks.flatten

theorem prog_length : prog.length = 974 := by
  simp [prog, progBlocks, setupCode, initCode, midA, midB, midC, outCode, circCode_length, passCode_length]

theorem prog_blk (i : ℕ) (hi : i < 9) :
    CodeAt prog (((progBlocks.take i).map List.length).sum) (progBlocks[i]'(by simp [progBlocks]; omega)) := by
  have h : CodeAt prog 0 progBlocks.flatten := CodeAt.of_eq
  have := CodeAt.flatten h i (by simp [progBlocks]; omega)
  rw [zero_add] at this; exact this

theorem prog_setup : CodeAt prog 0 setupCode := by simpa [progBlocks] using prog_blk 0 (by norm_num)
theorem prog_init : CodeAt prog 34 initCode := by simpa [progBlocks, setupCode] using prog_blk 1 (by norm_num)
theorem prog_midA : CodeAt prog 49 midA := by simpa [progBlocks, setupCode, initCode] using prog_blk 2 (by norm_num)
theorem prog_circ : CodeAt prog 54 (circCode 54) := by
  simpa [progBlocks, setupCode, initCode, midA] using prog_blk 3 (by norm_num)
theorem prog_midB : CodeAt prog 155 midB := by
  simpa [progBlocks, setupCode, initCode, midA, circCode_length] using prog_blk 4 (by norm_num)
theorem prog_pass0 : CodeAt prog 185 (passCode 185) := by
  simpa [progBlocks, setupCode, initCode, midA, midB, circCode_length] using prog_blk 5 (by norm_num)
theorem prog_midC : CodeAt prog 565 midC := by
  simpa [progBlocks, setupCode, initCode, midA, midB, circCode_length, passCode_length] using prog_blk 6 (by norm_num)
theorem prog_pass1 : CodeAt prog 568 (passCode 568) := by
  simpa [progBlocks, setupCode, initCode, midA, midB, midC, circCode_length, passCode_length] using
    prog_blk 7 (by norm_num)
theorem prog_out : CodeAt prog 948 outCode := by
  simpa [progBlocks, setupCode, initCode, midA, midB, midC, circCode_length, passCode_length] using
    prog_blk 8 (by norm_num)

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

section setup
variable {O : Oracles}

/-- The save loop of the setup: cells `c … 60` are copied to `32L + c - 1, …`. -/
theorem setup_save (m0 : ℕ → ℤ) (L : ℕ) (hL : 4 ≤ L) (hz : ∀ a, L < a → m0 a = 0) :
    ∀ j m, (j ≤ 56 ∧ m 2 = ((61 - j : ℕ) : ℤ) ∧ m 0 = ((32 * L + (61 - j) - 1 : ℕ) : ℤ) ∧ m 1 = 1 ∧ m 4 = 61 ∧
        (∀ c, 1 ≤ c → c < 61 - j → m (32 * L + c - 1) = m0 c) ∧
        (∀ c, 5 ≤ c → c ≤ 60 → m c = m0 c) ∧
        (∀ a, 60 < a → (a < 32 * L ∨ 32 * L + (61 - j) - 1 ≤ a) → m a = m0 a)) →
      WP O prog 16 m (fun pc' mem' tt => (pc' = 23 ∧ mem' 0 = ((32 * L + 60 : ℕ) : ℤ) ∧ mem' 1 = 1 ∧
        (∀ c, 1 ≤ c → c ≤ 60 → mem' (32 * L + c - 1) = m0 c) ∧
        (∀ a, 60 < a → (a < 32 * L ∨ 32 * L + 59 < a) → mem' a = m0 a) ∧
        (∀ a, a < 61 → 4 < a → mem' a = m0 a ∨ True)) ∧ tt ≤ j * 6 + 2) := by
  apply wp_loop _ _ 6 2
  · rintro j m ⟨hj, m2, m0', m1, m4, msaved, morig, mrest⟩
    have hc : 61 - (j + 1) < 61 := by omega
    set c := 61 - (j + 1) with hc_def
    have hc5 : 5 ≤ c := by omega
    have hP := prog_setup
    refine wp_blt_t' (hP.get 16 rfl) m2 m4 (by omega) ?_
    refine wp_load' (hP.get 18 rfl) (v := m0 c) (by rw [m2]) (morig c hc5 (by omega)) ?_
    refine wp_store' (hP.get 19 rfl) (a := 32 * L + c - 1) (by simp [Function.update_apply, m0']) upd_eq ?_
    refine wp_add' (hP.get 20 rfl) (x := ((32 * L + c - 1 : ℕ) : ℤ)) (y := 1)
      (by simp [Function.update_apply, show (0:ℕ) ≠ 32 * L + c - 1 by omega, m0'])
      (by simp [Function.update_apply, show (1:ℕ) ≠ 32 * L + c - 1 by omega, m1])
      (r := ((32 * L + (61 - j) - 1 : ℕ) : ℤ)) (by push_cast; omega) ?_
    refine wp_add' (hP.get 21 rfl) (x := (c : ℤ)) (y := 1)
      (by simp [Function.update_apply, show (2:ℕ) ≠ 32 * L + c - 1 by omega, m2])
      (by simp [Function.update_apply, show (1:ℕ) ≠ 32 * L + c - 1 by omega, m1])
      (r := ((61 - j : ℕ) : ℤ)) (by push_cast; omega) ?_
    refine wp_jmp (hP.get 22 rfl) ?_
    refine WP.done ⟨rfl, ⟨by omega, by simp [Function.update_apply], by simp [Function.update_apply], ?_, ?_, ?_, ?_, ?_⟩,
      by omega⟩
    · simp [Function.update_apply, show (1:ℕ) ≠ 32 * L + c - 1 by omega, m1]
    · simp [Function.update_apply, show (4:ℕ) ≠ 32 * L + c - 1 by omega, m4]
    · intro c' hc' hc'2
      by_cases hcc : c' = c
      · subst hcc; simp [Function.update_apply, show 32 * L + c - 1 ≠ 2 by omega, show 32 * L + c - 1 ≠ 0 by omega]
      · rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
        exact msaved c' hc' (by omega)
    · intro c' hc' hc'2
      rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
      exact morig c' hc' hc'2
    · intro a ha1 ha2
      rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
      exact mrest a ha1 (by omega)
  · rintro m ⟨hj, m2, m0', m1, m4, msaved, morig, mrest⟩
    have hP := prog_setup
    refine wp_blt_f' (hP.get 16 rfl) m2 m4 (by simp) ?_
    refine wp_jmp (hP.get 17 rfl) ?_
    exact WP.done ⟨⟨rfl, by simpa using m0', m1, fun c hc hc2 => msaved c hc (by omega),
      fun a ha1 ha2 => mrest a ha1 (by omega), fun _ _ _ => Or.inr trivial⟩, by omega⟩

theorem setup_copy (m0 : ℕ → ℤ) (IB : ℕ) (hIB : 128 ≤ IB) :
    ∀ j m, (j ≤ IB - 61 ∧ m 3 = ((IB - j : ℕ) : ℤ) ∧ m 2 = (IB : ℤ) ∧ m 4 = ((IB - 1 : ℕ) : ℤ) ∧ m 1 = 1 ∧
        (∀ c, 61 ≤ c → c < IB - j → m (IB - 1 + c) = m0 c) ∧
        (∀ c, 1 ≤ c → c ≤ 60 → m (IB + c - 1) = m0 c) ∧
        (∀ a, 60 < a → a < IB → m a = m0 a) ∧
        (∀ a, IB - 1 + (IB - j) ≤ a → m a = m0 a)) →
      WP O prog 27 m (fun pc' mem' tt => (pc' = 34 ∧ mem' 2 = (IB : ℤ) ∧ mem' 1 = 1 ∧
        (∀ c, 1 ≤ c → c < IB → mem' (IB + c - 1) = m0 c) ∧
        (∀ a, 2 * IB - 1 ≤ a → mem' a = m0 a)) ∧ tt ≤ j * 6 + 2) := by
  apply wp_loop _ _ 6 2
  · rintro j m ⟨hj, m3, m2, m4, m1, mcop, msav, msrc, mrest⟩
    have hP := prog_setup
    set c := IB - (j + 1) with hc_def
    have hc61 : 61 ≤ c := by omega
    refine wp_blt_t' (hP.get 27 rfl) m3 m2 (by omega) ?_
    refine wp_load' (hP.get 29 rfl) (v := m0 c) (by rw [m3]) (msrc c (by omega) (by omega)) ?_
    refine wp_add' (hP.get 30 rfl) (x := ((IB - 1 : ℕ) : ℤ)) (y := (c : ℤ)) (by simp [Function.update_apply, m4])
      (by simp [Function.update_apply, m3]) (r := ((IB - 1 + c : ℕ) : ℤ)) (by push_cast; ring) ?_
    refine wp_store' (hP.get 31 rfl) (a := IB - 1 + c) (v := m0 c) upd_eq (by simp [Function.update_apply]) ?_
    refine wp_add' (hP.get 32 rfl) (x := (c : ℤ)) (y := 1)
      (by simp [Function.update_apply, show (3:ℕ) ≠ IB - 1 + c by omega, m3])
      (by simp [Function.update_apply, show (1:ℕ) ≠ IB - 1 + c by omega, m1]) (r := ((IB - j : ℕ) : ℤ))
      (by push_cast; omega) ?_
    refine wp_jmp (hP.get 33 rfl) ?_
    refine WP.done ⟨rfl, ⟨by omega, by simp [Function.update_apply], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · simp [Function.update_apply, show (2:ℕ) ≠ IB - 1 + c by omega, m2]
    · simp [Function.update_apply, show (4:ℕ) ≠ IB - 1 + c by omega, m4]
    · simp [Function.update_apply, show (1:ℕ) ≠ IB - 1 + c by omega, m1]
    · intro c' h1 h2
      by_cases hcc : c' = c
      · subst hcc; simp [Function.update_apply, show IB - 1 + c ≠ 3 by omega]
      · rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
        exact mcop c' h1 (by omega)
    · intro c' h1 h2
      rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
      exact msav c' h1 h2
    · intro a h1 h2
      rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
      exact msrc a h1 h2
    · intro a h1
      rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]
      exact mrest a (by omega)
  · rintro m ⟨hj, m3, m2, m4, m1, mcop, msav, msrc, mrest⟩
    have hP := prog_setup
    refine wp_blt_f' (hP.get 27 rfl) m3 m2 (by simp) ?_
    refine wp_jmp (hP.get 28 rfl) ?_
    refine WP.done ⟨⟨rfl, m2, m1, fun c h1 h2 => ?_, fun a h => mrest a (by omega)⟩, by omega⟩
    by_cases hc : c ≤ 60
    · exact msav c h1 hc
    · have := mcop c (by omega) (by omega)
      rwa [show IB - 1 + c = IB + c - 1 by omega] at this

theorem setup_spec (m0 : ℕ → ℤ) (L : ℕ) (hL : 4 ≤ L) (h0 : m0 0 = L) (hz : ∀ a, L < a → m0 a = 0) :
    WP O prog 0 m0 (fun pc' mem' tt => pc' = 34 ∧ mem' 2 = ((32 * L : ℕ) : ℤ) ∧ mem' 1 = 1 ∧
      (∀ c, 1 ≤ c → c < 32 * L → mem' (32 * L + c - 1) = m0 c) ∧
      (∀ a, 2 * (32 * L) - 1 ≤ a → mem' a = 0) ∧ tt ≤ 6 * (32 * L) + 400) := by
  have hP := prog_setup
  refine wp_add' (hP.get 0 rfl) h0 h0 (r := ((2 * L : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 1 rfl) upd_eq upd_eq (r := ((4 * L : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 2 rfl) upd_eq upd_eq (r := ((8 * L : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 3 rfl) upd_eq upd_eq (r := ((16 * L : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 4 rfl) upd_eq upd_eq (r := ((32 * L : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_store' (hP.get 5 rfl) (a := 32 * L) (v := m0 1) upd_eq (by simp [Function.update_apply] <;> omega) ?_
  refine wp_const (hP.get 6 rfl) (by norm_num) ?_
  refine wp_add' (hP.get 7 rfl) (x := ((32 * L : ℕ) : ℤ)) (y := 1)
    (by simp [Function.update_apply, show (0:ℕ) ≠ 32 * L by omega] <;> omega) upd_eq (r := ((32 * L + 1 : ℕ) : ℤ))
    (by push_cast; ring) ?_
  refine wp_store' (hP.get 8 rfl) (a := 32 * L + 1) (v := m0 2) upd_eq
    (by simp [Function.update_apply, show (2:ℕ) ≠ 32 * L by omega] <;> omega) ?_
  refine wp_add' (hP.get 9 rfl) (x := ((32 * L + 1 : ℕ) : ℤ)) (y := 1)
    (by simp [Function.update_apply, show (0:ℕ) ≠ 32 * L + 1 by omega] <;> omega)
    (by simp [Function.update_apply, show (1:ℕ) ≠ 32 * L + 1 by omega] <;> omega) (r := ((32 * L + 2 : ℕ) : ℤ))
    (by push_cast; ring) ?_
  refine wp_store' (hP.get 10 rfl) (a := 32 * L + 2) (v := m0 3) upd_eq
    (by simp [Function.update_apply, show (3:ℕ) ≠ 32 * L by omega, show (3:ℕ) ≠ 32 * L + 1 by omega] <;> omega) ?_
  refine wp_add' (hP.get 11 rfl) (x := ((32 * L + 2 : ℕ) : ℤ)) (y := 1)
    (by simp [Function.update_apply, show (0:ℕ) ≠ 32 * L + 2 by omega] <;> omega)
    (by simp [Function.update_apply, show (1:ℕ) ≠ 32 * L + 2 by omega, show (1:ℕ) ≠ 32 * L + 1 by omega] <;> omega)
    (r := ((32 * L + 3 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_store' (hP.get 12 rfl) (a := 32 * L + 3) (v := m0 4) upd_eq
    (by simp [Function.update_apply, show (4:ℕ) ≠ 32 * L by omega, show (4:ℕ) ≠ 32 * L + 1 by omega,
      show (4:ℕ) ≠ 32 * L + 2 by omega] <;> omega) ?_
  refine wp_add' (hP.get 13 rfl) (x := ((32 * L + 3 : ℕ) : ℤ)) (y := 1)
    (by simp [Function.update_apply, show (0:ℕ) ≠ 32 * L + 3 by omega] <;> omega)
    (by simp [Function.update_apply, show (1:ℕ) ≠ 32 * L + 3 by omega, show (1:ℕ) ≠ 32 * L + 2 by omega,
      show (1:ℕ) ≠ 32 * L + 1 by omega] <;> omega) (r := ((32 * L + 4 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_const (hP.get 14 rfl) (by norm_num) ?_
  refine wp_const (hP.get 15 rfl) (by norm_num) ?_
  refine (setup_save (O := O) m0 L hL hz 56 _ ⟨le_refl _, by simp [Function.update_apply] <;> omega,
    by simp [Function.update_apply] <;> omega, by simp [Function.update_apply] <;> omega,
    by simp [Function.update_apply] <;> omega, ?_, ?_, ?_⟩).bind ?_
  · intro c h1 h2
    have : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [Function.update_apply] <;> omega
  · intro c h1 h2
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  · intro a h1 h2
    simp only [Function.update_apply]
    split_ifs <;> first | omega | rfl
  rintro pc1 m1 t1 ⟨⟨rfl, m1_0, m1_1, m1sav, m1rest, -⟩, ht1⟩
  refine wp_const (hP.get 23 rfl) (by norm_num) ?_
  refine wp_sub' (hP.get 24 rfl) (x := ((32 * L + 60 : ℕ) : ℤ)) (y := 60) (by simp [Function.update_apply, m1_0])
    upd_eq (r := ((32 * L : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_sub' (hP.get 25 rfl) (x := ((32 * L : ℕ) : ℤ)) (y := 1) upd_eq (by simp [Function.update_apply, m1_1])
    (r := ((32 * L - 1 : ℕ) : ℤ)) (by push_cast; omega) ?_
  refine wp_const (hP.get 26 rfl) (by norm_num) ?_
  refine (setup_copy (O := O) m0 (32 * L) (by omega) (32 * L - 61) _ ⟨le_refl _, by simp [Function.update_apply]; omega,
    by simp [Function.update_apply], by simp [Function.update_apply], by simp [Function.update_apply, m1_1],
    fun c h1 h2 => by omega, fun c h1 h2 => ?_, fun a h1 h2 => ?_, fun a h1 => ?_⟩).mono ?_
  · rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]; exact m1sav c h1 h2
  · rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]; exact m1rest a h1 (by omega)
  · rw [upd_ne (by omega), upd_ne (by omega), upd_ne (by omega), upd_ne (by omega)]; exact m1rest a (by omega) (by omega)
  · rintro pc' m' t' ⟨⟨rfl, m'2, m'1, m'cop, m'rest⟩, ht'⟩
    refine ⟨rfl, m'2, m'1, m'cop, fun a ha => by rw [m'rest a ha, hz a (by omega)], by omega⟩

end setup

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

section mid
variable {O : Oracles}

theorem init_spec (m : ℕ → ℤ) (IB n : ℕ) (h1 : m 1 = 1) (h2 : m 2 = IB) (hn : m IB = n) (hIB : 64 ≤ IB) :
    WP O prog 34 m (fun pc' mem' tt => pc' = 48 ∧ mem' 1 = 1 ∧ mem' 2 = IB ∧ mem' 3 = 0 ∧ mem' 4 = 2 ∧
      mem' 5 = 3 ∧ mem' 6 = 4 ∧ mem' 7 = n ∧ mem' 8 = ((2 * n + 1 : ℕ) : ℤ) ∧ mem' 12 = ((2 * IB : ℕ) : ℤ) ∧
      mem' 13 = ((3 * IB : ℕ) : ℤ) ∧ mem' 14 = ((4 * IB : ℕ) : ℤ) ∧ mem' 15 = ((5 * IB : ℕ) : ℤ) ∧
      mem' 16 = ((6 * IB : ℕ) : ℤ) ∧ mem' 17 = ((7 * IB : ℕ) : ℤ) ∧ mem' 46 = 0 ∧
      (∀ a, 46 < a → mem' a = m a) ∧ tt = 14) := by
  have hP := prog_init
  refine wp_const (hP.get 0 rfl) (by norm_num) ?_
  refine wp_const (hP.get 1 rfl) (by norm_num) ?_
  refine wp_const (hP.get 2 rfl) (by norm_num) ?_
  refine wp_const (hP.get 3 rfl) (by norm_num) ?_
  refine wp_load' (hP.get 4 rfl) (a := IB) (v := (n : ℤ)) (by simp [Function.update_apply, h2])
    (by simp [Function.update_apply, show IB ≠ 6 by omega, show IB ≠ 5 by omega, show IB ≠ 4 by omega,
      show IB ≠ 3 by omega, hn]) ?_
  refine wp_add' (hP.get 5 rfl) upd_eq upd_eq rfl ?_
  refine wp_add' (hP.get 6 rfl) (x := (n : ℤ) + n) (y := 1) upd_eq (by simp [Function.update_apply, h1]) (r := ((2 * n + 1 : ℕ) : ℤ))
    (by push_cast; ring) ?_
  refine wp_add' (hP.get 7 rfl) (x := (IB : ℤ)) (y := (IB : ℤ)) (by simp [Function.update_apply, h2])
    (by simp [Function.update_apply, h2]) (r := ((2 * IB : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 8 rfl) (y := (IB : ℤ)) upd_eq (by simp [Function.update_apply, h2])
    (r := ((3 * IB : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 9 rfl) (y := (IB : ℤ)) upd_eq (by simp [Function.update_apply, h2])
    (r := ((4 * IB : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 10 rfl) (y := (IB : ℤ)) upd_eq (by simp [Function.update_apply, h2])
    (r := ((5 * IB : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 11 rfl) (y := (IB : ℤ)) upd_eq (by simp [Function.update_apply, h2])
    (r := ((6 * IB : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hP.get 12 rfl) (y := (IB : ℤ)) upd_eq (by simp [Function.update_apply, h2])
    (r := ((7 * IB : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_const (hP.get 13 rfl) (by norm_num) ?_
  refine WP.done ⟨rfl, ?_⟩
  simp only [Function.update_apply]
  refine ⟨by simp [h1], by simp [h2], by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
    by simp, by simp, by simp, by simp, by simp, fun a ha => ?_, trivial⟩
  simp [show a ≠ 46 by omega, show a ≠ 17 by omega, show a ≠ 16 by omega, show a ≠ 15 by omega,
    show a ≠ 14 by omega, show a ≠ 13 by omega, show a ≠ 12 by omega, show a ≠ 8 by omega, show a ≠ 7 by omega,
    show a ≠ 6 by omega, show a ≠ 5 by omega, show a ≠ 4 by omega, show a ≠ 3 by omega]

end mid

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

section mid2
variable {O : Oracles}

theorem pm_loop (m0 : ℕ → ℤ) (n s : ℕ) (h1 : m0 1 = 1) (h7 : m0 7 = n) (h8 : m0 8 = ((2 * n + 1 : ℕ) : ℤ)) :
    ∀ j mm, (j ≤ n ∧ mm 39 = ((n - j : ℕ) : ℤ) ∧ mm 11 = ((s + (n - j) * (2 * n + 1) : ℕ) : ℤ) ∧
        ∀ a, a ≠ 39 → a ≠ 11 → mm a = m0 a) →
      WP O prog 158 mm (fun pc' mem' tt => (pc' = 163 ∧ mem' 11 = ((s + n * (2 * n + 1) : ℕ) : ℤ) ∧
        ∀ a, a ≠ 39 → a ≠ 11 → mem' a = m0 a) ∧ tt ≤ j * 5 + 2) := by
  have hP := prog_midB
  apply wp_loop _ _ 5 2
  · rintro j mm ⟨hj, m39, m11, mfr⟩
    refine wp_blt_t' (hP.get 3 rfl) m39 ((mfr 7 (by decide) (by decide)).trans h7) (by omega) ?_
    refine wp_add' (hP.get 5 rfl) m11 ((mfr 8 (by decide) (by decide)).trans h8)
      (r := ((s + (n - j) * (2 * n + 1) : ℕ) : ℤ)) (by
        have : n - j = n - (j + 1) + 1 := by omega
        rw [this]; push_cast; ring) ?_
    refine wp_add' (hP.get 6 rfl) (x := ((n - (j + 1) : ℕ) : ℤ)) (y := 1) (by simp [Function.update_apply, m39])
      (by simp [Function.update_apply, (mfr 1 (by decide) (by decide)).trans h1]) (r := ((n - j : ℕ) : ℤ))
      (by push_cast; omega) ?_
    refine wp_jmp (hP.get 7 rfl) ?_
    refine WP.done ⟨rfl, ⟨by omega, by simp [Function.update_apply], by simp [Function.update_apply], fun a h39 h11 => ?_⟩,
      by omega⟩
    simp [Function.update_apply, h39, h11, mfr a h39 h11]
  · rintro mm ⟨hj, m39, m11, mfr⟩
    refine wp_blt_f' (hP.get 3 rfl) m39 ((mfr 7 (by decide) (by decide)).trans h7) (by simp) ?_
    refine wp_jmp (hP.get 4 rfl) ?_
    exact WP.done ⟨⟨rfl, by simpa using m11, mfr⟩, le_refl _⟩

end mid2

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

section mid3
variable {O : Oracles}

set_option maxHeartbeats 4000000 in
theorem mid_spec (m : ℕ → ℤ) (n mm IB Gmax : ℕ) (C : Circuit n)
    (hAD : ∀ L ∈ C, ∀ g ∈ L, gateWF g) (hGmax : ∀ L ∈ C, L.length ≤ Gmax)
    (h1 : m 1 = 1) (h2 : m 2 = IB) (h3 : m 3 = 0) (h4 : m 4 = 2) (h5 : m 5 = 3) (h6 : m 6 = 4)
    (h7 : m 7 = n) (h8 : m 8 = ((2 * n + 1 : ℕ) : ℤ)) (h12 : m 12 = ((2 * IB : ℕ) : ℤ))
    (h14 : m 14 = ((4 * IB : ℕ) : ℤ)) (h17 : m 17 = ((7 * IB : ℕ) : ℤ))
    (h46 : m 46 = (((C.length + 1) * (2 * n + 1) : ℕ) : ℤ))
    (hIB : 64 ≤ IB) (hn : 2 * n + 1 ≤ IB)
    (hC : ListAt m (IB + 1) (encCircuit C)) (hCL : IB + 1 + (encCircuit C).length + 1 + n * (2 * n + 1) < 2 * IB)
    (hm : m (IB + 1 + (encCircuit C).length + 1 + n * (2 * n + 1)) = mm)
    (hV : ∀ i < n, m (2 * IB + i) = 0)
    (hZ : ∀ i < (C.length + 1) * (2 * n + 1), m (7 * IB + (C.length + 1) * (2 * n + 1) + i) = 0) :
    WP O prog 49 m (fun pc' mem' tt => pc' = 171 ∧ mem' 1 = 1 ∧ mem' 39 = 0 ∧
      mem' 49 = ((3 * mm + 4 * n : ℕ) : ℤ) ∧ mem' 14 = ((4 * IB : ℕ) : ℤ) ∧ mem' 9 = mm ∧
      mem' 10 = ((IB + 1 + (encCircuit C).length : ℕ) : ℤ) ∧
      mem' 11 = ((IB + 1 + (encCircuit C).length + 1 + n * (2 * n + 1) : ℕ) : ℤ) ∧
      mem' 18 = ((7 * IB + (C.length + 1) * (2 * n + 1) : ℕ) : ℤ) ∧
      (∀ a, (a < 9 ∨ (12 ≤ a ∧ a < 18)) → mem' a = m a) ∧
      (∀ a, 49 < a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → mem' a = m a) ∧
      tt ≤ (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + 5 * n + 40) := by
  set NE := (C.length + 1) * (2 * n + 1) with hNE
  have hNEn : 2 * n + 1 ≤ NE := by rw [hNE]; nlinarith
  have hA := prog_midA
  refine wp_add' (hA.get 0 rfl) h17 h46 (r := ((7 * IB + NE : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hA.get 1 rfl) (x := ((2 * IB : ℕ) : ℤ)) (y := 0) (by simp [Function.update_apply, h12])
    (by simp [Function.update_apply, h3]) (r := ((2 * IB : ℕ) : ℤ)) (by simp) ?_
  refine wp_const (hA.get 2 rfl) (by norm_num) ?_
  refine wp_add' (hA.get 3 rfl) (x := (IB : ℤ)) (y := 1) (by simp [Function.update_apply, h2])
    (by simp [Function.update_apply, h1]) (r := ((IB + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hA.get 4 rfl) (x := ((7 * IB + NE : ℕ) : ℤ)) (y := 0) (by simp [Function.update_apply])
    (by simp [Function.update_apply, h3]) (r := ((7 * IB + NE : ℕ) : ℤ)) (by simp) ?_
  set m5 := Function.update (Function.update (Function.update (Function.update (Function.update m 18
    ((7 * IB + NE : ℕ) : ℤ)) 25 ((2 * IB : ℕ) : ℤ)) 26 0) 31 ((IB + 1 : ℕ) : ℤ)) 24 ((7 * IB + NE : ℕ) : ℤ) with hm5
  have e5 : ∀ a, a ≠ 18 → a ≠ 25 → a ≠ 26 → a ≠ 31 → a ≠ 24 → m5 a = m a := by
    intro a h18 h25 h26 h31 h24; simp [hm5, Function.update_apply, h18, h25, h26, h31, h24]
  refine (circCode_spec prog_circ m5 n (2 * IB) (IB + 1) (7 * IB + NE) Gmax C (eZero n C.length) (0, fun _ => 0)
    (by omega) (by omega) (by omega) hAD hGmax
    (by rw [e5 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1])
    (by rw [e5 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3])
    (by rw [e5 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4])
    (by rw [e5 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5])
    (by rw [e5 6 (by decide) (by decide) (by decide) (by decide) (by decide), h6])
    (by rw [e5 7 (by decide) (by decide) (by decide) (by decide) (by decide), h7])
    (by rw [e5 8 (by decide) (by decide) (by decide) (by decide) (by decide), h8])
    (by simp [hm5, Function.update_apply]) (by simp [hm5, Function.update_apply])
    (by simp [hm5, Function.update_apply]) (by simp [hm5, Function.update_apply])
    (fun l hl => by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega), hV l hl]; rfl)
    (by left; omega) (by right; omega)
    (ListAt.frame hC (fun j hj => e5 _ (by omega) (by omega) (by omega) (by omega) (by omega)))
    (listAt_eZero (fun i hi => by rw [e5 _ (by omega) (by omega) (by omega) (by omega) (by omega), hZ i hi]))
    (fun _ _ => by norm_num)).bind ?_
  rintro pc6 m6 t6 ⟨rfl, m6_31, m6_24, m6ph, m6V, m6fr, ht6⟩
  have cfr : ∀ a, (a < 19 ∨ 38 < a ∨ a = 25) → CircFrame a := by intro a ha; unfold CircFrame; omega
  have e6 : ∀ a, (a < 19 ∨ 38 < a) → a ≠ 18 → (a < 2 * IB ∨ 2 * IB + n ≤ a) → m6 a = m a := fun a ha h18 hV => by
    rw [m6fr a (cfr a (by omega)) (fun i _ => by omega), e5 a h18 (by omega) (by omega) (by omega) (by omega)]
  have g18 : m6 18 = ((7 * IB + NE : ℕ) : ℤ) := by
    rw [m6fr 18 (cfr 18 (by omega)) (fun i _ => by omega)]; simp [hm5, Function.update_apply]
  have hB := prog_midB
  refine wp_add' (hB.get 0 rfl) m6_31 ((e6 3 (by omega) (by decide) (by omega)).trans h3)
    (r := ((IB + 1 + (encCircuit C).length : ℕ) : ℤ)) (by simp) ?_
  refine wp_add' (hB.get 1 rfl) (x := ((IB + 1 + (encCircuit C).length : ℕ) : ℤ)) (y := 1) upd_eq
    (by simp [Function.update_apply, (e6 1 (by omega) (by decide) (by omega)).trans h1])
    (r := ((IB + 1 + (encCircuit C).length + 1 + 0 * (2 * n + 1) : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_const (hB.get 2 rfl) (by norm_num) ?_
  set m7 := Function.update (Function.update (Function.update m6 10 ((IB + 1 + (encCircuit C).length : ℕ) : ℤ)) 11
    ((IB + 1 + (encCircuit C).length + 1 + 0 * (2 * n + 1) : ℕ) : ℤ)) 39 0 with hm7
  refine (pm_loop (O := O) m7 n (IB + 1 + (encCircuit C).length + 1)
    (by simp [hm7, Function.update_apply, (e6 1 (by omega) (by decide) (by omega)).trans h1])
    (by simp [hm7, Function.update_apply, (e6 7 (by omega) (by decide) (by omega)).trans h7])
    (by simp [hm7, Function.update_apply, (e6 8 (by omega) (by decide) (by omega)).trans h8])
    n m7 ⟨le_refl _, by simp [hm7], by simp [hm7, Function.update_apply], fun a _ _ => rfl⟩).bind ?_
  rintro pc8 m8 t8 ⟨⟨rfl, m8_11, m8fr⟩, ht8⟩
  have e8 : ∀ a, (a < 19 ∨ 38 < a) → a ≠ 18 → a ≠ 10 → a ≠ 11 → a ≠ 39 → (a < 2 * IB ∨ 2 * IB + n ≤ a) →
      m8 a = m a := fun a ha h18 h10 h11 h39 hV => by
    rw [m8fr a h39 h11]; simp [hm7, Function.update_apply, h10, h11, h39]; exact e6 a ha h18 hV
  have g9 : m8 (IB + 1 + (encCircuit C).length + 1 + n * (2 * n + 1)) = mm := by
    rw [e8 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hm]
  refine wp_load' (hB.get 8 rfl) m8_11 g9 ?_
  refine wp_add' (hB.get 9 rfl) upd_eq upd_eq rfl ?_
  refine wp_add' (hB.get 10 rfl) (y := (mm : ℤ)) upd_eq (by simp [Function.update_apply]) rfl ?_
  have g7 : m8 7 = n := by rw [e8 7 (by omega) (by decide) (by decide) (by decide) (by decide) (by omega), h7]
  refine wp_add' (hB.get 11 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, g7]) rfl ?_
  refine wp_add' (hB.get 12 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, g7]) rfl ?_
  refine wp_add' (hB.get 13 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, g7]) rfl ?_
  refine wp_add' (hB.get 14 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, g7]) rfl ?_
  refine wp_const (hB.get 15 rfl) (by norm_num) ?_
  refine WP.done ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · simp [Function.update_apply, e8 1 (by omega) (by decide) (by decide) (by decide) (by decide) (by omega), h1]
  · simp [Function.update_apply]
  · simp [Function.update_apply]; push_cast; ring
  · simp [Function.update_apply, e8 14 (by omega) (by decide) (by decide) (by decide) (by decide) (by omega), h14]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
    rw [m8fr 10 (by decide) (by decide)]; simp [hm7]
  · simp [Function.update_apply, m8_11]
  · simp [Function.update_apply]
    rw [m8fr 18 (by decide) (by decide)]; simp [hm7, Function.update_apply, g18]
  · intro a ha
    have h49 : a ≠ 49 := by omega
    have h9 : a ≠ 9 := by omega
    have h39 : a ≠ 39 := by omega
    simp [Function.update_apply, h49, h9, h39]
    exact e8 a (by omega) (by omega) (by omega) (by omega) h39 (by omega)
  · intro a ha hV
    simp [Function.update_apply, show a ≠ 49 by omega, show a ≠ 9 by omega, show a ≠ 39 by omega]
    exact e8 a (by omega) (by omega) (by omega) (by omega) (by omega) hV

end mid3

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

section out
variable {O : Oracles}

theorem out_red (m0 : ℕ → ℤ) (TP0 : ℕ) (h50 : m0 50 = 8) :
    ∀ j m, (j ≤ TP0 / 8 ∧ m 44 = ((TP0 - 8 * (TP0 / 8 - j) : ℕ) : ℤ) ∧ ∀ a, a ≠ 44 → m a = m0 a) →
      WP O prog 949 m (fun pc' mem' tt => (pc' = 952 ∧ mem' 44 = ((TP0 % 8 : ℕ) : ℤ) ∧
        ∀ a, a ≠ 44 → mem' a = m0 a) ∧ tt ≤ j * 3 + 1) := by
  have hP := prog_out
  apply wp_loop _ _ 3 1
  · rintro j m ⟨hj, m44, mfr⟩
    have h8 := Nat.div_mul_le_self TP0 8
    refine wp_blt_f' (hP.get 1 rfl) m44 ((mfr 50 (by decide)).trans h50) (by push_cast; omega) ?_
    refine wp_sub' (hP.get 2 rfl) m44 ((mfr 50 (by decide)).trans h50)
      (r := ((TP0 - 8 * (TP0 / 8 - j) : ℕ) : ℤ)) (by omega) ?_
    refine wp_jmp (hP.get 3 rfl) ?_
    exact WP.done ⟨rfl, ⟨by omega, by simp, fun a ha => by simp [Function.update_apply, ha, mfr a ha]⟩, le_refl _⟩
  · rintro m ⟨hj, m44, mfr⟩
    refine wp_blt_t' (hP.get 1 rfl) m44 ((mfr 50 (by decide)).trans h50) (by omega) ?_
    refine WP.done ⟨⟨rfl, ?_, mfr⟩, le_refl _⟩
    rw [m44]; congr 1; omega

/-- The output list for reduced phase `j`, validity flag and exponent `k`. -/
def outList (j : ℕ) (ok : Bool) (k : ℕ) : List ℤ :=
  (List.range 4).map (fun i => if ok ∧ i = (if j < 4 then j else j - 4) then (if j < 4 then 1 else -1) else 0) ++ [(k : ℤ)]

theorem out_spec (m : ℕ → ℤ) (TP0 F accv n mm AA : ℕ) (hacc : accv ≤ 1)
    (h1 : m 1 = 1) (h3 : m 3 = 0) (h6 : m 6 = 4) (h7 : m 7 = n) (h9 : m 9 = mm) (h16 : m 16 = AA)
    (h43 : m 43 = F) (h44 : m 44 = TP0) (hAA : m AA = accv) (hAA64 : 64 ≤ AA) :
    WP O prog 948 m (fun pc' mem' tt => pc' = 973 ∧ mem' 0 = 5 ∧
      readBlock mem' 1 5 = outList (TP0 % 8) (accv = 1 ∧ F = 0) (mm + 2 * n) ∧ tt ≤ 3 * (TP0 / 8) + 30) := by
  have hP := prog_out
  -- common suffix: write the output
  have suffix : ∀ (mx : ℕ → ℤ) (pos : ℕ) (val : ℤ) (sft : ℕ), pos < 4 → sft ≤ 3 * (TP0 / 8) + 21 →
      mx 51 = ((mm + 2 * n : ℕ) : ℤ) → mx 53 = ((pos + 1 : ℕ) : ℤ) → mx 54 = val →
      (val = if (accv = 1 ∧ F = 0) then (if TP0 % 8 < 4 then 1 else -1) else 0) →
      pos = (if TP0 % 8 < 4 then TP0 % 8 else TP0 % 8 - 4) →
      WP O prog 966 mx (fun pc' mem' tt => (fun pc' mem' tt => pc' = 973 ∧ mem' 0 = 5 ∧
        readBlock mem' 1 5 = outList (TP0 % 8) (accv = 1 ∧ F = 0) (mm + 2 * n) ∧ tt ≤ 3 * (TP0 / 8) + 30)
        pc' mem' (tt + sft)) := by
    intro mx pos val sft hpos hsft m51 m53 m54 hval hposd
    refine wp_const (hP.get 18 rfl) (by norm_num) ?_
    refine wp_const (hP.get 19 rfl) (by norm_num) ?_
    refine wp_const (hP.get 20 rfl) (by norm_num) ?_
    refine wp_const (hP.get 21 rfl) (by norm_num) ?_
    refine wp_const (hP.get 22 rfl) (by norm_num) ?_
    refine wp_add' (hP.get 23 rfl) (x := ((mm + 2 * n : ℕ) : ℤ)) (y := 0) (by simp [Function.update_apply, m51])
      (by simp [Function.update_apply]) (r := ((mm + 2 * n : ℕ) : ℤ)) (by simp) ?_
    refine wp_store' (hP.get 24 rfl) (a := pos + 1) (v := val) (by simp [Function.update_apply, m53])
      (by simp [Function.update_apply, m54]) ?_
    refine WP.done ⟨rfl, by simp [Function.update_apply], ?_, by omega⟩
    simp only [readBlock, outList]
    rw [show List.range 5 = [0, 1, 2, 3, 4] from rfl, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    have hcell : ∀ i, i < 4 → Function.update (Function.update (Function.update (Function.update
        (Function.update (Function.update (Function.update mx 0 5) 1 0) 2 0) 3 0) 4 0) 5 ((mm + 2 * n : ℕ) : ℤ))
        (pos + 1) val (1 + i) = if (accv = 1 ∧ F = 0) ∧ i = pos then (if TP0 % 8 < 4 then 1 else -1) else 0 := by
      intro i hi
      by_cases hip : i = pos
      · subst hip; rw [show 1 + i = i + 1 by ring, upd_eq, hval]; split_ifs <;> simp_all
      · rw [upd_ne (by omega)]
        have : (1 + i = 1 ∨ 1 + i = 2 ∨ 1 + i = 3 ∨ 1 + i = 4) := by omega
        rcases this with h | h | h | h <;> rw [h] <;> simp [Function.update_apply, hip] <;> omega
    rw [hcell 0 (by norm_num), hcell 1 (by norm_num), hcell 2 (by norm_num), hcell 3 (by norm_num)]
    rw [show 1 + 4 = 5 from rfl, upd_ne (by omega)]
    simp [Function.update_apply, ← hposd]
  -- from 961: address and validity checks
  have mid : ∀ (mx : ℕ → ℤ) (pos : ℕ) (v : ℤ) (sft : ℕ), pos < 4 → sft ≤ 3 * (TP0 / 8) + 13 →
      mx 51 = ((mm + 2 * n : ℕ) : ℤ) → mx 53 = (pos : ℤ) → mx 54 = v → mx 52 = accv → mx 1 = 1 → mx 3 = 0 →
      mx 43 = F → v = (if TP0 % 8 < 4 then 1 else -1) →
      pos = (if TP0 % 8 < 4 then TP0 % 8 else TP0 % 8 - 4) →
      WP O prog 961 mx (fun pc' mem' tt => (fun pc' mem' tt => pc' = 973 ∧ mem' 0 = 5 ∧
        readBlock mem' 1 5 = outList (TP0 % 8) (accv = 1 ∧ F = 0) (mm + 2 * n) ∧ tt ≤ 3 * (TP0 / 8) + 30)
        pc' mem' (tt + sft)) := by
    intro mx pos v sft hpos hsft m51 m53 m54 m52 m1 m3 m43 hv hposd
    refine wp_add' (hP.get 13 rfl) m53 m1 (r := ((pos + 1 : ℕ) : ℤ)) (by push_cast; ring) ?_
    by_cases ha : accv = 1
    · refine wp_blt_f' (hP.get 14 rfl) (x := (accv : ℤ)) (y := 1) (by simp [Function.update_apply, m52])
        (by simp [Function.update_apply, m1]) (by omega) ?_
      by_cases hF : F = 0
      · refine wp_blt_f' (hP.get 15 rfl) (x := 0) (y := (F : ℤ)) (by simp [Function.update_apply, m3])
          (by simp [Function.update_apply, m43]) (by omega) ?_
        refine wp_jmp (hP.get 16 rfl) ?_
        refine (suffix _ pos v (sft + 4) hpos (by omega) (by simp [Function.update_apply, m51])
          (by simp [Function.update_apply]) (by simp [Function.update_apply, m54]) (by simp [ha, hF, hv]) hposd).mono ?_
        rintro pc' mem' tt ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩
      · refine wp_blt_t' (hP.get 15 rfl) (x := 0) (y := (F : ℤ)) (by simp [Function.update_apply, m3])
          (by simp [Function.update_apply, m43]) (by omega) ?_
        refine wp_const (hP.get 17 rfl) (by norm_num) ?_
        refine (suffix _ pos 0 (sft + 4) hpos (by omega) (by simp [Function.update_apply, m51])
          (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by simp [hF]) hposd).mono ?_
        rintro pc' mem' tt ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩
    · refine wp_blt_t' (hP.get 14 rfl) (x := (accv : ℤ)) (y := 1) (by simp [Function.update_apply, m52])
        (by simp [Function.update_apply, m1]) (by omega) ?_
      refine wp_const (hP.get 17 rfl) (by norm_num) ?_
      refine (suffix _ pos 0 (sft + 3) hpos (by omega) (by simp [Function.update_apply, m51])
        (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by simp [ha]) hposd).mono ?_
      rintro pc' mem' tt ⟨h1, h2, h3, h4⟩; exact ⟨h1, h2, h3, by omega⟩
  refine wp_add' (hP.get 0 rfl) h6 h6 rfl ?_
  refine (out_red (O := O) (Function.update m 50 (4 + 4)) TP0 (by simp) (TP0 / 8) _
    ⟨le_refl _, by simp [Function.update_apply, h44], fun a _ => rfl⟩).bind ?_
  rintro pc1 m1 t1 ⟨⟨rfl, m1_44, m1fr⟩, ht1⟩
  have g : ∀ a, a ≠ 44 → a ≠ 50 → m1 a = m a := fun a h44 h50 => by
    rw [m1fr a h44]; simp [Function.update_apply, h50]
  refine wp_add' (hP.get 4 rfl) ((g 9 (by decide) (by decide)).trans h9) ((g 7 (by decide) (by decide)).trans h7)
    rfl ?_
  refine wp_add' (hP.get 5 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, (g 7 (by decide) (by decide)).trans h7])
    (r := ((mm + 2 * n : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_load' (hP.get 6 rfl) (a := AA) (v := (accv : ℤ))
    (by simp [Function.update_apply, (g 16 (by decide) (by decide)).trans h16])
    (by simp [Function.update_apply, show AA ≠ 51 by omega, g AA (by omega) (by omega), hAA]) ?_
  have hj8 : TP0 % 8 < 8 := Nat.mod_lt _ (by norm_num)
  by_cases hj : TP0 % 8 < 4
  · refine wp_blt_t' (hP.get 7 rfl) (x := ((TP0 % 8 : ℕ) : ℤ)) (y := 4) (by simp [Function.update_apply, m1_44])
      (by simp [Function.update_apply, (g 6 (by decide) (by decide)).trans h6]) (by omega) ?_
    refine wp_add' (hP.get 11 rfl) (x := ((TP0 % 8 : ℕ) : ℤ)) (y := 0) (by simp [Function.update_apply, m1_44])
      (by simp [Function.update_apply, (g 3 (by decide) (by decide)).trans h3]) (r := ((TP0 % 8 : ℕ) : ℤ)) (by simp) ?_
    refine wp_add' (hP.get 12 rfl) (x := 1) (y := 0) (by simp [Function.update_apply, (g 1 (by decide) (by decide)).trans h1])
      (by simp [Function.update_apply, (g 3 (by decide) (by decide)).trans h3]) (r := 1) (by simp) ?_
    refine (mid _ (TP0 % 8) 1 (t1 + 7) hj (by omega) (by simp [Function.update_apply])
      (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by simp [Function.update_apply])
      (by simp [Function.update_apply, (g 1 (by decide) (by decide)).trans h1])
      (by simp [Function.update_apply, (g 3 (by decide) (by decide)).trans h3])
      (by simp [Function.update_apply, (g 43 (by decide) (by decide)).trans h43]) (by simp [hj]) (by simp [hj])).mono ?_
    rintro pc' mem' tt ⟨h1', h2', h3', h4'⟩; exact ⟨h1', h2', h3', by omega⟩
  · refine wp_blt_f' (hP.get 7 rfl) (x := ((TP0 % 8 : ℕ) : ℤ)) (y := 4) (by simp [Function.update_apply, m1_44])
      (by simp [Function.update_apply, (g 6 (by decide) (by decide)).trans h6]) (by omega) ?_
    refine wp_sub' (hP.get 8 rfl) (x := ((TP0 % 8 : ℕ) : ℤ)) (y := 4) (by simp [Function.update_apply, m1_44])
      (by simp [Function.update_apply, (g 6 (by decide) (by decide)).trans h6]) (r := ((TP0 % 8 - 4 : ℕ) : ℤ))
      (by push_cast; omega) ?_
    refine wp_sub' (hP.get 9 rfl) (x := 0) (y := 1) (by simp [Function.update_apply, (g 3 (by decide) (by decide)).trans h3])
      (by simp [Function.update_apply, (g 1 (by decide) (by decide)).trans h1]) (r := -1) (by simp) ?_
    refine wp_jmp (hP.get 10 rfl) ?_
    refine (mid _ (TP0 % 8 - 4) (-1) (t1 + 8) (by omega) (by omega) (by simp [Function.update_apply])
      (by simp [Function.update_apply]) (by simp [Function.update_apply]) (by simp [Function.update_apply])
      (by simp [Function.update_apply, (g 1 (by decide) (by decide)).trans h1])
      (by simp [Function.update_apply, (g 3 (by decide) (by decide)).trans h3])
      (by simp [Function.update_apply, (g 43 (by decide) (by decide)).trans h43]) (by simp [hj]) (by simp [hj])).mono ?_
    rintro pc' mem' tt ⟨h1', h2', h3', h4'⟩; exact ⟨h1', h2', h3', by omega⟩

end out

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open scoped ENNReal

theorem uniform_bind_map_snoc {γ : Type} (j : ℕ) (H : (Fin j → Bool) → Bool → γ) :
    (PMF.uniformOfFintype (Fin j → Bool)).bind (fun ω => (PMF.uniformOfFintype Bool).map (fun b => H ω b)) =
      (PMF.uniformOfFintype (Fin (j + 1) → Bool)).map (fun ω' => H (Fin.init ω') (ω' (Fin.last j))) := by
  classical
  ext x
  rw [PMF.bind_apply, PMF.map_apply, tsum_fintype, tsum_fintype]
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  rw [← (Fin.snocEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ω _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have hi : Fin.init ((Fin.snocEquiv fun _ => Bool) (b, ω)) = ω := by
    funext i; simp [Fin.snocEquiv, Fin.init_snoc]
  have hl : ((Fin.snocEquiv fun _ => Bool) (b, ω)) (Fin.last j) = b := by
    simp [Fin.snocEquiv, Fin.snoc_last]
  rw [hi, hl]
  split_ifs
  · rw [pow_succ, Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top 2))
      (Or.inl (ENNReal.natCast_ne_top _))]
  · simp

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

/-- The generic cost and bit-length accounting of `t` steps (second half of `Run`). -/
def CostOK (c c' : Config) (t : ℕ) : Prop :=
  c'.word = c.word ∧ ∀ b, 16 ≤ b → BL b c.mem → BL (b + t) c'.mem ∧ c'.cost ≤ c.cost + t * (3 * (b + t) + 4)

theorem CostOK.trans {c c' c'' : Config} {t u : ℕ} (h1 : CostOK c c' t) (h2 : CostOK c' c'' u) :
    CostOK c c'' (t + u) := by
  obtain ⟨hw, hb⟩ := h1
  obtain ⟨hw', hb'⟩ := h2
  refine ⟨by rw [hw', hw], fun b hb16 hB => ?_⟩
  obtain ⟨h1, h2⟩ := hb b hb16 hB
  obtain ⟨h3, h4⟩ := hb' (b + t) (by omega) h1
  refine ⟨by simpa [add_assoc] using h3, ?_⟩
  have : t * (3 * (b + t) + 4) + u * (3 * (b + t + u) + 4) ≤ (t + u) * (3 * (b + (t + u)) + 4) := by nlinarith
  omega

theorem Run.costOK {O : Oracles} {P : Program} {c c' : Config} {t : ℕ} (h : Run O P c c' t) : CostOK c c' t :=
  ⟨h.2.1, h.2.2⟩

/-- One deterministic step as a `Run`, from a `WP` single-step lemma. -/
theorem run_of_wp_step {O : Oracles} {P : Program} {c : Config} {pc' : ℕ} {mem' : ℕ → ℤ}
    (h : WP O P c.pc c.mem (fun pc'' mem'' t => pc'' = pc' ∧ mem'' = mem' ∧ t = 1)) :
    ∃ c', Run O P c c' 1 ∧ c'.pc = pc' ∧ c'.mem = mem' := by
  obtain ⟨c', t, hr, h1, h2, rfl⟩ := h c.cost c.word
  exact ⟨c', by simpa using hr, h1, h2⟩

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-- Bit value written by a coin. -/
def bitv (b : Bool) : ℤ := if b then 1 else 0

/-- Invariant of the coin loop after `j` iterations with coins `ω`. -/
def CoinInv (c₀ : Config) (RA : ℕ) (j : ℕ) (ω : Fin j → Bool) (c' : Config) : Prop :=
  c'.pc = 171 ∧ c'.mem 39 = j ∧ (∀ i : Fin j, c'.mem (RA + i) = bitv (ω i)) ∧
    (∀ a, a ≠ 39 → a ≠ 40 → a ≠ 46 → (a < RA ∨ RA + j ≤ a) → c'.mem a = c₀.mem a) ∧ CostOK c₀ c' (6 * j)

theorem coin_loop (O : Oracles) (c₀ : Config) (K RA : ℕ) (hRA : 64 ≤ RA) (hpc : c₀.pc = 171)
    (h39 : c₀.mem 39 = 0) (h49 : c₀.mem 49 = K) (h14 : c₀.mem 14 = RA) (h1 : c₀.mem 1 = 1) :
    ∀ j, j ≤ K → ∃ F : (Fin j → Bool) → Config,
      runSteps O prog c₀ (6 * j) = (PMF.uniformOfFintype (Fin j → Bool)).map F ∧ ∀ ω, CoinInv c₀ RA j ω (F ω) := by
  have hP := prog_midB
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun _ => c₀, ?_, fun ω => ⟨hpc, by simp [h39], fun i => i.elim0, fun a _ _ _ _ => rfl, ?_⟩⟩
    · simp only [Nat.mul_zero, runSteps]
      exact (PMF.map_const _ _).symm
    · exact (Run.refl O prog c₀).costOK
  | succ j ih =>
    intro hj
    obtain ⟨F, hF, hinv⟩ := ih (by omega)
    -- one iteration from a head configuration
    have hiter : ∀ ω : Fin j → Bool, ∃ G : Bool → Config,
        runSteps O prog (F ω) 6 = (PMF.uniformOfFintype Bool).map G ∧
        ∀ b, CoinInv c₀ RA (j + 1) (Fin.snoc (α := fun _ => Bool) ω b) (G b) := by
      intro ω
      obtain ⟨hpc', h39', hbits, hfr, hcost⟩ := hinv ω
      set c := F ω with hc
      have r49 : c.mem 49 = K := by rw [hfr 49 (by decide) (by decide) (by decide) (by omega), h49]
      have r14 : c.mem 14 = RA := by rw [hfr 14 (by decide) (by decide) (by decide) (by omega), h14]
      have r1 : c.mem 1 = 1 := by rw [hfr 1 (by decide) (by decide) (by decide) (by omega), h1]
      -- step 1: the loop test
      have w1 : WP O prog c.pc c.mem (fun pc'' mem'' t => pc'' = 173 ∧ mem'' = c.mem ∧ t = 1) := by
        rw [hpc']
        exact wp_blt_t' (hP.get 16 rfl) h39' r49 (by omega) (WP.done ⟨rfl, rfl, rfl⟩)
      obtain ⟨c1, hr1, hc1pc, hc1mem⟩ := run_of_wp_step w1
      -- steps 3-6 after the coin
      have w2 : ∀ b : Bool, ∃ c', Run O prog ⟨174, Function.update c.mem 46 (bitv b), c1.cost + 1, c1.word⟩ c' 4 ∧
          c'.pc = 171 ∧ c'.mem = Function.update (Function.update (Function.update
            (Function.update c.mem 46 (bitv b)) 40 ((RA + j : ℕ) : ℤ)) (RA + j) (bitv b)) 39 ((j + 1 : ℕ) : ℤ) := by
        intro b
        have : WP O prog 174 (Function.update c.mem 46 (bitv b)) (fun pc'' mem'' t => pc'' = 171 ∧
            mem'' = Function.update (Function.update (Function.update
              (Function.update c.mem 46 (bitv b)) 40 ((RA + j : ℕ) : ℤ)) (RA + j) (bitv b)) 39 ((j + 1 : ℕ) : ℤ) ∧
            t = 4) := by
          refine wp_add' (hP.get 19 rfl) (x := (RA : ℤ)) (y := (j : ℤ)) (by simp [Function.update_apply, r14])
            (by simp [Function.update_apply, h39']) (r := ((RA + j : ℕ) : ℤ)) (by push_cast; ring) ?_
          refine wp_store' (hP.get 20 rfl) (a := RA + j) (v := bitv b) upd_eq (by simp [Function.update_apply]) ?_
          refine wp_add' (hP.get 21 rfl) (x := (j : ℤ)) (y := 1)
            (by simp [Function.update_apply, show (39:ℕ) ≠ RA + j by omega, h39'])
            (by simp [Function.update_apply, show (1:ℕ) ≠ RA + j by omega, r1]) (r := ((j + 1 : ℕ) : ℤ))
            (by push_cast; ring) ?_
          exact wp_jmp (hP.get 22 rfl) (WP.done ⟨rfl, rfl, rfl⟩)
        obtain ⟨c', t, hr, h1', h2', rfl⟩ := this (c1.cost + 1) c1.word
        exact ⟨c', hr, h1', h2'⟩
      choose G hG using w2
      refine ⟨G, ?_, fun b => ?_⟩
      · rw [show (6 : ℕ) = 1 + (1 + 4) from rfl, runSteps_add, hr1.1, PMF.pure_bind, runSteps_add]
        have hstep : runSteps O prog c1 1 = (PMF.uniformOfFintype Bool).map
            (fun b => (⟨174, Function.update c.mem 46 (bitv b), c1.cost + 1, c1.word⟩ : Config)) := by
          rw [runSteps, runSteps, PMF.pure_bind]
          have hcoin : prog[c1.pc]? = some (Instr.coin 46) := by rw [hc1pc]; exact hP.get 18 rfl
          simp only [step, hcoin]
          congr 1; funext b'
          cases b' <;> simp [bitv, hc1pc, hc1mem]
        rw [hstep, PMF.bind_map]
        have hfun : ((fun c' => runSteps O prog c' 4) ∘ fun b : Bool =>
            (⟨174, Function.update c.mem 46 (bitv b), c1.cost + 1, c1.word⟩ : Config)) = fun b => PMF.pure (G b) :=
          funext (fun b => (hG b).1.1)
        rw [hfun]; exact PMF.bind_pure_comp G _
      · obtain ⟨hr, hpcG, hmemG⟩ := hG b
        refine ⟨hpcG, by simp [hmemG], fun i => ?_, fun a h39 h40 h46 ha => ?_, ?_⟩
        · obtain ⟨iv, hiv⟩ := i
          rw [hmemG]
          by_cases hi : iv = j
          · subst hi
            have : (⟨iv, hiv⟩ : Fin (iv + 1)) = Fin.last iv := rfl
            rw [this]
            simp [Function.update_apply, show RA + iv ≠ 39 by omega, Fin.snoc_last]
          · have hi' : iv < j := by omega
            have := hbits ⟨iv, hi'⟩
            simp [Function.update_apply, show RA + iv ≠ 39 by omega, show RA + iv ≠ RA + j by omega,
              show RA + iv ≠ 40 by omega, show RA + iv ≠ 46 by omega]
            rw [this]
            have : (Fin.snoc (α := fun _ => Bool) ω b ⟨iv, hiv⟩) = ω ⟨iv, hi'⟩ := by
              rw [show (⟨iv, hiv⟩ : Fin (j + 1)) = Fin.castSucc ⟨iv, hi'⟩ from rfl, Fin.snoc_castSucc]
            rw [this, if_neg hi]
        · rw [hmemG]
          simp [Function.update_apply, h39, h40, h46, show a ≠ RA + j by omega]
          exact hfr a h39 h40 h46 (by omega)
        · have hcoinok : CostOK c1 ⟨174, Function.update c.mem 46 (bitv b), c1.cost + 1, c1.word⟩ 1 := by
            refine ⟨rfl, fun bb hbb hB => ⟨?_, by simp <;> omega⟩⟩
            have hB' : BL bb c.mem := by rw [← hc1mem]; exact hB
            exact (hB'.update 46 (bitv b) (by
              have : (bitv b).natAbs ≤ 1 := by cases b <;> simp [bitv]
              have : 1 < 2 ^ bb := Nat.one_lt_two_pow (by omega)
              omega)).mono (by omega)
          have := (hcost.trans hr1.costOK).trans (hcoinok.trans hr.costOK)
          simpa [Nat.mul_succ, add_assoc] using this
    choose G hG using hiter
    refine ⟨fun ω' => G (Fin.init ω') (ω' (Fin.last j)), ?_, fun ω' => ?_⟩
    · rw [show 6 * (j + 1) = 6 * j + 6 by ring, runSteps_add, hF, PMF.bind_map]
      rw [show ((fun c' => runSteps O prog c' 6) ∘ F) = fun ω => (PMF.uniformOfFintype Bool).map (G ω) from
        funext (fun ω => (hG ω).1)]
      exact uniform_bind_map_snoc j G
    · have := (hG (Fin.init ω')).2 (ω' (Fin.last j))
      rwa [Fin.snoc_init_self] at this

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem runSteps_of_run {O : Oracles} {P : Program} {c c' : Config} {t R : ℕ} (h : Run O P c c' t) (hR : t ≤ R) :
    runSteps O P c R = runSteps O P c' (R - t) := by
  rw [show R = t + (R - t) by omega, runSteps_add, h.1, PMF.pure_bind]; congr 1; omega

theorem runSteps_step {O : Oracles} {P : Program} (c : Config) (R : ℕ) :
    runSteps O P c (R + 1) = (step O P c).bind (fun c' => runSteps O P c' R) := runSteps_succ' O P c R

theorem expect_map_fintype {α : Type} [Fintype α] (ν : PMF α) (g : α → List ℤ) (f : List ℤ → ℂ) :
    ∑' l, (((ν.map g) l).toReal : ℂ) * f l = ∑ x, ((ν x).toReal : ℂ) * f (g x) := by
  have h2 : ∀ l, (((ν.map g) l).toReal : ℂ) * f l = ∑ x, if l = g x then ((ν x).toReal : ℂ) * f (g x) else 0 := by
    intro l
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by split_ifs <;> simp [PMF.apply_ne_top]),
      Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    by_cases h : l = g x
    · subst h; simp
    · simp [h]
  simp_rw [h2]
  rw [Summable.tsum_finsetSum (fun x _ => (hasSum_ite_eq (g x) _).summable)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [tsum_ite_eq]

theorem support_map_finite {α : Type} [Fintype α] (ν : PMF α) (g : α → List ℤ) : (ν.map g).support.Finite := by
  rw [PMF.support_map]
  exact (Set.finite_range g).subset (fun l ⟨x, _, hx⟩ => ⟨x, hx⟩)

theorem bitN_zero {n : ℕ} : bitN (0 : Bits n) = fun _ => 0 := by
  funext i; simp [bitN]

theorem mism_zero_iff {n : ℕ} (v w : ℕ → ℕ) (hv : ∀ i < n, v i ≤ 1) (hw : ∀ i < n, w i ≤ 1) :
    mism v w n = 0 ↔ bitsOf (n := n) v = bitsOf (n := n) w := by
  unfold mism
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h; funext i
    have := h (Finset.mem_range.2 i.2)
    simp only [ne_eq, not_not] at this
    simp [bitsOf, this]
  · intro h i hi
    have := congrFun h ⟨i, Finset.mem_range.1 hi⟩
    simp only [bitsOf] at this
    have h1 := hv i (Finset.mem_range.1 hi); have h2 := hw i (Finset.mem_range.1 hi)
    simp only [ne_eq, not_not]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with a | a <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h2 with b | b <;> simp_all

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem decValue_outList (j : ℕ) (hj : j < 8) (ok : Bool) (k : ℕ) :
    decValue (outList j ok k) = (if ok then zeta8 ^ j else 0) * (2 : ℂ) ^ (k : ℤ) := by
  have h4 := zeta8_four
  have h5 : zeta8 ^ 5 = - zeta8 := by rw [pow_succ, h4]; ring
  have h6 : zeta8 ^ 6 = - zeta8 ^ 2 := by rw [show (6:ℕ) = 4 + 2 from rfl, pow_add, h4]; ring
  have h7 : zeta8 ^ 7 = - zeta8 ^ 3 := by rw [show (7:ℕ) = 4 + 3 from rfl, pow_add, h4]; ring
  cases ok <;> interval_cases j <;> simp [outList, decValue, List.range_succ, h4, h5, h6, h7]

theorem pStep_mono {n : ℕ} (p : PauliString n) (st : ℤ × (ℕ → ℕ)) : st.1 ≤ (pStep p st).1 := by
  simp only [pStep]; omega

theorem layStep_mono {n : ℕ} (L : Layer n) : ∀ st : ℤ × (ℕ → ℕ), st.1 ≤ (layStep L st).1 := by
  induction L with
  | nil => intro st; simp [layStep]
  | cons g L ih =>
    intro st
    have h1 : st.1 ≤ (gStep g st).1 := by simp only [gStep]; omega
    exact h1.trans (by simpa [layStep] using ih (gStep g st))

theorem circPre_mono {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (st : ℤ × (ℕ → ℕ)) :
    ∀ j, st.1 ≤ (circPre C e j st).1 := by
  intro j
  induction j with
  | zero => simp [circPre]
  | succ j ih =>
    rw [circPre_succ, circStep]
    refine ih.trans ((?_ : (circPre C e j st).1 ≤ _).trans (pStep_mono _ _))
    split_ifs
    · exact le_refl _
    · exact layStep_mono _ _

theorem selPre_mono {n k : ℕ} (Q : Fin k → PauliString n) (rb sb : ℕ → ℕ) (st : ℤ × (ℕ → ℕ)) :
    ∀ j, st.1 ≤ (selPre Q rb sb j st).1 := by
  intro j
  induction j with
  | zero => simp [selPre]
  | succ j ih =>
    rw [selPre_succ, selStep]
    refine ih.trans ?_
    split_ifs
    · have := pStep_mono (qAt Q j) (selPre Q rb sb j st); simp only; linarith
    · exact pStep_mono _ _
    · exact le_refl _

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-- Cost accounting with an additive slack (for oracle calls). -/
def CostX (c c' : Config) (t extra : ℕ) : Prop :=
  c'.word = c.word ∧ ∀ b, 16 ≤ b → BL b c.mem → BL (b + t) c'.mem ∧
    c'.cost ≤ c.cost + t * (3 * (b + t) + 4) + extra

theorem CostX.of_ok {c c' : Config} {t : ℕ} (h : CostOK c c' t) : CostX c c' t 0 :=
  ⟨h.1, fun b hb hB => by have := h.2 b hb hB; exact ⟨this.1, by simpa using this.2⟩⟩

theorem CostX.trans {c c' c'' : Config} {t u x y : ℕ} (h1 : CostX c c' t x) (h2 : CostX c' c'' u y) :
    CostX c c'' (t + u) (x + y) := by
  obtain ⟨hw, hb⟩ := h1
  obtain ⟨hw', hb'⟩ := h2
  refine ⟨by rw [hw', hw], fun b hb16 hB => ?_⟩
  obtain ⟨h1, h2⟩ := hb b hb16 hB
  obtain ⟨h3, h4⟩ := hb' (b + t) (by omega) h1
  refine ⟨by simpa [add_assoc] using h3, ?_⟩
  have : t * (3 * (b + t) + 4) + u * (3 * (b + t + u) + 4) ≤ (t + u) * (3 * (b + (t + u)) + 4) := by nlinarith
  omega

theorem writeBlock_listAt (mem : ℕ → ℤ) (start : ℕ) (l : List ℤ) : ListAt (writeBlock mem start l) start l := by
  intro j hj; simp [writeBlock, hj, List.getD_eq_getElem _ _ hj]

theorem writeBlock_frame (mem : ℕ → ℤ) (start : ℕ) (l : List ℤ) (a : ℕ) (h : a < start ∨ start + l.length ≤ a) :
    writeBlock mem start l a = mem a := by
  simp only [writeBlock]; split_ifs with h' <;> [omega; rfl]

theorem readBlock_of_listAt {mem : ℕ → ℤ} {start : ℕ} {l : List ℤ} (h : ListAt mem start l) :
    readBlock mem start l.length = l := by
  apply List.ext_getElem <;> simp [readBlock]
  intro i hi; exact h i hi

theorem decBits_encBits {k : ℕ} (s : Fin k → ZMod 2) : decBits k (encBits s) = s := by
  funext i; simp [decBits, encBits]

theorem encBits_length {k : ℕ} (s : Fin k → ZMod 2) : (encBits s).length = k := by simp [encBits]

theorem bl_writeBlock {b : ℕ} {mem : ℕ → ℤ} (h : BL b mem) (start : ℕ) (l : List ℤ) (hl : ∀ v ∈ l, v.natAbs < 2 ^ b) :
    BL b (writeBlock mem start l) := by
  intro a; simp only [writeBlock]; split_ifs with h'
  · exact hl _ (by rw [List.getD_eq_getElem _ _ h'.2]; exact List.getElem_mem _)
  · exact h a

/-- A deterministic oracle call as one step with explicit cost. -/
theorem call_step {O : Oracles} {P : Program} (c : Config) (o a len out : ℕ) (res : List ℤ)
    (hpc : P[c.pc]? = some (Instr.call o a len out))
    (hO : O o (readBlock c.mem (c.mem a).toNat (c.mem len).toNat) = PMF.pure res) :
    runSteps O P c 1 = PMF.pure (⟨c.pc + 1,
      Function.update (writeBlock c.mem (c.mem out).toNat res) len (res.length : ℤ),
      c.cost + (readBlock c.mem (c.mem a).toNat (c.mem len).toNat).length + res.length +
        charge c.word (readBlock c.mem (c.mem a).toNat (c.mem len).toNat ++ res), c.word⟩ : Config) := by
  rw [runSteps, runSteps, PMF.pure_bind]
  simp only [step, hpc, hO, PMF.pure_map]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem charge_small (w : ℕ) (l : List ℤ) (hl : ∀ v ∈ l, v.natAbs ≤ 3) : charge w l ≤ 1 + 2 * l.length := by
  have := charge_le w l 2 (by norm_num) (fun v hv => by have := hl v hv; norm_num; omega)
  omega

theorem CostX.mono_extra {c c' : Config} {t x y : ℕ} (h : CostX c c' t x) (hxy : x ≤ y) : CostX c c' t y :=
  ⟨h.1, fun b hb hB => ⟨(h.2 b hb hB).1, by have := (h.2 b hb hB).2; omega⟩⟩

theorem encBits_small {k : ℕ} (x : Fin k → ZMod 2) : ∀ v ∈ encBits x, v.natAbs ≤ 3 := by
  intro v hv
  simp only [encBits, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  rw [Int.natAbs_natCast]; have := ZMod.val_lt (x i); omega

theorem encPauli_small {n : ℕ} (p : PauliString n) : ∀ v ∈ encPauli p, v.natAbs ≤ 3 := by
  intro v hv
  simp only [encPauli] at hv
  rcases List.mem_append.1 hv with h | h
  · rcases List.mem_append.1 h with h' | h'
    · simp only [List.mem_singleton] at h'; subst h'; rw [Int.natAbs_natCast]
      exact Nat.le_of_lt_succ (ZMod.val_lt _)
    · exact encBits_small _ v h'
  · exact encBits_small _ v h

/-- Cost accounting of one deterministic call step writing small values. -/
theorem costX_call (c : Config) (len out : ℕ) (inp res : List ℤ) (hres : ∀ v ∈ res, v.natAbs ≤ 3)
    (hinp : ∀ v ∈ inp, v.natAbs ≤ 3) (hlen : ∀ b, BL b c.mem → (res.length : ℕ) < 2 ^ (b + 1)) :
    CostX c ⟨c.pc + 1, Function.update (writeBlock c.mem out res) len (res.length : ℤ),
      c.cost + inp.length + res.length + charge c.word (inp ++ res), c.word⟩ 1 (3 * (inp.length + res.length) + 1) := by
  refine ⟨rfl, fun b hb hB => ⟨?_, ?_⟩⟩
  · have hB' : BL (b + 1) c.mem := hB.mono (by omega)
    refine (bl_writeBlock hB' out res (fun v hv => ?_)).update len _ ?_
    · have := hres v hv
      have : 4 ≤ 2 ^ (b + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · simpa using hlen b hB
  · have := charge_small c.word (inp ++ res) (fun v hv => by
      rcases List.mem_append.1 hv with h | h; exact hinp v h; exact hres v h)
    simp only [List.length_append] at this
    simp only
    nlinarith

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem encPaulis_length {n k : ℕ} (S : Fin k → PauliString n) : (encPaulis S).length = 1 + k * (2 * n + 1) := by
  simp [encPaulis, List.length_flatten, List.map_ofFn, Function.comp_def, encPauli_length, List.sum_ofFn]; ring

section passes
variable {O : Oracles}

/-- Result value `φ + 7ψ` and mismatch count of one pass. -/
def passD {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (sb rb ab xb : ℕ → ℕ) : ℤ :=
  (pStep Ps (selPre M rb sb m (circPre C e (C.length + 1) (selPre S ab (fun _ => 0) n (0, xb))))).1 +
    7 * (circPre C (eZero n C.length) (C.length + 1) (0, xb)).1

def passF {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (sb rb ab xb : ℕ → ℕ) : ℕ :=
  mism (pStep Ps (selPre M rb sb m (circPre C e (C.length + 1) (selPre S ab (fun _ => 0) n (0, xb))))).2
    (circPre C (eZero n C.length) (C.length + 1) (0, xb)).2 n

set_option maxHeartbeats 2000000 in
theorem passes_spec (mem : ℕ → ℤ)
    (n m IB L pS pM Gmax : ℕ) (C : Circuit n) (e : FaultConfig n C.length)
    (S : Fin n → PauliString n) (M : Fin m → PauliString n) (Ps : PauliString n)
    (sb rb0 ab0 xb0 rb1 ab1 xb1 : ℕ → ℕ)
    (hAD : ∀ L ∈ C, ∀ g ∈ L, gateWF g) (hGmax : ∀ L ∈ C, L.length ≤ Gmax)
    (h1 : mem 1 = 1) (h2 : mem 2 = IB) (h3 : mem 3 = 0) (h4 : mem 4 = 2) (h5 : mem 5 = 3) (h6 : mem 6 = 4)
    (h7 : mem 7 = n) (h8 : mem 8 = ((2 * n + 1 : ℕ) : ℤ)) (h9 : mem 9 = m) (h10 : mem 10 = pS)
    (h11 : mem 11 = pM) (h12 : mem 12 = ((2 * IB : ℕ) : ℤ)) (h13 : mem 13 = ((3 * IB : ℕ) : ℤ))
    (h14 : mem 14 = ((4 * IB : ℕ) : ℤ)) (h15 : mem 15 = ((5 * IB : ℕ) : ℤ))
    (h17 : mem 17 = ((7 * IB : ℕ) : ℤ)) (h18 : mem 18 = ((7 * IB + (C.length + 1) * (2 * n + 1) : ℕ) : ℤ))
    (hIB : 64 ≤ IB) (hL : L ≤ IB) (hn : 2 * n + 1 ≤ IB) (hm : 3 * m + 4 * n ≤ IB)
    (hC : ListAt mem (IB + 1) (encCircuit C)) (hCL : 1 + (encCircuit C).length ≤ L)
    (hS : ListAt mem pS (encPaulis S)) (hSL : IB ≤ pS ∧ pS + 1 + n * (2 * n + 1) ≤ IB + L)
    (hM : ListAt mem pM (encPaulis M)) (hML : IB ≤ pM ∧ pM + 1 + m * (2 * n + 1) ≤ IB + L)
    (hE : ListAt mem (7 * IB) (encFault e))
    (hZ : ∀ i < (C.length + 1) * (2 * n + 1), mem (7 * IB + (C.length + 1) * (2 * n + 1) + i) = 0)
    (hPs : ListAt mem (5 * IB) (encPauli Ps))
    (hsb : ∀ i < m, mem (4 * IB + i) = sb i)
    (hrb0 : ∀ i < m, mem (4 * IB + m + i) = rb0 i) (hab0 : ∀ i < n, mem (4 * IB + m + m + i) = ab0 i)
    (hxb0 : ∀ i < n, mem (4 * IB + m + m + n + i) = xb0 i)
    (hrb1 : ∀ i < m, mem (4 * IB + m + (m + 2 * n) + i) = rb1 i)
    (hab1 : ∀ i < n, mem (4 * IB + m + (m + 2 * n) + m + i) = ab1 i)
    (hxb1 : ∀ i < n, mem (4 * IB + m + (m + 2 * n) + m + n + i) = xb1 i)
    (hsbb : ∀ i < m, sb i ≤ 1) (hrbb0 : ∀ i < m, rb0 i ≤ 1) (habb0 : ∀ i < n, ab0 i ≤ 1)
    (hxbb0 : ∀ i < n, xb0 i ≤ 1) (hrbb1 : ∀ i < m, rb1 i ≤ 1) (habb1 : ∀ i < n, ab1 i ≤ 1)
    (hxbb1 : ∀ i < n, xb1 i ≤ 1) :
    WP O prog 182 mem (fun pc' mem' tt => pc' = 948 ∧
      mem' 44 = 7 * (7 * 0 + passD C e S M Ps sb rb0 ab0 xb0) + passD C e S M Ps sb rb1 ab1 xb1 ∧
      mem' 43 = 0 + (passF C e S M Ps sb rb0 ab0 xb0 : ℤ) + (passF C e S M Ps sb rb1 ab1 xb1 : ℤ) ∧
      (∀ a, (a < 19 ∨ (IB ≤ a ∧ (a < 2 * IB ∨ 2 * IB + n ≤ a) ∧ (a < 3 * IB ∨ 3 * IB + n ≤ a))) → mem' a = mem a) ∧
      tt ≤ 2 * (2 * (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + (n + m) * (30 * n + 60) + 100 * n + 200) + 10) := by
  have hB := prog_midB
  refine wp_const (hB.get 27 rfl) (by norm_num) ?_
  refine wp_const (hB.get 28 rfl) (by norm_num) ?_
  refine wp_add' (hB.get 29 rfl) (x := ((4 * IB : ℕ) : ℤ)) (y := (m : ℤ)) (by simp [Function.update_apply, h14])
    (by simp [Function.update_apply, h9])
    (r := ((4 * IB + m : ℕ) : ℤ)) (by push_cast; ring) ?_
  set m0 := Function.update (Function.update (Function.update mem 44 0) 43 0) 41 ((4 * IB + m : ℕ) : ℤ) with hm0
  have e0 : ∀ a, a ≠ 44 → a ≠ 43 → a ≠ 41 → m0 a = mem a := by
    intro a h44 h43 h41; simp [hm0, Function.update_apply, h44, h43, h41]
  have r0 : ∀ a, a < 19 → m0 a = mem a := fun a ha => e0 a (by omega) (by omega) (by omega)
  have big0 : ∀ a, IB ≤ a → m0 a = mem a := fun a ha => e0 a (by omega) (by omega) (by omega)
  refine (passCode_spec prog_pass0 m0 n m IB L pS pM (4 * IB + m) Gmax C e S M Ps sb rb0 ab0 xb0 0 0 hAD hGmax
    ((r0 1 (by omega)).trans h1) ((r0 2 (by omega)).trans h2) ((r0 3 (by omega)).trans h3)
    ((r0 4 (by omega)).trans h4) ((r0 5 (by omega)).trans h5) ((r0 6 (by omega)).trans h6)
    ((r0 7 (by omega)).trans h7) ((r0 8 (by omega)).trans h8) ((r0 9 (by omega)).trans h9)
    ((r0 10 (by omega)).trans h10) ((r0 11 (by omega)).trans h11) ((r0 12 (by omega)).trans h12)
    ((r0 13 (by omega)).trans h13) ((r0 14 (by omega)).trans h14) ((r0 15 (by omega)).trans h15)
    ((r0 17 (by omega)).trans h17) ((r0 18 (by omega)).trans h18)
    (by simp [hm0]) (by simp [hm0, Function.update_apply]) (by simp [hm0, Function.update_apply])
    hIB hL hn hm (ListAt.frame hC (fun j _ => big0 _ (by omega))) hCL
    (ListAt.frame hS (fun j _ => big0 _ (by omega))) hSL (ListAt.frame hM (fun j _ => big0 _ (by omega))) hML
    (ListAt.frame hE (fun j _ => big0 _ (by omega))) (fun i hi => by rw [big0 _ (by omega), hZ i hi])
    (ListAt.frame hPs (fun j _ => big0 _ (by omega))) ⟨by omega, by omega⟩
    (fun i hi => by rw [big0 _ (by omega), hsb i hi]) (fun i hi => by rw [big0 _ (by omega), hrb0 i hi])
    (fun i hi => by rw [big0 _ (by omega), hab0 i hi]) (fun i hi => by rw [big0 _ (by omega), hxb0 i hi])
    hsbb hrbb0 habb0 hxbb0).bind ?_
  rintro pc1 m1 t1 ⟨rfl, m1_44, m1_43, m1fr, ht1⟩
  have k1 : ∀ a, (a < 19 ∨ (IB ≤ a ∧ (a < 2 * IB ∨ 2 * IB + n ≤ a) ∧ (a < 3 * IB ∨ 3 * IB + n ≤ a))) →
      m1 a = mem a := fun a ha => by
    rw [m1fr a (by unfold Keep; omega)]
    rcases ha with ha | ⟨ha1, -, -⟩
    · exact r0 a ha
    · exact big0 a ha1
  have g41 : m1 41 = ((4 * IB + m : ℕ) : ℤ) := by rw [m1fr 41 (by unfold Keep; omega)]; simp [hm0]
  have hC' := prog_midC
  refine wp_add' (hC'.get 0 rfl) g41 ((k1 9 (by omega)).trans h9) (r := ((4 * IB + m + m : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hC'.get 1 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, (k1 7 (by omega)).trans h7])
    (r := ((4 * IB + m + m + n : ℕ) : ℤ)) (by push_cast; ring) ?_
  refine wp_add' (hC'.get 2 rfl) (y := (n : ℤ)) upd_eq (by simp [Function.update_apply, (k1 7 (by omega)).trans h7])
    (r := ((4 * IB + m + (m + 2 * n) : ℕ) : ℤ)) (by push_cast; ring) ?_
  set m2 := Function.update (Function.update (Function.update m1 41 ((4 * IB + m + m : ℕ) : ℤ)) 41
    ((4 * IB + m + m + n : ℕ) : ℤ)) 41 ((4 * IB + m + (m + 2 * n) : ℕ) : ℤ) with hm2
  have e2 : ∀ a, a ≠ 41 → m2 a = m1 a := by intro a h41; simp [hm2, Function.update_apply, h41]
  have r2 : ∀ a, a < 19 → m2 a = mem a := fun a ha => (e2 a (by omega)).trans (k1 a (by omega))
  have big2 : ∀ a, IB ≤ a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → (a < 3 * IB ∨ 3 * IB + n ≤ a) → m2 a = mem a :=
    fun a ha h2 h3 => (e2 a (by omega)).trans (k1 a (Or.inr ⟨ha, h2, h3⟩))
  refine (passCode_spec prog_pass1 m2 n m IB L pS pM (4 * IB + m + (m + 2 * n)) Gmax C e S M Ps sb rb1 ab1 xb1
    (7 * (7 * 0 + passD C e S M Ps sb rb0 ab0 xb0) - 7 * (7 * 0 + passD C e S M Ps sb rb0 ab0 xb0) + (0 + (passF C e S M Ps sb rb0 ab0 xb0 : ℤ)))
    (7 * 0 + passD C e S M Ps sb rb0 ab0 xb0) hAD hGmax
    ((r2 1 (by omega)).trans h1) ((r2 2 (by omega)).trans h2) ((r2 3 (by omega)).trans h3)
    ((r2 4 (by omega)).trans h4) ((r2 5 (by omega)).trans h5) ((r2 6 (by omega)).trans h6)
    ((r2 7 (by omega)).trans h7) ((r2 8 (by omega)).trans h8) ((r2 9 (by omega)).trans h9)
    ((r2 10 (by omega)).trans h10) ((r2 11 (by omega)).trans h11) ((r2 12 (by omega)).trans h12)
    ((r2 13 (by omega)).trans h13) ((r2 14 (by omega)).trans h14) ((r2 15 (by omega)).trans h15)
    ((r2 17 (by omega)).trans h17) ((r2 18 (by omega)).trans h18)
    (by simp [hm2]) (by rw [e2 43 (by decide), m1_43]; simp [hm0, passF]) (by rw [e2 44 (by decide), m1_44]; simp [hm0, passD])
    hIB hL hn hm (ListAt.frame hC (fun j _ => big2 _ (by omega) (by omega) (by omega))) hCL
    (ListAt.frame hS (fun j hj => by rw [encPaulis_length] at hj; exact big2 _ (by omega) (by omega) (by omega))) hSL
    (ListAt.frame hM (fun j hj => by rw [encPaulis_length] at hj; exact big2 _ (by omega) (by omega) (by omega))) hML
    (ListAt.frame hE (fun j hj => by rw [encFault_length] at hj; exact big2 _ (by omega) (by omega) (by omega)))
    (fun i hi => by rw [big2 _ (by omega) (by omega) (by omega), hZ i hi])
    (ListAt.frame hPs (fun j hj => by
      rw [encPauli_length] at hj
      exact big2 _ (by omega) (by omega) (by omega))) ⟨by omega, by omega⟩
    (fun i hi => by rw [big2 _ (by omega) (by omega) (by omega), hsb i hi])
    (fun i hi => by rw [big2 _ (by omega) (by omega) (by omega), hrb1 i hi])
    (fun i hi => by rw [big2 _ (by omega) (by omega) (by omega), hab1 i hi])
    (fun i hi => by rw [big2 _ (by omega) (by omega) (by omega), hxb1 i hi])
    hsbb hrbb1 habb1 hxbb1).mono ?_
  rintro pc' m' t' ⟨rfl, m'44, m'43, m'fr, ht'⟩
  refine ⟨rfl, by rw [m'44]; simp only [passD]; ring, by rw [m'43]; simp [passF], fun a ha => ?_, by omega⟩
  rw [m'fr a (by unfold Keep; omega)]
  rcases ha with ha | ⟨ha1, ha2, ha3⟩
  · exact r2 a ha
  · exact big2 a ha1 ha2 ha3

end passes

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem zcnt_le (z v : ℕ → ℕ) (j : ℕ) : zcnt z v j ≤ j := by
  unfold zcnt
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem pStep_le {n : ℕ} (p : PauliString n) (st : ℤ × (ℕ → ℕ)) : (pStep p st).1 ≤ st.1 + 6 + 4 * n := by
  simp only [pStep]
  have h1 := ZMod.val_lt p.phase
  have h2 := zcnt_le (bitN p.z) st.2 n
  omega

theorem gPh_le {n : ℕ} (g : Gate n) (v : ℕ → ℕ) : gPh g v ≤ 4 := by
  cases g with
  | X i => simp [gPh]
  | CNOT c t => simp [gPh]
  | Diag q a => simp only [gPh, diagPh]; split_ifs <;> omega

theorem layStep_le {n : ℕ} (L : Layer n) : ∀ st : ℤ × (ℕ → ℕ), (layStep L st).1 ≤ st.1 + 4 * L.length := by
  induction L with
  | nil => intro st; simp [layStep]
  | cons g L ih =>
    intro st
    have h1 : (gStep g st).1 ≤ st.1 + 4 := by simp only [gStep]; have := gPh_le g st.2; omega
    have := ih (gStep g st)
    simp only [layStep, List.foldl_cons] at this ⊢
    simp only [List.length_cons]
    omega

theorem circPre_le {n : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (Gmax : ℕ)
    (hG : ∀ L ∈ C, L.length ≤ Gmax) (st : ℤ × (ℕ → ℕ)) :
    ∀ j : ℕ, (circPre C e j st).1 ≤ st.1 + (j : ℤ) * (4 * (Gmax : ℤ) + 6 + 4 * (n : ℤ)) := by
  intro j
  induction j with
  | zero => simp [circPre]
  | succ j ih =>
    rw [circPre_succ, circStep]
    have hl : (layerAt C (j - 1)).length ≤ Gmax := by
      unfold layerAt
      by_cases h : j - 1 < C.length
      · rw [List.getD_eq_getElem _ _ h]; exact hG _ (List.getElem_mem _)
      · rw [List.getD_eq_default _ _ (by omega)]; simp
    have h1 := pStep_le (eAt e j) (if j = 0 then circPre C e j st else layStep (layerAt C (j - 1)) (circPre C e j st))
    have h2 : (if j = 0 then circPre C e j st else layStep (layerAt C (j - 1)) (circPre C e j st)).1 ≤
        (circPre C e j st).1 + 4 * (Gmax : ℤ) := by
      split_ifs
      · omega
      · have := layStep_le (layerAt C (j - 1)) (circPre C e j st); omega
    push_cast
    linarith

theorem selPre_le {n k : ℕ} (Q : Fin k → PauliString n) (rb sb : ℕ → ℕ) (st : ℤ × (ℕ → ℕ)) :
    ∀ j : ℕ, (selPre Q rb sb j st).1 ≤ st.1 + (j : ℤ) * (10 + 4 * (n : ℤ)) := by
  intro j
  induction j with
  | zero => simp [selPre]
  | succ j ih =>
    rw [selPre_succ, selStep]
    have h1 := pStep_le (qAt Q j) (selPre Q rb sb j st)
    push_cast
    split_ifs <;> linarith

/-- Polynomial bound for the phase register. -/
def phX (n m T Gmax : ℕ) : ℕ := (n + m + 1) * (10 + 4 * n) + (T + 1) * (4 * Gmax + 6 + 4 * n)

theorem passD_le {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (sb rb ab xb : ℕ → ℕ) (Gmax : ℕ)
    (hG : ∀ L ∈ C, L.length ≤ Gmax) :
    passD C e S M Ps sb rb ab xb ≤ 8 * (phX n m C.length Gmax : ℤ) := by
  unfold passD phX
  have h1 := selPre_le S ab (fun _ => 0) (0, xb) n
  have h2 := circPre_le C e Gmax hG (selPre S ab (fun _ => 0) n (0, xb)) (C.length + 1)
  have h3 := selPre_le M rb sb (circPre C e (C.length + 1) (selPre S ab (fun _ => 0) n (0, xb))) m
  have h4 := pStep_le Ps (selPre M rb sb m (circPre C e (C.length + 1) (selPre S ab (fun _ => 0) n (0, xb))))
  have h5 := circPre_le C (eZero n C.length) Gmax hG (0, xb) (C.length + 1)
  simp only at h1 h5
  push_cast at h2 h5 ⊢
  have hn : (0 : ℤ) ≤ n := by positivity
  have hm : (0 : ℤ) ≤ m := by positivity
  have hT : (0 : ℤ) ≤ C.length := by positivity
  have hG' : (0 : ℤ) ≤ Gmax := by positivity
  nlinarith

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-- Result of the deterministic tail of the program, as a function of the random data. -/
theorem passD_nonneg {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (sb rb ab xb : ℕ → ℕ) : 0 ≤ passD C e S M Ps sb rb ab xb := by
  unfold passD
  have h1 := selPre_mono S ab (fun _ => 0) (0, xb) n
  have h2 := circPre_mono C e (selPre S ab (fun _ => 0) n (0, xb)) (C.length + 1)
  have h3 := selPre_mono M rb sb (circPre C e (C.length + 1) (selPre S ab (fun _ => 0) n (0, xb))) m
  have h4 := pStep_mono Ps (selPre M rb sb m (circPre C e (C.length + 1) (selPre S ab (fun _ => 0) n (0, xb))))
  have h5 := circPre_mono C (eZero n C.length) (0, xb) (C.length + 1)
  simp only at h1 h5
  linarith

/-- Step bound of the deterministic tail. -/
def tailBound (n m T Gmax : ℕ) : ℕ :=
  4 + (2 * (2 * (T + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + (n + m) * (30 * n + 60) + 100 * n + 200) + 10) +
    (3 * (8 * phX n m T Gmax) + 30)

def tailOut {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (accb : Bool)
    (s r0 r1 : Fin m → ZMod 2) (a0 x0 a1 x1 : Fin n → ZMod 2) : List ℤ :=
  outList ((7 * (7 * 0 + passD C e S M Ps (bitN s) (bitN r0) (bitN a0) (bitN x0)) +
      passD C e S M Ps (bitN s) (bitN r1) (bitN a1) (bitN x1)).toNat % 8)
    (accb ∧ passF C e S M Ps (bitN s) (bitN r0) (bitN a0) (bitN x0) +
      passF C e S M Ps (bitN s) (bitN r1) (bitN a1) (bitN x1) = 0) (m + 2 * n)

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

set_option maxHeartbeats 4000000 in
theorem tail_run {n m : ℕ} (C : Circuit n) (p : PMF (FaultConfig n C.length)) (e : FaultConfig n C.length)
    (S : Fin n → PauliString n) (M : Fin m → PauliString n)
    (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool)
    (s r0 r1 : Fin m → ZMod 2) (a0 x0 a1 x1 : Fin n → ZMod 2)
    (IB L pS pM Gmax : ℕ) (c : Config)
    (hAD : ∀ L ∈ C, ∀ g ∈ L, gateWF g) (hGmax : ∀ L ∈ C, L.length ≤ Gmax)
    (hpc : c.pc = 178)
    (h1 : c.mem 1 = 1) (h2 : c.mem 2 = IB) (h3 : c.mem 3 = 0) (h4 : c.mem 4 = 2) (h5 : c.mem 5 = 3)
    (h6 : c.mem 6 = 4) (h7 : c.mem 7 = n) (h8 : c.mem 8 = ((2 * n + 1 : ℕ) : ℤ)) (h9 : c.mem 9 = m)
    (h10 : c.mem 10 = pS) (h11 : c.mem 11 = pM) (h12 : c.mem 12 = ((2 * IB : ℕ) : ℤ))
    (h13 : c.mem 13 = ((3 * IB : ℕ) : ℤ)) (h14 : c.mem 14 = ((4 * IB : ℕ) : ℤ)) (h15 : c.mem 15 = ((5 * IB : ℕ) : ℤ))
    (h16 : c.mem 16 = ((6 * IB : ℕ) : ℤ)) (h17 : c.mem 17 = ((7 * IB : ℕ) : ℤ))
    (h18 : c.mem 18 = ((7 * IB + (C.length + 1) * (2 * n + 1) : ℕ) : ℤ))
    (hIB : 64 ≤ IB) (hL : L ≤ IB) (hn : 2 * n + 1 ≤ IB) (hm : 3 * m + 4 * n ≤ IB)
    (hC : ListAt c.mem (IB + 1) (encCircuit C)) (hCL : 1 + (encCircuit C).length ≤ L)
    (hS : ListAt c.mem pS (encPaulis S)) (hSL : IB ≤ pS ∧ pS + 1 + n * (2 * n + 1) ≤ IB + L)
    (hM : ListAt c.mem pM (encPaulis M)) (hML : IB ≤ pM ∧ pM + 1 + m * (2 * n + 1) ≤ IB + L)
    (hE : ListAt c.mem (7 * IB) (encFault e))
    (hZ : ∀ i < (C.length + 1) * (2 * n + 1), c.mem (7 * IB + (C.length + 1) * (2 * n + 1) + i) = 0)
    (hsb : ∀ i < m, c.mem (4 * IB + i) = bitN s i)
    (hrb0 : ∀ i < m, c.mem (4 * IB + m + i) = bitN r0 i) (hab0 : ∀ i < n, c.mem (4 * IB + m + m + i) = bitN a0 i)
    (hxb0 : ∀ i < n, c.mem (4 * IB + m + m + n + i) = bitN x0 i)
    (hrb1 : ∀ i < m, c.mem (4 * IB + m + (m + 2 * n) + i) = bitN r1 i)
    (hab1 : ∀ i < n, c.mem (4 * IB + m + (m + 2 * n) + m + i) = bitN a1 i)
    (hxb1 : ∀ i < n, c.mem (4 * IB + m + (m + 2 * n) + m + n + i) = bitN x1 i) :
    ∃ c' t, runSteps (fidOracles p dec acc) prog c t = PMF.pure c' ∧ IsHalted prog c' ∧
      output c' = tailOut C e S M (dec s) (acc s) s r0 r1 a0 x0 a1 x1 ∧
      CostX c c' t (2 * (m + 2 * n + 2) + 2 * (m + 2 * n + 2) * (2 + 0)) ∧ t ≤ tailBound n m C.length Gmax := by
  set O := fidOracles p dec acc with hO
  have hB := prog_midB
  -- step 178
  have w1 : WP O prog c.pc c.mem (fun pc' mem' t => pc' = 179 ∧ mem' = Function.update c.mem 46 (m : ℤ) ∧ t = 1) := by
    rw [hpc]
    exact wp_add' (hB.get 23 rfl) h9 h3 (by simp) (WP.done ⟨rfl, rfl, rfl⟩)
  obtain ⟨c1, hr1, hc1pc, hc1mem⟩ := run_of_wp_step w1
  -- call 1
  have hsl : ListAt c.mem (4 * IB) (encBits s) := by
    intro j hj
    rw [encBits_length] at hj
    rw [hsb j hj]; simp [encBits, bitN, hj]
  have hread : ∀ mm : ℕ → ℤ, (∀ i < m, mm (4 * IB + i) = c.mem (4 * IB + i)) → mm 14 = ((4 * IB : ℕ) : ℤ) →
      mm 46 = (m : ℤ) → readBlock mm (mm 14).toNat (mm 46).toNat = encBits s := by
    intro mm hmm h14' h46'
    rw [h14', h46', Int.toNat_natCast, Int.toNat_natCast]
    have key := readBlock_of_listAt (ListAt.frame (mem' := mm) hsl (fun j hj => hmm j (by rwa [encBits_length] at hj)))
    rw [encBits_length] at key
    exact key
  have hc1_14 : c1.mem 14 = ((4 * IB : ℕ) : ℤ) := by rw [hc1mem]; simp [Function.update_apply, h14]
  have hc1_46 : c1.mem 46 = (m : ℤ) := by rw [hc1mem]; simp
  have hc1_15 : c1.mem 15 = ((5 * IB : ℕ) : ℤ) := by rw [hc1mem]; simp [Function.update_apply, h15]
  have hrd1 := hread c1.mem (fun i hi => by rw [hc1mem]; simp [Function.update_apply, show 4 * IB + i ≠ 46 by omega])
    hc1_14 hc1_46
  have hO1 : O 1 (readBlock c1.mem (c1.mem 14).toNat (c1.mem 46).toNat) = PMF.pure (encPauli (dec s)) := by
    rw [hrd1, hO]; simp [fidOracles, decBits_encBits]
  have hcall1 := call_step (O := O) (P := prog) c1 1 14 46 15 (encPauli (dec s)) (by rw [hc1pc]; exact hB.get 24 rfl) hO1
  set c2 : Config := ⟨c1.pc + 1, Function.update (writeBlock c1.mem (c1.mem 15).toNat (encPauli (dec s))) 46
      ((encPauli (dec s)).length : ℤ),
      c1.cost + (readBlock c1.mem (c1.mem 14).toNat (c1.mem 46).toNat).length + (encPauli (dec s)).length +
        charge c1.word (readBlock c1.mem (c1.mem 14).toNat (c1.mem 46).toNat ++ encPauli (dec s)), c1.word⟩ with hc2
  have hPlen : (encPauli (dec s)).length = 2 * n + 1 := encPauli_length _
  have hc2fr : ∀ a, a ≠ 46 → (a < 5 * IB ∨ 5 * IB + (2 * n + 1) ≤ a) → c2.mem a = c.mem a := by
    intro a h46 ha
    simp only [hc2, Function.update_apply, h46, if_false]
    rw [hc1_15, Int.toNat_natCast, writeBlock_frame _ _ _ _ (by rw [hPlen]; omega), hc1mem]
    simp [Function.update_apply, h46]
  have hc2P : ListAt c2.mem (5 * IB) (encPauli (dec s)) := by
    intro j hj
    have := writeBlock_listAt c1.mem (5 * IB) (encPauli (dec s)) j hj
    simp only [hc2, hc1_15, Int.toNat_natCast]
    rw [Function.update_apply, if_neg (by omega), this]
  -- step 180
  have w3 : WP O prog c2.pc c2.mem (fun pc' mem' t => pc' = 181 ∧ mem' = Function.update c2.mem 46 (m : ℤ) ∧ t = 1) := by
    rw [show c2.pc = 180 by simp [hc2, hc1pc]]
    exact wp_add' (hB.get 25 rfl) ((hc2fr 9 (by decide) (by omega)).trans h9) ((hc2fr 3 (by decide) (by omega)).trans h3)
      (by simp) (WP.done ⟨rfl, rfl, rfl⟩)
  obtain ⟨c3, hr3, hc3pc, hc3mem⟩ := run_of_wp_step w3
  have hc3_14 : c3.mem 14 = ((4 * IB : ℕ) : ℤ) := by
    rw [hc3mem]; simp [Function.update_apply, (hc2fr 14 (by decide) (by omega)).trans h14]
  have hc3_16 : c3.mem 16 = ((6 * IB : ℕ) : ℤ) := by
    rw [hc3mem]; simp [Function.update_apply, (hc2fr 16 (by decide) (by omega)).trans h16]
  have hrd3 := hread c3.mem (fun i hi => by
      rw [hc3mem]; simp only [Function.update_apply, show 4 * IB + i ≠ 46 by omega, if_false]
      exact hc2fr _ (by omega) (by omega)) hc3_14 (by rw [hc3mem]; simp)
  have hO3 : O 2 (readBlock c3.mem (c3.mem 14).toNat (c3.mem 46).toNat) = PMF.pure [if acc s then 1 else 0] := by
    rw [hrd3, hO]; simp [fidOracles, decBits_encBits]
  have hcall3 := call_step (O := O) (P := prog) c3 2 14 46 16 [if acc s then 1 else 0]
    (by rw [hc3pc]; exact hB.get 26 rfl) hO3
  set c4 : Config := ⟨c3.pc + 1, Function.update (writeBlock c3.mem (c3.mem 16).toNat [if acc s then 1 else 0]) 46
      (([if acc s then (1 : ℤ) else 0]).length : ℤ),
      c3.cost + (readBlock c3.mem (c3.mem 14).toNat (c3.mem 46).toNat).length + ([if acc s then (1 : ℤ) else 0]).length +
        charge c3.word (readBlock c3.mem (c3.mem 14).toNat (c3.mem 46).toNat ++ [if acc s then 1 else 0]), c3.word⟩
    with hc4
  have hc4fr : ∀ a, a ≠ 46 → (a < 5 * IB ∨ 5 * IB + (2 * n + 1) ≤ a) → (a < 6 * IB ∨ 6 * IB + 1 ≤ a) →
      c4.mem a = c.mem a := by
    intro a h46 ha ha'
    simp only [hc4, Function.update_apply, h46, if_false]
    rw [hc3_16, Int.toNat_natCast, writeBlock_frame _ _ _ _ (by simp; omega), hc3mem]
    simp only [Function.update_apply, h46, if_false]
    exact hc2fr a h46 ha
  have hc4P : ListAt c4.mem (5 * IB) (encPauli (dec s)) := by
    intro j hj
    rw [hPlen] at hj
    simp only [hc4, Function.update_apply, show 5 * IB + j ≠ 46 by omega, if_false]
    rw [hc3_16, Int.toNat_natCast, writeBlock_frame _ _ _ _ (by simp; omega), hc3mem]
    simp only [Function.update_apply, show 5 * IB + j ≠ 46 by omega, if_false]
    exact hc2P j (by rw [hPlen]; exact hj)
  have hc4A : c4.mem (6 * IB) = ((if acc s then 1 else 0 : ℕ) : ℤ) := by
    simp only [hc4, Function.update_apply, show 6 * IB ≠ 46 by omega, if_false]
    rw [hc3_16, Int.toNat_natCast]
    have := writeBlock_listAt c3.mem (6 * IB) [if acc s then (1 : ℤ) else 0] 0 (by simp)
    simp only [add_zero] at this
    rw [this]; split_ifs <;> simp
  have hD0 := passD_nonneg C e S M (dec s) (bitN s) (bitN r0) (bitN a0) (bitN x0)
  have hD1 := passD_nonneg C e S M (dec s) (bitN s) (bitN r1) (bitN a1) (bitN x1)
  set TPz := 7 * (7 * 0 + passD C e S M (dec s) (bitN s) (bitN r0) (bitN a0) (bitN x0)) +
    passD C e S M (dec s) (bitN s) (bitN r1) (bitN a1) (bitN x1) with hTPz
  have hTP0 : (TPz.toNat : ℤ) = TPz := Int.toNat_of_nonneg (by omega)
  have kf : ∀ a, (a < 19 ∨ (IB ≤ a ∧ (a < 2 * IB ∨ 2 * IB + n ≤ a) ∧ (a < 3 * IB ∨ 3 * IB + n ≤ a))) → a ≠ 46 →
      (a < 5 * IB ∨ 5 * IB + (2 * n + 1) ≤ a) → (a < 6 * IB ∨ 6 * IB + 1 ≤ a) → c4.mem a = c.mem a :=
    fun a _ h46 h5 h6 => hc4fr a h46 h5 h6
  have r4 : ∀ a, a < 19 → c4.mem a = c.mem a := fun a ha => hc4fr a (by omega) (by omega) (by omega)
  have b4 : ∀ a, IB ≤ a → (a < 5 * IB ∨ 6 * IB + 1 ≤ a) → c4.mem a = c.mem a := fun a ha h =>
    hc4fr a (by omega) (by omega) (by omega)
  have wtail : WP O prog 182 c4.mem (fun pc' mem' t => pc' = 973 ∧ mem' 0 = 5 ∧
      readBlock mem' 1 5 = outList (TPz.toNat % 8) ((if acc s then 1 else 0) = 1 ∧
        (passF C e S M (dec s) (bitN s) (bitN r0) (bitN a0) (bitN x0) +
         passF C e S M (dec s) (bitN s) (bitN r1) (bitN a1) (bitN x1)) = 0) (m + 2 * n) ∧
      t ≤ (2 * (2 * (C.length + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + (n + m) * (30 * n + 60) + 100 * n + 200) + 10)
        + (3 * (TPz.toNat / 8) + 30)) := by
    refine (passes_spec (O := O) c4.mem n m IB L pS pM Gmax C e S M (dec s) (bitN s) (bitN r0) (bitN a0) (bitN x0)
      (bitN r1) (bitN a1) (bitN x1) hAD hGmax
      ((r4 1 (by omega)).trans h1) ((r4 2 (by omega)).trans h2) ((r4 3 (by omega)).trans h3)
      ((r4 4 (by omega)).trans h4) ((r4 5 (by omega)).trans h5) ((r4 6 (by omega)).trans h6)
      ((r4 7 (by omega)).trans h7) ((r4 8 (by omega)).trans h8) ((r4 9 (by omega)).trans h9)
      ((r4 10 (by omega)).trans h10) ((r4 11 (by omega)).trans h11) ((r4 12 (by omega)).trans h12)
      ((r4 13 (by omega)).trans h13) ((r4 14 (by omega)).trans h14) ((r4 15 (by omega)).trans h15)
      ((r4 17 (by omega)).trans h17) ((r4 18 (by omega)).trans h18) hIB hL hn hm
      (ListAt.frame hC (fun j hj => b4 _ (by omega) (by omega))) hCL
      (ListAt.frame hS (fun j hj => by rw [encPaulis_length] at hj; exact b4 _ (by omega) (by omega))) hSL
      (ListAt.frame hM (fun j hj => by rw [encPaulis_length] at hj; exact b4 _ (by omega) (by omega))) hML
      (ListAt.frame hE (fun j hj => by rw [encFault_length] at hj; exact b4 _ (by omega) (by omega)))
      (fun i hi => by rw [b4 _ (by omega) (by omega), hZ i hi]) hc4P
      (fun i hi => by rw [b4 _ (by omega) (by omega), hsb i hi])
      (fun i hi => by rw [b4 _ (by omega) (by omega), hrb0 i hi]) (fun i hi => by rw [b4 _ (by omega) (by omega), hab0 i hi])
      (fun i hi => by rw [b4 _ (by omega) (by omega), hxb0 i hi]) (fun i hi => by rw [b4 _ (by omega) (by omega), hrb1 i hi])
      (fun i hi => by rw [b4 _ (by omega) (by omega), hab1 i hi]) (fun i hi => by rw [b4 _ (by omega) (by omega), hxb1 i hi])
      (fun i _ => bitN_le _ _) (fun i _ => bitN_le _ _) (fun i _ => bitN_le _ _) (fun i _ => bitN_le _ _)
      (fun i _ => bitN_le _ _) (fun i _ => bitN_le _ _) (fun i _ => bitN_le _ _)).bind ?_
    rintro pc5 m5 t5 ⟨rfl, m5_44, m5_43, m5fr, ht5⟩
    have r5 : ∀ a, a < 19 → m5 a = c.mem a := fun a ha => (m5fr a (Or.inl ha)).trans (r4 a ha)
    refine (out_spec (O := O) m5 TPz.toNat (passF C e S M (dec s) (bitN s) (bitN r0) (bitN a0) (bitN x0) +
        passF C e S M (dec s) (bitN s) (bitN r1) (bitN a1) (bitN x1)) (if acc s then 1 else 0) n m (6 * IB)
      (by split_ifs <;> simp) ((r5 1 (by omega)).trans h1) ((r5 3 (by omega)).trans h3) ((r5 6 (by omega)).trans h6)
      ((r5 7 (by omega)).trans h7) ((r5 9 (by omega)).trans h9) ((r5 16 (by omega)).trans h16)
      (by rw [m5_43]; push_cast; ring) (by rw [m5_44, hTP0]) (by rw [m5fr _ (Or.inr ⟨by omega, by omega, by omega⟩), hc4A])
      (by omega)).mono ?_
    rintro pc6 m6 t6 ⟨rfl, h0, hrb, ht6⟩
    exact ⟨rfl, h0, hrb, by omega⟩
  obtain ⟨c5, t5, hr5, hc5pc, hc5_0, hc5out, ht5⟩ := wtail c4.cost c4.word
  have hc4pc : c4.pc = 182 := by simp [hc4, hc3pc]
  have hTPb : TPz ≤ 64 * (phX n m C.length Gmax : ℤ) := by
    have := passD_le C e S M (dec s) (bitN s) (bitN r0) (bitN a0) (bitN x0) Gmax hGmax
    have := passD_le C e S M (dec s) (bitN s) (bitN r1) (bitN a1) (bitN x1) Gmax hGmax
    rw [hTPz]; linarith
  have hTPn : TPz.toNat / 8 ≤ 8 * phX n m C.length Gmax := by
    have : (TPz.toNat : ℤ) ≤ 64 * (phX n m C.length Gmax : ℤ) := by rw [hTP0]; exact hTPb
    omega
  refine ⟨c5, 1 + (1 + (1 + (1 + t5))), ?_, ?_, ?_, ?_, ?_⟩
  · rw [runSteps_add, hr1.1, PMF.pure_bind, runSteps_add, hcall1, PMF.pure_bind, runSteps_add, hr3.1, PMF.pure_bind,
      runSteps_add, hcall3, PMF.pure_bind]
    have e4 : (⟨182, c4.mem, c4.cost, c4.word⟩ : Config) = c4 := by rw [← hc4pc]
    have := hr5.1
    rw [e4] at this
    exact this
  · right; rw [hc5pc]; exact prog_out.get 25 rfl
  · simp only [output, hc5_0]
    rw [show ((5 : ℤ)).toNat = 5 from rfl, hc5out, tailOut]
    congr 1
    cases acc s <;> simp
  · have x1 := CostX.of_ok hr1.costOK
    have x2 : CostX c1 c2 1 (3 * (m + (2 * n + 1)) + 1) := by
      refine (costX_call c1 46 (c1.mem 15).toNat (readBlock c1.mem (c1.mem 14).toNat (c1.mem 46).toNat)
        (encPauli (dec s)) (encPauli_small _) (by rw [hrd1]; exact encBits_small s) (fun b hB => ?_)).mono_extra ?_
      · have h7' : c1.mem 7 = n := by rw [hc1mem]; simp [Function.update_apply, h7]
        have := hB 7; rw [h7'] at this; simp at this
        rw [hPlen, pow_succ]; omega
      · rw [hrd1, encBits_length, hPlen]
    have x3 := CostX.of_ok hr3.costOK
    have x4 : CostX c3 c4 1 (3 * (m + 1) + 1) := by
      refine (costX_call c3 46 (c3.mem 16).toNat (readBlock c3.mem (c3.mem 14).toNat (c3.mem 46).toNat)
        [if acc s then 1 else 0] (fun v hv => ?_) (by rw [hrd3]; exact encBits_small s) (fun b hB => ?_)).mono_extra ?_
      · simp only [List.mem_singleton] at hv; subst hv; split_ifs <;> simp
      · first | simp | (simp; exact Nat.one_lt_two_pow (by omega))
      · rw [hrd3, encBits_length]; simp
    have x5 := CostX.of_ok hr5.costOK
    have := ((((x1.trans x2).trans x3).trans x4).trans x5)
    refine ⟨this.1, fun b hb hB => ?_⟩
    obtain ⟨hbl, hcost⟩ := this.2 b hb hB
    refine ⟨by rwa [show 1 + (1 + (1 + (1 + t5))) = 1 + 1 + 1 + 1 + t5 by ring], ?_⟩
    have : 1 + 1 + 1 + 1 + t5 = 1 + (1 + (1 + (1 + t5))) := by ring
    rw [this] at hcost
    omega
  · unfold tailBound; omega

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem zeta_zpow_congr (a b : ℤ) (h : a ≡ b [ZMOD 8]) : zeta8 ^ a = zeta8 ^ b := by
  obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 h.symm)
  have : a = b + 8 * k := by omega
  rw [this, zpow_add₀ zeta8_ne, _root_.zpow_mul, show ((8 : ℤ)) = ((8 : ℕ) : ℤ) from rfl, zpow_natCast, zeta8_eight]
  simp

theorem noisyRes_bits {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (s r : Fin m → ZMod 2) (a x : Fin n → ZMod 2) :
    ∀ i < n, (noisyRes C e S M Ps s r a x).2 i ≤ 1 := by
  intro i _; simp only [noisyRes, pStep]; omega

theorem idealRes_bits {n : ℕ} (C : Circuit n) (x : Fin n → ZMod 2) : ∀ i < n, (idealRes C x).2 i ≤ 1 :=
  circPre_bits C _ _ (fun l _ => bitN_le x l) _

theorem passD_eq {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (s r : Fin m → ZMod 2) (a x : Fin n → ZMod 2) :
    passD C e S M Ps (bitN s) (bitN r) (bitN a) (bitN x) =
      (noisyRes C e S M Ps s r a x).1 + 7 * (idealRes C x).1 := by
  simp [passD, noisyRes, idealRes, bitN_zero]

theorem passF_eq {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (s r : Fin m → ZMod 2) (a x : Fin n → ZMod 2) :
    passF C e S M Ps (bitN s) (bitN r) (bitN a) (bitN x) =
      mism (noisyRes C e S M Ps s r a x).2 (idealRes C x).2 n := by
  simp [passF, noisyRes, idealRes, bitN_zero]

theorem decValue_tailOut {n m : ℕ} (C : Circuit n) (e : FaultConfig n C.length) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) (Ps : PauliString n) (accb : Bool)
    (s r0 r1 : Fin m → ZMod 2) (a0 x0 a1 x1 : Fin n → ZMod 2) :
    decValue (tailOut C e S M Ps accb s r0 r1 a0 x0 a1 x1) =
      (if accb then star (amp C e S M Ps s r0 a0 x0) * amp C e S M Ps s r1 a1 x1 else 0) *
        (2 : ℂ) ^ ((m + 2 * n : ℕ) : ℤ) := by
  unfold tailOut
  rw [decValue_outList _ (Nat.mod_lt _ (by norm_num))]
  congr 1
  rw [passD_eq, passD_eq, passF_eq, passF_eq]
  have hm0 := mism_zero_iff _ _ (noisyRes_bits C e S M Ps s r0 a0 x0) (idealRes_bits C x0)
  have hm1 := mism_zero_iff _ _ (noisyRes_bits C e S M Ps s r1 a1 x1) (idealRes_bits C x1)
  have hn0 := passD_nonneg C e S M Ps (bitN s) (bitN r0) (bitN a0) (bitN x0)
  have hn1 := passD_nonneg C e S M Ps (bitN s) (bitN r1) (bitN a1) (bitN x1)
  rw [passD_eq] at hn0 hn1
  cases accb
  · simp
  · by_cases h0 : bitsOf (n := n) (noisyRes C e S M Ps s r0 a0 x0).2 = bitsOf (n := n) (idealRes C x0).2
    · by_cases h1 : bitsOf (n := n) (noisyRes C e S M Ps s r1 a1 x1).2 = bitsOf (n := n) (idealRes C x1).2
      · have e0 := hm0.2 h0
        have e1 := hm1.2 h1
        simp only [amp, h0, h1, if_true, e0, e1, add_zero, true_and, decide_true]
        rw [show star (zeta8 ^ ((noisyRes C e S M Ps s r0 a0 x0).1 - (idealRes C x0).1)) *
            zeta8 ^ ((noisyRes C e S M Ps s r1 a1 x1).1 - (idealRes C x1).1) =
            star ((1 : ℂ) * zeta8 ^ ((noisyRes C e S M Ps s r0 a0 x0).1 - (idealRes C x0).1)) *
            ((1 : ℂ) * zeta8 ^ ((noisyRes C e S M Ps s r1 a1 x1).1 - (idealRes C x1).1)) by simp,
          star_zeta_mul (by simp)]
        rw [← zpow_natCast]
        apply zeta_zpow_congr
        set A := (noisyRes C e S M Ps s r0 a0 x0).1
        set B := (idealRes C x0).1
        set A' := (noisyRes C e S M Ps s r1 a1 x1).1
        set B' := (idealRes C x1).1
        have hnn : 0 ≤ 7 * (7 * 0 + (A + 7 * B)) + (A' + 7 * B') := by omega
        rw [Int.natCast_mod, Int.toNat_of_nonneg hnn]
        simp only [Int.ModEq]
        push_cast
        omega
      · have : mism (noisyRes C e S M Ps s r1 a1 x1).2 (idealRes C x1).2 n ≠ 0 := fun h => h1 (hm1.1 h)
        simp [amp, h1, this]
    · have : mism (noisyRes C e S M Ps s r0 a0 x0).2 (idealRes C x0).2 n ≠ 0 := fun h => h0 (hm0.1 h)
      simp [amp, h0, this]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem head_run (O : Oracles) (inp : List ℤ) (n : ℕ) (hL : 4 ≤ inp.length) (hn : inp.getD 0 0 = n) :
    ∃ c1 t1, Run O prog (initConfig inp) c1 t1 ∧ c1.pc = 48 ∧ t1 ≤ 6 * (32 * inp.length) + 414 ∧
      c1.mem 1 = 1 ∧ c1.mem 2 = ((32 * inp.length : ℕ) : ℤ) ∧ c1.mem 3 = 0 ∧ c1.mem 4 = 2 ∧
      c1.mem 5 = 3 ∧ c1.mem 6 = 4 ∧ c1.mem 7 = n ∧ c1.mem 8 = ((2 * n + 1 : ℕ) : ℤ) ∧
      c1.mem 12 = ((2 * (32 * inp.length) : ℕ) : ℤ) ∧
      c1.mem 13 = ((3 * (32 * inp.length) : ℕ) : ℤ) ∧ c1.mem 14 = ((4 * (32 * inp.length) : ℕ) : ℤ) ∧
      c1.mem 15 = ((5 * (32 * inp.length) : ℕ) : ℤ) ∧
      c1.mem 16 = ((6 * (32 * inp.length) : ℕ) : ℤ) ∧ c1.mem 17 = ((7 * (32 * inp.length) : ℕ) : ℤ) ∧
      c1.mem 46 = 0 ∧ ListAt c1.mem (32 * inp.length) inp ∧
      (∀ a, 2 * (32 * inp.length) - 1 ≤ a → c1.mem a = 0) := by
  set L := inp.length with hLdef
  set m0 := (initConfig inp).mem with hm0
  have h0 : m0 0 = L := by simp [hm0, initConfig, hLdef]
  have hz : ∀ a, L < a → m0 a = 0 := by
    intro a ha; simp only [hm0, initConfig]; rw [if_neg (by omega)]
    exact List.getD_eq_default _ _ (by omega)
  have hval : ∀ i (hi : i < L), m0 (i + 1) = inp[i] := by
    intro i hi; simp only [hm0, initConfig]
    rw [if_neg (by omega), show i + 1 - 1 = i by omega, List.getD_eq_getElem _ _ hi]
  obtain ⟨cA, tA, hrA, hpcA, mA2, mA1, mAcop, mAz, htA⟩ := setup_spec (O := O) m0 L hL h0 hz 0 (initConfig inp).word
  have mAn : cA.mem (32 * L) = n := by
    have := mAcop 1 (le_refl _) (by omega)
    rw [show 32 * L + 1 - 1 = 32 * L by omega] at this
    rw [this, show (1 : ℕ) = 0 + 1 from rfl, hval 0 (by omega), ← hn, List.getD_eq_getElem _ _ (by omega)]
  obtain ⟨c1, tB, hrB, hpc1, r1, r2, r3, r4, r5, r6, r7, r8, r12, r13, r14, r15, r16, r17, r46, rfr, htB⟩ :=
    init_spec (O := O) cA.mem (32 * L) n mA1 mA2 mAn (by omega) cA.cost cA.word
  have eA : (⟨34, cA.mem, cA.cost, cA.word⟩ : Config) = cA := by rw [← hpcA]
  rw [eA] at hrB
  have e0 : (⟨0, m0, 0, (initConfig inp).word⟩ : Config) = initConfig inp := rfl
  rw [e0] at hrA
  refine ⟨c1, tA + tB, hrA.trans hrB, hpc1, by omega, r1, r2, r3, r4, r5, r6, r7, r8, r12, r13, r14, r15, r16, r17,
    r46, fun j hj => ?_, fun a ha => ?_⟩
  · rw [rfr _ (by omega)]
    have := mAcop (j + 1) (by omega) (by omega)
    rw [show 32 * L + (j + 1) - 1 = 32 * L + j by omega] at this
    rw [this, hval j hj]
  · rw [rfr _ (by omega)]; exact mAz a ha

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem gateWF_of_AD {n : ℕ} {C : Circuit n} (h : C.IsAD 3) : ∀ L ∈ C, ∀ g ∈ L, gateWF g := by
  intro L hL g hg
  have := h L hL g hg
  cases g with
  | X i => trivial
  | CNOT c t => exact this
  | Diag q a => trivial

theorem gate_size_pos {n : ℕ} (g : Gate n) : 1 ≤ g.size := by
  cases g <;> simp [Gate.size]

theorem layer_length_le_size {n : ℕ} (C : Circuit n) : ∀ L ∈ C, L.length ≤ C.size := by
  intro L hL
  have h1 : L.length ≤ (L.map Gate.size).sum := by
    have := List.length_le_sum_of_one_le (L.map Gate.size) (fun x hx => by
      obtain ⟨g, _, rfl⟩ := List.mem_map.1 hx; exact gate_size_pos g)
    simpa using this
  have h2 : (L.map Gate.size).sum ≤ C.size := by
    unfold Circuit.size
    exact List.le_sum_of_mem (List.mem_map.2 ⟨L, hL, rfl⟩)
  omega

theorem encGate_vals {n : ℕ} (g : Gate n) (hg : g.IsAD 3) : ∀ v ∈ encGate g, v.natAbs ≤ n + 4 := by
  intro v hv
  cases g with
  | X i => simp [encGate] at hv; rcases hv with rfl | rfl <;> simp; omega
  | CNOT c t => simp [encGate] at hv; rcases hv with rfl | rfl | rfl <;> simp <;> omega
  | Diag q a =>
    simp only [encGate, List.mem_append, List.mem_cons, List.mem_map, List.mem_nil_iff, or_false] at hv
    have hq : q ≤ 4 := by
      have := hg.2; unfold diagGenLevel at this; omega
    have hcard := Finset.card_le_univ a
    simp only [Fintype.card_fin] at hcard
    rcases hv with (rfl | rfl | rfl) | ⟨j, hj, rfl⟩
    · simp
    · simp; omega
    · simp; omega
    · have : j < n := by
        simp at hj
        obtain ⟨x, _, rfl⟩ := hj
        exact x.isLt
      simp; omega

theorem encPauli_vals {n : ℕ} (P : PauliString n) : ∀ v ∈ encPauli P, v.natAbs ≤ 3 := encPauli_small P

theorem encPaulis_vals {n k : ℕ} (S : Fin k → PauliString n) : ∀ v ∈ encPaulis S, v.natAbs ≤ k + 3 := by
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · simp at h; subst h; simp
  · obtain ⟨l, hl, hv'⟩ := List.mem_flatten.1 h
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
    have := encPauli_small _ v hv'; omega

theorem encLayer_vals {n : ℕ} (L : Layer n) (hL : ∀ g ∈ L, g.IsAD 3) (B : ℕ) (hB : L.length ≤ B) :
    ∀ v ∈ encLayer L, v.natAbs ≤ B + n + 4 := by
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · simp at h; subst h; simp; omega
  · obtain ⟨l, hl, hv'⟩ := List.mem_flatten.1 h
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hl
    have := encGate_vals g (hL g hg) v hv'; omega

theorem encCircuit_vals {n : ℕ} (C : Circuit n) (hC : C.IsAD 3) :
    ∀ v ∈ encCircuit C, v.natAbs ≤ C.length + C.size + n + 4 := by
  intro v hv
  rcases List.mem_append.1 hv with h | h
  · simp at h; subst h; simp; omega
  · obtain ⟨l, hl, hv'⟩ := List.mem_flatten.1 h
    obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hl
    have := encLayer_vals L (hC L hL) C.size (layer_length_le_size C L hL) v hv'; omega

theorem fidInput_vals {n m : ℕ} (C : Circuit n) (hC : C.IsAD 3) (S : Fin n → PauliString n)
    (M : Fin m → PauliString n) : ∀ v ∈ fidInput C S M, v.natAbs ≤ instSize m C + 4 := by
  intro v hv
  unfold instSize
  simp only [fidInput, List.mem_append] at hv
  rcases hv with ((h | h) | h) | h
  · simp at h; subst h; simp; omega
  · have := encCircuit_vals C hC v h; omega
  · have := encPaulis_vals S v h; omega
  · have := encPaulis_vals M v h; omega

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

theorem encGate_length_le3 {n : ℕ} (g : Gate n) : (encGate g).length ≤ 3 * g.size := by
  cases g with
  | X i => simp [encGate, Gate.size]
  | CNOT c t => simp [encGate, Gate.size]
  | Diag q a => simp [encGate, Gate.size]; omega

theorem encLayer_length_le {n : ℕ} (L : Layer n) : (encLayer L).length ≤ 1 + 3 * (L.map Gate.size).sum := by
  simp only [encLayer, List.length_append, List.length_singleton, List.length_flatten, List.map_map]
  have : ∀ l : Layer n, ((l.map (List.length ∘ encGate)).sum) ≤ 3 * (l.map Gate.size).sum := by
    intro l
    induction l with
    | nil => simp
    | cons g l ih => simp only [List.map_cons, List.sum_cons, Function.comp]; have := encGate_length_le3 g; omega
  have := this L
  omega

theorem encCircuit_length_le {n : ℕ} (C : Circuit n) : (encCircuit C).length ≤ 1 + C.length + 3 * C.size := by
  simp only [encCircuit, List.length_append, List.length_singleton, List.length_flatten, List.map_map]
  unfold Circuit.size
  have : ∀ D : Circuit n, ((D.map (List.length ∘ encLayer)).sum) ≤ D.length + 3 * (D.map fun L => (L.map Gate.size).sum).sum := by
    intro D
    induction D with
    | nil => simp
    | cons L D ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp, List.length_cons]
      have := encLayer_length_le L; omega
  have := this C
  omega

theorem fidInput_length {n m : ℕ} (C : Circuit n) (S : Fin n → PauliString n) (M : Fin m → PauliString n) :
    (fidInput C S M).length = 1 + (encCircuit C).length + (1 + n * (2 * n + 1)) + (1 + m * (2 * n + 1)) := by
  simp only [fidInput, List.length_append, List.length_singleton, encPaulis_length]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-- Bits of a coin vector, as a bit string of length `k` starting at `off`. -/
def bsl {K : ℕ} (ω : Fin K → Bool) (off k : ℕ) : Fin k → ZMod 2 :=
  fun i => if h : off + (i : ℕ) < K then (if ω ⟨off + i, h⟩ then 1 else 0) else 0

theorem bitN_bsl {K : ℕ} (ω : Fin K → Bool) (off k i : ℕ) (hi : i < k) (h : off + i < K) :
    ((bitN (bsl ω off k) i : ℕ) : ℤ) = bitv (ω ⟨off + i, h⟩) := by
  rcases Bool.eq_false_or_eq_true (ω ⟨off + i, h⟩) with hb | hb <;> simp [bitN, hi, bsl, h, bitv, hb] <;> rfl

/-- A random oracle call as one step. -/
theorem call_step_map {O : Oracles} {P : Program} (c : Config) (o a len out : ℕ)
    (hpc : P[c.pc]? = some (Instr.call o a len out)) :
    runSteps O P c 1 = (O o (readBlock c.mem (c.mem a).toNat (c.mem len).toNat)).map (fun res =>
      (⟨c.pc + 1, Function.update (writeBlock c.mem (c.mem out).toNat res) len (res.length : ℤ),
        c.cost + (readBlock c.mem (c.mem a).toNat (c.mem len).toNat).length + res.length +
          charge c.word (readBlock c.mem (c.mem a).toNat (c.mem len).toNat ++ res), c.word⟩ : Config)) := by
  rw [runSteps, runSteps, PMF.pure_bind]
  simp only [step, hpc]

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

/-- Step bound of the middle segment. -/
def midBound (n T Gmax : ℕ) : ℕ := (T + 1) * (Gmax * (9 * n + 55) + 30 * n + 60) + 5 * n + 40

set_option maxHeartbeats 4000000 in
theorem branch_run {n m : ℕ} (C : Circuit n) (hCAD : C.IsAD 3) (p : PMF (FaultConfig n C.length))
    (e : FaultConfig n C.length)
    (S : Fin n → PauliString n) (M : Fin m → PauliString n)
    (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool)
    (IB L : ℕ) (c2 : Config)
    (hpc : c2.pc = 49)
    (h1 : c2.mem 1 = 1) (h2 : c2.mem 2 = IB) (h3 : c2.mem 3 = 0) (h4 : c2.mem 4 = 2) (h5 : c2.mem 5 = 3)
    (h6 : c2.mem 6 = 4) (h7 : c2.mem 7 = n) (h8 : c2.mem 8 = ((2 * n + 1 : ℕ) : ℤ))
    (h12 : c2.mem 12 = ((2 * IB : ℕ) : ℤ))
    (h13 : c2.mem 13 = ((3 * IB : ℕ) : ℤ)) (h14 : c2.mem 14 = ((4 * IB : ℕ) : ℤ)) (h15 : c2.mem 15 = ((5 * IB : ℕ) : ℤ))
    (h16 : c2.mem 16 = ((6 * IB : ℕ) : ℤ)) (h17 : c2.mem 17 = ((7 * IB : ℕ) : ℤ))
    (h46 : c2.mem 46 = (((C.length + 1) * (2 * n + 1) : ℕ) : ℤ))
    (hIB : 128 ≤ IB) (hL : L ≤ IB) (hn : 2 * n + 1 ≤ IB) (hm : 3 * m + 4 * n ≤ IB)
    (hLeq : L = 1 + (encCircuit C).length + (1 + n * (2 * n + 1)) + (1 + m * (2 * n + 1)))
    (hC : ListAt c2.mem (IB + 1) (encCircuit C))
    (hS : ListAt c2.mem (IB + 1 + (encCircuit C).length) (encPaulis S))
    (hM : ListAt c2.mem (IB + 1 + (encCircuit C).length + (1 + n * (2 * n + 1))) (encPaulis M))
    (hE : ListAt c2.mem (7 * IB) (encFault e))
    (hZ : ∀ a, 2 * IB - 1 ≤ a → (a < 7 * IB ∨ 7 * IB + (C.length + 1) * (2 * n + 1) ≤ a) → c2.mem a = 0) :
    ∃ F : (Fin (3 * m + 4 * n) → Bool) → Config,
      (∀ R, midBound n C.length C.size + 6 * (3 * m + 4 * n) + 2 + tailBound n m C.length C.size ≤ R →
        runSteps (fidOracles p dec acc) prog c2 R = (PMF.uniformOfFintype _).map F) ∧
      ∀ ω, IsHalted prog (F ω) ∧
        output (F ω) = tailOut C e S M (dec (bsl ω 0 m)) (acc (bsl ω 0 m)) (bsl ω 0 m) (bsl ω m m)
          (bsl ω (m + (m + 2 * n)) m) (bsl ω (m + m) n) (bsl ω (m + m + n) n) (bsl ω (m + (m + 2 * n) + m) n)
          (bsl ω (m + (m + 2 * n) + m + n) n) ∧
        ∃ t, t ≤ midBound n C.length C.size + 6 * (3 * m + 4 * n) + 2 + tailBound n m C.length C.size ∧
          CostX c2 (F ω) t (2 * (m + 2 * n + 2) + 2 * (m + 2 * n + 2) * (2 + 0)) := by
  set O := fidOracles p dec acc with hO
  set K := 3 * m + 4 * n with hK
  set NE := (C.length + 1) * (2 * n + 1) with hNE
  have hAD := gateWF_of_AD hCAD
  have hGm := layer_length_le_size C
  have hNEn : 2 * n + 1 ≤ NE := by rw [hNE]; nlinarith
  have hencC := encCircuit_length_le C
  -- the value of `m` in memory
  have hmval : c2.mem (IB + 1 + (encCircuit C).length + 1 + n * (2 * n + 1)) = m := by
    have := hM 0 (by simp [encPaulis])
    rw [show IB + 1 + (encCircuit C).length + (1 + n * (2 * n + 1)) + 0 =
      IB + 1 + (encCircuit C).length + 1 + n * (2 * n + 1) by ring] at this
    rw [this]; simp [encPaulis]
  -- middle segment
  obtain ⟨c3, t2, hr2, hpc3, m3_1, m3_39, m3_49, m3_14, m3_9, m3_10, m3_11, m3_18, m3reg, m3fr, ht2⟩ :=
    mid_spec (O := O) c2.mem n m IB C.size C hAD hGm h1 h2 h3 h4 h5 h6 h7 h8 h12 h14 h17 h46 (by omega) hn hC
      (by rw [hLeq] at hL; omega) hmval (fun i hi => hZ _ (by omega) (by left; omega))
      (fun i hi => hZ _ (by omega) (by right; omega)) c2.cost c2.word
  have e2 : (⟨49, c2.mem, c2.cost, c2.word⟩ : Config) = c2 := by rw [← hpc]
  rw [e2] at hr2
  -- coin loop
  obtain ⟨F0, hF0, hinv⟩ := coin_loop O c3 K (4 * IB) (by omega) hpc3 m3_39 m3_49 m3_14 m3_1 K le_rfl
  -- memory facts after the coin loop
  have g3 : ∀ ω a, a ≠ 39 → a ≠ 40 → a ≠ 46 → (a < 4 * IB ∨ 4 * IB + K ≤ a) → (F0 ω).mem a = c3.mem a :=
    fun ω a h39 h40 h46 ha => (hinv ω).2.2.2.1 a h39 h40 h46 ha
  have g4 : ∀ ω a, 49 < a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → (a < 4 * IB ∨ 4 * IB + K ≤ a) →
      (F0 ω).mem a = c2.mem a := fun ω a ha hV hR => by
    rw [g3 ω a (by omega) (by omega) (by omega) hR, m3fr a ha hV]
  have greg : ∀ ω a, (a < 9 ∨ (12 ≤ a ∧ a < 18)) → (F0 ω).mem a = c2.mem a := fun ω a ha => by
    rw [g3 ω a (by omega) (by omega) (by omega) (by omega), m3reg a ha]
  -- exit of the coin loop and the tail
  have hexit : ∀ ω, ∃ c4, Run O prog (F0 ω) c4 2 ∧ c4.pc = 178 ∧ c4.mem = (F0 ω).mem := by
    intro ω
    have hB := prog_midB
    obtain ⟨hpcF, h39F, -, -, -⟩ := hinv ω
    have h49F : (F0 ω).mem 49 = K := by rw [g3 ω 49 (by decide) (by decide) (by decide) (by omega), m3_49]
    have w : WP O prog (F0 ω).pc (F0 ω).mem (fun pc' mem' t => pc' = 178 ∧ mem' = (F0 ω).mem ∧ t = 2) := by
      rw [hpcF]
      exact wp_blt_f' (hB.get 16 rfl) h39F h49F (by simp) (wp_jmp (hB.get 17 rfl) (WP.done ⟨rfl, rfl, rfl⟩))
    obtain ⟨c4, t, hr, h1', h2', rfl⟩ := w (F0 ω).cost (F0 ω).word
    exact ⟨c4, by simpa using hr, h1', h2'⟩
  choose c4 hc4 using hexit
  have htail : ∀ ω, ∃ c' t, runSteps O prog (c4 ω) t = PMF.pure c' ∧ IsHalted prog c' ∧
      output c' = tailOut C e S M (dec (bsl ω 0 m)) (acc (bsl ω 0 m)) (bsl ω 0 m) (bsl ω m m)
          (bsl ω (m + (m + 2 * n)) m) (bsl ω (m + m) n) (bsl ω (m + m + n) n) (bsl ω (m + (m + 2 * n) + m) n)
          (bsl ω (m + (m + 2 * n) + m + n) n) ∧
      CostX (c4 ω) c' t (2 * (m + 2 * n + 2) + 2 * (m + 2 * n + 2) * (2 + 0)) ∧
      t ≤ tailBound n m C.length C.size := by
    intro ω
    obtain ⟨hr4, hpc4, hmem4⟩ := hc4 ω
    have r : ∀ a, (a < 9 ∨ (12 ≤ a ∧ a < 18)) → (c4 ω).mem a = c2.mem a := fun a ha => by rw [hmem4]; exact greg ω a ha
    have d : ∀ a, 49 < a → (a < 2 * IB ∨ 2 * IB + n ≤ a) → (a < 4 * IB ∨ 4 * IB + K ≤ a) → (c4 ω).mem a = c2.mem a :=
      fun a h1' h2' h3' => by rw [hmem4]; exact g4 ω a h1' h2' h3'
    have bits : ∀ (off k i : ℕ), i < k → off + k ≤ K → (c4 ω).mem (4 * IB + off + i) = bitN (bsl ω off k) i := by
      intro off k i hi hk
      rw [hmem4, bitN_bsl ω off k i hi (by omega)]
      have := (hinv ω).2.2.1 ⟨off + i, by omega⟩
      rw [show 4 * IB + off + i = 4 * IB + ((⟨off + i, by omega⟩ : Fin K) : ℕ) by simp; ring]
      exact this
    have hlenS := encPaulis_length S
    have hlenM := encPaulis_length M
    have hlenE := encFault_length e
    exact tail_run C p e S M dec acc (bsl ω 0 m) (bsl ω m m) (bsl ω (m + (m + 2 * n)) m) (bsl ω (m + m) n)
      (bsl ω (m + m + n) n) (bsl ω (m + (m + 2 * n) + m) n) (bsl ω (m + (m + 2 * n) + m + n) n)
      IB L (IB + 1 + (encCircuit C).length) (IB + 1 + (encCircuit C).length + (1 + n * (2 * n + 1))) C.size (c4 ω)
      hAD hGm hpc4 ((r 1 (by omega)).trans h1) ((r 2 (by omega)).trans h2) ((r 3 (by omega)).trans h3)
      ((r 4 (by omega)).trans h4) ((r 5 (by omega)).trans h5) ((r 6 (by omega)).trans h6) ((r 7 (by omega)).trans h7)
      ((r 8 (by omega)).trans h8) (by rw [hmem4, g3 ω 9 (by decide) (by decide) (by decide) (by omega), m3_9])
      (by rw [hmem4, g3 ω 10 (by decide) (by decide) (by decide) (by omega), m3_10])
      (by rw [hmem4, g3 ω 11 (by decide) (by decide) (by decide) (by omega), m3_11]; push_cast; ring)
      ((r 12 (by omega)).trans h12) ((r 13 (by omega)).trans h13) ((r 14 (by omega)).trans h14)
      ((r 15 (by omega)).trans h15) ((r 16 (by omega)).trans h16) ((r 17 (by omega)).trans h17)
      (by rw [hmem4, g3 ω 18 (by decide) (by decide) (by decide) (by omega), m3_18])
      (by omega) hL hn hm
      (ListAt.frame hC (fun j hj => d _ (by omega) (by rw [hLeq] at hL; omega) (by rw [hLeq] at hL; omega)))
      (by rw [hLeq]; omega)
      (ListAt.frame hS (fun j hj => by rw [hlenS] at hj; exact d _ (by omega) (by rw [hLeq] at hL; omega) (by rw [hLeq] at hL; omega)))
      ⟨by omega, by rw [hLeq]; omega⟩
      (ListAt.frame hM (fun j hj => by rw [hlenM] at hj; exact d _ (by omega) (by rw [hLeq] at hL; omega) (by rw [hLeq] at hL; omega)))
      ⟨by omega, by rw [hLeq]; omega⟩
      (ListAt.frame hE (fun j hj => by rw [hlenE] at hj; exact d _ (by omega) (by omega) (by omega)))
      (fun i hi => by rw [d _ (by omega) (by omega) (by omega)]; exact hZ _ (by omega) (by right; omega))
      (fun i hi => by have := bits 0 m i hi (by omega); simpa using this)
      (fun i hi => bits m m i hi (by omega))
      (fun i hi => by have := bits (m + m) n i hi (by omega); rwa [show 4 * IB + (m + m) + i = 4 * IB + m + m + i by ring] at this)
      (fun i hi => by have := bits (m + m + n) n i hi (by omega); rwa [show 4 * IB + (m + m + n) + i = 4 * IB + m + m + n + i by ring] at this)
      (fun i hi => by have := bits (m + (m + 2 * n)) m i hi (by omega); rwa [show 4 * IB + (m + (m + 2 * n)) + i = 4 * IB + m + (m + 2 * n) + i by ring] at this)
      (fun i hi => by have := bits (m + (m + 2 * n) + m) n i hi (by omega); rwa [show 4 * IB + (m + (m + 2 * n) + m) + i = 4 * IB + m + (m + 2 * n) + m + i by ring] at this)
      (fun i hi => by have := bits (m + (m + 2 * n) + m + n) n i hi (by omega); rwa [show 4 * IB + (m + (m + 2 * n) + m + n) + i = 4 * IB + m + (m + 2 * n) + m + n + i by ring] at this)
  choose c5 t5 hc5 using htail
  have ht2' : t2 ≤ midBound n C.length C.size := by unfold midBound; exact ht2
  refine ⟨c5, fun R hR => ?_, fun ω => ⟨(hc5 ω).2.1, (hc5 ω).2.2.1, t2 + 6 * K + 2 + t5 ω, ?_, ?_⟩⟩
  · have ht5 := fun ω => (hc5 ω).2.2.2.2
    rw [runSteps_of_run hr2 (by omega), show R - t2 = 6 * K + (R - t2 - 6 * K) by omega, runSteps_add, hF0,
      PMF.bind_map]
    have hfun : ((fun c => runSteps O prog c (R - t2 - 6 * K)) ∘ F0) = fun ω => PMF.pure (c5 ω) := by
      funext ω
      simp only [Function.comp]
      rw [runSteps_of_run (hc4 ω).1 (by omega), show R - t2 - 6 * K - 2 = t5 ω + (R - t2 - 6 * K - 2 - t5 ω) by
        have := ht5 ω; omega, runSteps_add, (hc5 ω).1, PMF.pure_bind, runSteps_halted _ _ _ (hc5 ω).2.1]
    rw [hfun]
    exact PMF.bind_pure_comp c5 _
  · have := (hc5 ω).2.2.2.2; omega
  · have x1 := CostX.of_ok hr2.costOK
    have x2 := CostX.of_ok (hinv ω).2.2.2.2
    have x3 := CostX.of_ok (hc4 ω).1.costOK
    have x4 := (hc5 ω).2.2.2.1
    have := ((x1.trans x2).trans x3).trans x4
    simpa using this

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

/-- Cost accounting of the random oracle call writing small values. -/
theorem costX_call0 (c : Config) (len out : ℕ) (inp res : List ℤ) (hres : ∀ v ∈ res, v.natAbs ≤ 3)
    (hinp : ∀ v ∈ inp, v.natAbs ≤ 3) :
    CostX c ⟨c.pc + 1, Function.update (writeBlock c.mem out res) len (res.length : ℤ),
      c.cost + inp.length + res.length + charge c.word (inp ++ res), c.word⟩ (res.length + 1)
      (3 * (inp.length + res.length) + 1) := by
  refine ⟨rfl, fun b hb hB => ⟨?_, ?_⟩⟩
  · have hB' : BL (b + (res.length + 1)) c.mem := hB.mono (by omega)
    refine (bl_writeBlock hB' out res (fun v hv => ?_)).update len _ ?_
    · have := hres v hv
      have : 4 ≤ 2 ^ (b + (res.length + 1)) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (b + (res.length + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : res.length < 2 ^ (b + (res.length + 1)) :=
        lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simpa using this
  · have := charge_small c.word (inp ++ res) (fun v hv => by
      rcases List.mem_append.1 hv with h | h; exact hinp v h; exact hres v h)
    simp only [List.length_append] at this
    simp only
    nlinarith

theorem encFault_small {n T : ℕ} (e : FaultConfig n T) : ∀ v ∈ encFault e, v.natAbs ≤ 3 := by
  intro v hv
  obtain ⟨l, hl, hv'⟩ := List.mem_flatten.1 hv
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl
  exact encPauli_small _ v hv'

end T6
end XiaoAffineDiag

namespace XiaoAffineDiag
namespace T6

/-- Step budget. -/
def stepBound (n m T Gmax L : ℕ) : ℕ :=
  6 * (32 * L) + 414 + ((T + 1) * (2 * n + 1) + 1) +
    (midBound n T Gmax + 6 * (3 * m + 4 * n) + 2 + tailBound n m T Gmax)

/-- Cost budget. -/
def costBound (n m T Gmax L N : ℕ) : ℕ :=
  stepBound n m T Gmax L * (3 * (L + N + 16 + stepBound n m T Gmax L) + 4) +
    ((3 * (0 + (T + 1) * (2 * n + 1)) + 1) + (2 * (m + 2 * n + 2) + 2 * (m + 2 * n + 2) * (2 + 0)))

set_option maxHeartbeats 4000000 in
theorem main_dist {n m : ℕ} (C : Circuit n) (hCAD : C.IsAD 3) (p : PMF (FaultConfig n C.length))
    (S : Fin n → PauliString n) (M : Fin m → PauliString n)
    (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool) :
    ∃ G : FaultConfig n C.length → (Fin (3 * m + 4 * n) → Bool) → Config,
      (∀ R, stepBound n m C.length C.size (fidInput C S M).length ≤ R →
        runSteps (fidOracles p dec acc) prog (initConfig (fidInput C S M)) R =
          p.bind (fun e => (PMF.uniformOfFintype _).map (G e))) ∧
      ∀ e ω, IsHalted prog (G e ω) ∧
        output (G e ω) = tailOut C e S M (dec (bsl ω 0 m)) (acc (bsl ω 0 m)) (bsl ω 0 m) (bsl ω m m)
          (bsl ω (m + (m + 2 * n)) m) (bsl ω (m + m) n) (bsl ω (m + m + n) n) (bsl ω (m + (m + 2 * n) + m) n)
          (bsl ω (m + (m + 2 * n) + m + n) n) ∧
        (G e ω).cost ≤ costBound n m C.length C.size (fidInput C S M).length (instSize m C) := by
  set O := fidOracles p dec acc with hO
  set inp := fidInput C S M with hinp
  set L := inp.length with hLdef
  have hLeq : L = 1 + (encCircuit C).length + (1 + n * (2 * n + 1)) + (1 + m * (2 * n + 1)) := fidInput_length C S M
  have hC1len : 1 ≤ (encCircuit C).length := by simp [encCircuit]
  have hL4 : 4 ≤ L := by omega
  have hn0 : inp.getD 0 0 = n := by simp [hinp, fidInput]
  obtain ⟨c1, t1, hr1, hpc1, ht1, r1, r2, r3, r4, r5, r6, r7, r8, r12, r13, r14, r15, r16, r17, r46, hinpA, hz1⟩ :=
    head_run O inp n hL4 hn0
  set IB := 32 * L with hIB
  have hIB128 : 128 ≤ IB := by omega
  have hn : 2 * n + 1 ≤ IB := by nlinarith
  have hm : 3 * m + 4 * n ≤ IB := by nlinarith
  -- split the input block
  have hsplit : ListAt c1.mem IB ([(n : ℤ)] ++ encCircuit C ++ encPaulis S ++ encPaulis M) := hinpA
  rw [ListAt.append, ListAt.append, ListAt.append] at hsplit
  obtain ⟨⟨⟨-, hC1⟩, hS1⟩, hM1⟩ := hsplit
  simp only [List.length_append, List.length_singleton, encPaulis_length] at hC1 hS1 hM1
  rw [show IB + (1 + (encCircuit C).length + (1 + n * (2 * n + 1))) =
    IB + 1 + (encCircuit C).length + (1 + n * (2 * n + 1)) by ring] at hM1
  rw [show IB + (1 + (encCircuit C).length) = IB + 1 + (encCircuit C).length by ring] at hS1
  -- the oracle call for the faults
  have hcall := call_step_map (O := O) (P := prog) c1 0 17 46 17 (by rw [hpc1]; exact prog_init.get 14 rfl)
  rw [r17, r46] at hcall
  simp only [Int.toNat_natCast, Int.toNat_zero] at hcall
  have hrd : readBlock c1.mem (7 * IB) 0 = [] := by simp [readBlock]
  rw [hrd, hO] at hcall
  simp only [fidOracles, if_true] at hcall
  rw [PMF.map_comp] at hcall
  set c2 : FaultConfig n C.length → Config := (fun res : List ℤ => (⟨c1.pc + 1,
      Function.update (writeBlock c1.mem (7 * IB) res) 46 (res.length : ℤ),
      c1.cost + ([] : List ℤ).length + res.length + charge c1.word ([] ++ res), c1.word⟩ : Config)) ∘ encFault
    with hc2
  have hNE : ∀ e : FaultConfig n C.length, (encFault e).length = (C.length + 1) * (2 * n + 1) := encFault_length
  have c2fr : ∀ e a, a ≠ 46 → (a < 7 * IB ∨ 7 * IB + (C.length + 1) * (2 * n + 1) ≤ a) → (c2 e).mem a = c1.mem a := by
    intro e a h46 ha
    simp only [hc2, Function.comp, Function.update_apply, h46, if_false]
    exact writeBlock_frame _ _ _ _ (by rw [hNE]; exact ha)
  have hbr : ∀ e, ∃ F : (Fin (3 * m + 4 * n) → Bool) → Config,
      (∀ R, midBound n C.length C.size + 6 * (3 * m + 4 * n) + 2 + tailBound n m C.length C.size ≤ R →
        runSteps O prog (c2 e) R = (PMF.uniformOfFintype _).map F) ∧
      ∀ ω, IsHalted prog (F ω) ∧
        output (F ω) = tailOut C e S M (dec (bsl ω 0 m)) (acc (bsl ω 0 m)) (bsl ω 0 m) (bsl ω m m)
          (bsl ω (m + (m + 2 * n)) m) (bsl ω (m + m) n) (bsl ω (m + m + n) n) (bsl ω (m + (m + 2 * n) + m) n)
          (bsl ω (m + (m + 2 * n) + m + n) n) ∧
        ∃ t, t ≤ midBound n C.length C.size + 6 * (3 * m + 4 * n) + 2 + tailBound n m C.length C.size ∧
          CostX (c2 e) (F ω) t (2 * (m + 2 * n + 2) + 2 * (m + 2 * n + 2) * (2 + 0)) := by
    intro e
    have rr : ∀ a, a < 19 → (c2 e).mem a = c1.mem a := fun a ha => c2fr e a (by omega) (by omega)
    have dd : ∀ a, IB ≤ a → a < IB + L → (c2 e).mem a = c1.mem a := fun a h1' h2' => c2fr e a (by omega) (by omega)
    exact branch_run C hCAD p e S M dec acc IB L (c2 e) (by simp [hc2, hpc1])
      ((rr 1 (by omega)).trans r1) ((rr 2 (by omega)).trans r2) ((rr 3 (by omega)).trans r3) ((rr 4 (by omega)).trans r4)
      ((rr 5 (by omega)).trans r5) ((rr 6 (by omega)).trans r6) ((rr 7 (by omega)).trans r7) ((rr 8 (by omega)).trans r8)
      ((rr 12 (by omega)).trans r12) ((rr 13 (by omega)).trans r13) ((rr 14 (by omega)).trans r14)
      ((rr 15 (by omega)).trans r15) ((rr 16 (by omega)).trans r16) ((rr 17 (by omega)).trans r17)
      (by simp [hc2, hNE]) hIB128 (by omega) hn hm hLeq
      (ListAt.frame hC1 (fun j hj => dd _ (by omega) (by omega)))
      (ListAt.frame hS1 (fun j hj => by
        have : j < 1 + n * (2 * n + 1) := by simpa [encPaulis_length] using hj
        exact dd _ (by omega) (by omega)))
      (ListAt.frame hM1 (fun j hj => by
        have : j < 1 + m * (2 * n + 1) := by simpa [encPaulis_length] using hj
        exact dd _ (by omega) (by omega)))
      (fun j hj => by
        have := writeBlock_listAt c1.mem (7 * IB) (encFault e) j hj
        simp only [hc2, Function.comp, Function.update_apply, show 7 * IB + j ≠ 46 by omega, if_false]
        exact this)
      (fun a ha hE => by rw [c2fr e a (by omega) hE]; exact hz1 a ha)
  choose G hG using hbr
  refine ⟨G, fun R hR => ?_, fun e ω => ⟨((hG e).2 ω).1, ((hG e).2 ω).2.1, ?_⟩⟩
  · unfold stepBound at hR
    rw [runSteps_of_run hr1 (by omega), show R - t1 = 1 + (R - t1 - 1) by omega, runSteps_add, hcall, PMF.bind_map]
    congr 1
    funext e
    exact (hG e).1 _ (by omega)
  · obtain ⟨t, ht, hx3⟩ := ((hG e).2 ω).2.2
    have x1 := CostX.of_ok hr1.costOK
    have x2 := costX_call0 c1 46 (7 * IB) [] (encFault e) (encFault_small e) (by simp)
    have x2' : CostX c1 (c2 e) ((encFault e).length + 1) (3 * (0 + (encFault e).length) + 1) := by
      simpa [hc2] using x2
    have := (x1.trans x2').trans hx3
    have hB0 : BL (L + instSize m C + 16) (initConfig inp).mem := by
      intro a
      have hlt : ∀ k : ℕ, k ≤ L + instSize m C + 16 → k < 2 ^ (L + instSize m C + 16) := fun k hk =>
        lt_of_le_of_lt hk Nat.lt_two_pow_self
      simp only [initConfig]
      split_ifs with ha
      · simp only [Int.natAbs_natCast]; exact hlt _ (by omega)
      · by_cases hai : a - 1 < inp.length
        · rw [List.getD_eq_getElem _ _ hai]
          have := fidInput_vals C hCAD S M _ (List.getElem_mem hai)
          exact hlt _ (by omega)
        · rw [List.getD_eq_default _ _ (by omega)]; simp
    obtain ⟨-, hcost⟩ := this.2 (L + instSize m C + 16) (by omega) hB0
    have hc0 : (initConfig inp).cost = 0 := rfl
    rw [hc0, hNE e] at hcost
    unfold costBound
    have hT : t1 + ((C.length + 1) * (2 * n + 1) + 1) + t ≤ stepBound n m C.length C.size L := by
      unfold stepBound; omega
    have hmono : (t1 + ((C.length + 1) * (2 * n + 1) + 1) + t) *
        (3 * (L + instSize m C + 16 + (t1 + ((C.length + 1) * (2 * n + 1) + 1) + t)) + 4) ≤
        stepBound n m C.length C.size L * (3 * (L + instSize m C + 16 + stepBound n m C.length C.size L) + 4) :=
      Nat.mul_le_mul hT (by omega)
    omega

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem bsl_key {K : ℕ} {ω ω' : Fin K → Bool} {off k : ℕ} (heq : bsl ω off k = bsl ω' off k) (j : Fin K)
    (h1 : off ≤ (j : ℕ)) (h2 : (j : ℕ) < off + k) : ω j = ω' j := by
  have := congrFun heq ⟨(j : ℕ) - off, by omega⟩
  simp only [bsl, show off + ((j : ℕ) - off) < K by omega, dif_pos] at this
  have hj : (⟨off + ((j : ℕ) - off), by omega⟩ : Fin K) = j := Fin.ext (by simp; omega)
  rw [hj] at this
  cases hω : ω j <;> cases hω' : ω' j <;> simp_all <;> exact absurd this (by decide)

theorem sum_bsl {β : Type} [AddCommMonoid β] (m n : ℕ)
    (F : (Fin m → ZMod 2) → (Fin m → ZMod 2) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → (Fin m → ZMod 2) →
      (Fin n → ZMod 2) → (Fin n → ZMod 2) → β) :
    ∑ ω : Fin (3 * m + 4 * n) → Bool, F (bsl ω 0 m) (bsl ω m m) (bsl ω (m + m) n) (bsl ω (m + m + n) n)
        (bsl ω (m + (m + 2 * n)) m) (bsl ω (m + (m + 2 * n) + m) n) (bsl ω (m + (m + 2 * n) + m + n) n) =
      ∑ s, ∑ r0, ∑ a0, ∑ x0, ∑ r1, ∑ a1, ∑ x1, F s r0 a0 x0 r1 a1 x1 := by
  set φ : (Fin (3 * m + 4 * n) → Bool) → (Fin m → ZMod 2) × (Fin m → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) ×
      (Fin m → ZMod 2) × (Fin n → ZMod 2) × (Fin n → ZMod 2) := fun ω =>
    (bsl ω 0 m, bsl ω m m, bsl ω (m + m) n, bsl ω (m + m + n) n, bsl ω (m + (m + 2 * n)) m,
      bsl ω (m + (m + 2 * n) + m) n, bsl ω (m + (m + 2 * n) + m + n) n) with hφ
  have hinj : Function.Injective φ := by
    intro ω ω' h
    simp only [hφ, Prod.mk.injEq] at h
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h
    funext j
    have := j.isLt
    by_cases c1 : (j : ℕ) < m
    · exact bsl_key e1 j (by omega) (by omega)
    by_cases c2 : (j : ℕ) < m + m
    · exact bsl_key e2 j (by omega) (by omega)
    by_cases c3 : (j : ℕ) < m + m + n
    · exact bsl_key e3 j (by omega) (by omega)
    by_cases c4 : (j : ℕ) < m + m + n + n
    · exact bsl_key e4 j (by omega) (by omega)
    by_cases c5 : (j : ℕ) < m + (m + 2 * n) + m
    · exact bsl_key e5 j (by omega) (by omega)
    by_cases c6 : (j : ℕ) < m + (m + 2 * n) + m + n
    · exact bsl_key e6 j (by omega) (by omega)
    · exact bsl_key e7 j (by omega) (by omega)
  have hbij : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨hinj, ?_⟩
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod, ZMod.card]
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; ring
  rw [Fintype.sum_bijective φ hbij _ (fun t => F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2)
    (fun ω => rfl)]
  simp only [Fintype.sum_prod_type]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

open Matrix

theorem nu_apply {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty β] (p : PMF α)
    (a : α) (b : β) :
    (p.bind (fun a' => (PMF.uniformOfFintype β).map (fun b' => (a', b')))) (a, b) =
      p a * (Fintype.card β : ENNReal)⁻¹ := by
  rw [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_eq_single a]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
    · simp
    · intro b' _ hb'; simp [Prod.ext_iff, Ne.symm hb']
    · simp
  · intro a' _ ha'
    rw [PMF.map_apply, tsum_fintype]
    simp [Prod.ext_iff, Ne.symm ha']
  · simp

theorem expect_eq {n m : ℕ} (C : Circuit n) (hC : C.IsAD 3) (p : PMF (FaultConfig n C.length))
    (S : Fin n → PauliString n) (ψ : Vec n) (hS : IsStabState S ψ) (M : Fin m → PauliString n)
    (hM : IsCommutingHermitian M)
    (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool)
    (G : FaultConfig n C.length → (Fin (3 * m + 4 * n) → Bool) → Config)
    (hout : ∀ e ω, output (G e ω) = tailOut C e S M (dec (bsl ω 0 m)) (acc (bsl ω 0 m)) (bsl ω 0 m) (bsl ω m m)
          (bsl ω (m + (m + 2 * n)) m) (bsl ω (m + m) n) (bsl ω (m + m + n) n) (bsl ω (m + (m + 2 * n) + m) n)
          (bsl ω (m + (m + 2 * n) + m + n) n)) :
    expectOut ((p.bind (fun e => (PMF.uniformOfFintype _).map (G e))).map output) decValue =
      (fOut C p ψ M dec acc : ℂ) := by
  set ν := p.bind (fun e => (PMF.uniformOfFintype (Fin (3 * m + 4 * n) → Bool)).map (fun ω => (e, ω))) with hν
  have hmap : (p.bind (fun e => (PMF.uniformOfFintype (Fin (3 * m + 4 * n) → Bool)).map (G e))).map output =
      ν.map (fun x => output (G x.1 x.2)) := by
    rw [hν, PMF.map_bind, PMF.map_bind]
    congr 1; funext e
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  rw [expectOut, hmap, expect_map_fintype, Fintype.sum_prod_type]
  simp only [hν, nu_apply, hout, decValue_tailOut]
  rw [fOut]
  push_cast
  refine Finset.sum_congr rfl (fun e _ => ?_)
  have hcard : (Fintype.card (Fin (3 * m + 4 * n) → Bool) : ENNReal) = 2 ^ (3 * m + 4 * n) := by
    simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hc : ((p e * (Fintype.card (Fin (3 * m + 4 * n) → Bool) : ENNReal)⁻¹).toReal : ℂ) =
      ((p e).toReal : ℂ) * ((2 : ℂ) ^ (3 * m + 4 * n))⁻¹ := by
    rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]
    push_cast; simp
  simp_rw [hc]
  have hassoc : ∀ (a b c : ℂ), a * b * c = a * (b * c) := fun a b c => mul_assoc a b c
  simp_rw [hassoc ((p e).toReal : ℂ)]
  rw [← Finset.mul_sum]
  congr 1
  rw [sum_bsl m n (fun s r0 a0 x0 r1 a1 x1 => ((2 : ℂ) ^ (3 * m + 4 * n))⁻¹ *
    ((if acc s = true then star (amp C e S M (dec s) s r0 a0 x0) * amp C e S M (dec s) s r1 a1 x1 else 0) *
      2 ^ ((m : ℤ) + 2 * (n : ℤ))))]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  by_cases hacc : acc s = true
  · simp only [hacc, if_true]
    rw [braket_expand C hC e S ψ hS M hM (dec s) s, ← Complex.mul_conj]
    rw [map_mul, map_sum]
    simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl (fun r0 _ => Finset.sum_congr rfl (fun a0 _ => Finset.sum_congr rfl (fun x0 _ =>
      Finset.sum_congr rfl (fun r1 _ => Finset.sum_congr rfl (fun a1 _ => Finset.sum_congr rfl (fun x1 _ => ?_))))))
    have h2 : (starRingEnd ℂ) ((1 / 2 : ℂ) ^ m * (1 / 2 : ℂ) ^ n) = (1 / 2 : ℂ) ^ m * (1 / 2 : ℂ) ^ n := by
      simp [map_pow, map_ofNat]
    have hz : (2 : ℂ) ^ ((m : ℤ) + 2 * (n : ℤ)) = (2 : ℂ) ^ (m + 2 * n) := by
      rw [← zpow_natCast]; push_cast; ring_nf
    have h3 : ((2 : ℂ) ^ (3 * m + 4 * n))⁻¹ * (2 : ℂ) ^ (m + 2 * n) =
        ((1 / 2 : ℂ) ^ m * (1 / 2 : ℂ) ^ n) * ((1 / 2 : ℂ) ^ m * (1 / 2 : ℂ) ^ n) := by
      simp only [one_div, inv_pow]
      field_simp
      ring
    rw [h2, hz, Complex.star_def]
    linear_combination ((starRingEnd ℂ) (amp C e S M (dec s) s r0 a0 x0) * amp C e S M (dec s) s r1 a1 x1) * h3
  · simp [hacc]

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem stepBound_mono {n m T s L n' m' T' s' L' : ℕ} (hn : n ≤ n') (hm : m ≤ m') (hT : T ≤ T') (hs : s ≤ s')
    (hL : L ≤ L') : stepBound n m T s L ≤ stepBound n' m' T' s' L' := by
  unfold stepBound midBound tailBound phX
  gcongr

theorem stepBound_poly (N : ℕ) (hN : 1 ≤ N) : stepBound N N N N (11 * N ^ 2) ≤ 10000 * N ^ 3 := by
  unfold stepBound midBound tailBound phX
  have h2 : N ≤ N ^ 2 := by nlinarith
  have h3 : N ^ 2 ≤ N ^ 3 := by nlinarith
  nlinarith

theorem costBound_poly (n m T s L N : ℕ) (hn : n ≤ N) (hm : m ≤ N) (hT : T + 1 ≤ N) (hs : s ≤ N)
    (hL : L ≤ 11 * N ^ 2) (hN : 1 ≤ N) :
    stepBound n m T s L ≤ 1000000000 * N ^ 6 ∧ costBound n m T s L N ≤ 1000000000 * N ^ 6 := by
  have hS : stepBound n m T s L ≤ 10000 * N ^ 3 :=
    (stepBound_mono hn hm (by omega) hs hL).trans (stepBound_poly N hN)
  have h2 : N ≤ N ^ 2 := by nlinarith
  have h3 : N ^ 2 ≤ N ^ 3 := by nlinarith
  have h6 : N ^ 3 ≤ N ^ 6 := Nat.pow_le_pow_right hN (by norm_num)
  refine ⟨by omega, ?_⟩
  unfold costBound
  have hA : stepBound n m T s L * (3 * (L + N + 16 + stepBound n m T s L) + 4) ≤
      (10000 * N ^ 3) * (3 * (11 * N ^ 2 + N + 16 + 10000 * N ^ 3) + 4) := Nat.mul_le_mul hS (by omega)
  have hB : (10000 * N ^ 3) * (3 * (11 * N ^ 2 + N + 16 + 10000 * N ^ 3) + 4) ≤ 400000000 * N ^ 6 := by
    have : N ^ 3 * N ^ 3 = N ^ 6 := by ring
    nlinarith
  have hC : 3 * (0 + (T + 1) * (2 * n + 1)) + 1 + (2 * (m + 2 * n + 2) + 2 * (m + 2 * n + 2) * (2 + 0)) ≤
      100 * N ^ 6 := by
    have : (T + 1) * (2 * n + 1) ≤ N * (3 * N) := Nat.mul_le_mul hT (by omega)
    nlinarith
  omega

end T6
end XiaoAffineDiag
namespace XiaoAffineDiag
namespace T6

theorem input_len_bound {n m : ℕ} (C : Circuit n) (S : Fin n → PauliString n) (M : Fin m → PauliString n) :
    (fidInput C S M).length ≤ 11 * instSize m C ^ 2 := by
  rw [fidInput_length]
  have h1 := encCircuit_length_le C
  unfold instSize
  set N := n + m + C.size + C.length + 1
  have hnm : n + m ≤ N := by omega
  have hNpos : 1 ≤ N := by omega
  have key : (n + m) * (2 * n + 1) ≤ N * (2 * N + 1) := Nat.mul_le_mul hnm (by omega)
  have e1 : n * (2 * n + 1) + m * (2 * n + 1) = (n + m) * (2 * n + 1) := by ring
  have e2 : N * (2 * N + 1) = 2 * N ^ 2 + N := by ring
  have h3 : N ≤ N ^ 2 := by nlinarith
  have h4 : 1 ≤ N ^ 2 := by nlinarith
  omega

end T6
end XiaoAffineDiag

open XiaoAffineDiag XiaoAffineDiag.T6 in
theorem solution :
    ∃ P : Program, ∃ c k : ℕ,
      ∀ (n m : ℕ) (C : Circuit n) (p : PMF (FaultConfig n C.length))
        (S : Fin n → PauliString n) (ψ : Vec n) (M : Fin m → PauliString n)
        (dec : (Fin m → ZMod 2) → PauliString n) (acc : (Fin m → ZMod 2) → Bool),
        C.IsAD 3 → IsStabState S ψ → IsCommutingHermitian M →
        (∀ i, pauliMat (M i) *ᵥ idealOut C ψ = idealOut C ψ) →
        IsRecovery M dec →
        RunsWithin (fidOracles p dec acc) P (initConfig (fidInput C S M)) (c * instSize m C ^ k) ∧
        (outLaw (fidOracles p dec acc) P (initConfig (fidInput C S M))
            (c * instSize m C ^ k)).support.Finite ∧
        expectOut (outLaw (fidOracles p dec acc) P (initConfig (fidInput C S M))
            (c * instSize m C ^ k)) decValue = (fOut C p ψ M dec acc : ℂ) := by
  refine ⟨prog, 1000000000, 6, ?_⟩
  intro n m C p S ψ M dec acc hC hS hM _ _
  obtain ⟨G, hrun, hG⟩ := main_dist C hC p S M dec acc
  have hN : 1 ≤ instSize m C := by unfold instSize; omega
  obtain ⟨hSB, hCB⟩ := costBound_poly n m C.length C.size (fidInput C S M).length (instSize m C)
    (by unfold instSize; omega) (by unfold instSize; omega) (by unfold instSize; omega)
    (by unfold instSize; omega) (input_len_bound C S M) hN
  have hR := hrun _ hSB
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rw [hR, PMF.mem_support_bind_iff] at hc
    obtain ⟨e, -, hc⟩ := hc
    rw [PMF.support_map] at hc
    obtain ⟨ω, -, rfl⟩ := hc
    exact ⟨(hG e ω).1, (hG e ω).2.2.trans hCB⟩
  · rw [outLaw, hR]
    refine (Set.finite_range (fun x : FaultConfig n C.length × (Fin (3 * m + 4 * n) → Bool) =>
      output (G x.1 x.2))).subset ?_
    intro l hl
    rw [PMF.support_map] at hl
    obtain ⟨c, hc, rfl⟩ := hl
    rw [PMF.mem_support_bind_iff] at hc
    obtain ⟨e, -, hc⟩ := hc
    rw [PMF.support_map] at hc
    obtain ⟨ω, -, rfl⟩ := hc
    exact ⟨(e, ω), rfl⟩
  · rw [outLaw, hR]
    exact expect_eq C hC p S ψ hS M hM dec acc G (fun e ω => (hG e ω).2.1)
