-- Prove2me | solution 1 for Makespan3.six_job_lower
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-28T22:34:58.991642+00:00
-- url     : https://prove2.me/submissions/0564c8f4-e2d6-49b9-b1b8-3b33b6b28c37

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_4a.hex_8a.Thm_Makespan3_runs_exist
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Makespan3

namespace Makespan3.SixJobProof

theorem pending_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).pending = s.pending.erase e.job := rfl

theorem ready_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n)
    (m : Machine) : (afterDispatch r I s e).ready m =
      if m = e.machine then finish I e else s.ready m := rfl

theorem lock_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).lockEnd =
      e.time + r n I s.count (component s e.time) e.time e.job * I.size e.job := rfl

theorem history_after {n : ℕ} (r : LockRule) (I : Instance n) (s : State n) (e : Event n) :
    (afterDispatch r I s e).history = e :: component s e.time := rfl

theorem exec_cons {n : ℕ} {r : LockRule} {I : Instance n} {s : State n}
    {es : List (Event n)} (h : Execution r I s es) (hp : s.pending ≠ []) :
    ∃ e es', es = e :: es' ∧ LegalChoice I s e ∧ Execution r I (afterDispatch r I s e) es' := by
  cases h with
  | done hd => exact absurd hd hp
  | step c rest => exact ⟨_, _, rfl, c, rest⟩

theorem component_initial {n : ℕ} (t : ℝ) : component (initial n) t = [] := by
  unfold component
  split_ifs <;> rfl

/-- If some machine is still busy at `t`, the busy component is kept. -/
theorem component_keep {n : ℕ} (s : State n) (t : ℝ) (m : Machine) (hm : t ≤ s.ready m) :
    component s t = s.history := by
  unfold component
  rw [if_neg]
  intro hall
  exact absurd (hall m) (not_lt.2 hm)

theorem twoRate_nil {n : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (k : ℕ) (t : ℝ)
    (j : Fin n) (hj : 0 < I.size j) : twoRate g A L n I k [] t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨h1, -⟩
  simp at h1
  linarith

/-- A single earlier job of volume below `3x/4` fails the volume test. -/
theorem twoRate_single {n : ℕ} (g : Guard) (A L : ℝ) (I : Instance n) (k : ℕ) (t : ℝ)
    (e : Event n) (j : Fin n) (hj : I.size e.job < 3 * I.size j / 4) :
    twoRate g A L n I k [e] t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨h1, -⟩
  simp at h1
  linarith

/-- An earlier job longer than `7x/10` fails the history guard's size test. -/
theorem twoRate_long {n : ℕ} (A L : ℝ) (I : Instance n) (k : ℕ) (h : List (Event n)) (t : ℝ)
    (e : Event n) (he : e ∈ h) (j : Fin n) (hj : 7 * I.size j / 10 < I.size e.job) :
    twoRate .history A L n I k h t j = A := by
  unfold twoRate
  rw [if_neg]
  rintro ⟨-, h2, -⟩
  have := h2 e he (Or.inl rfl)
  linarith

theorem fin3_succ_ne : ∀ a : Fin 3, a ≠ a + 1 := by decide

theorem fin3_third : ∀ a b : Fin 3, a ≠ b → ∃ c, c ≠ a ∧ c ≠ b := by decide

theorem fin3_cover : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d = a ∨ d = b ∨ d = c := by
  decide

/-- Sizes `x, x` at `0`; `b, y` at `ε`; `Z, Z` at `x + ε`. -/
noncomputable def inst (x b y Z ε : ℝ) : Instance 6 where
  release := ![0, 0, ε, ε, x + ε, x + ε]
  size := ![x, x, b, y, Z, Z]


theorem trace (A L x b y Z ε : ℝ) (hA0 : 0 < A) (hA1 : A < 1) (hε0 : 0 < ε)
    (hεAx : ε ≤ A*x) (hxpos : 0 < x) (hbpos : 0 < b) (hypos : 0 < y) (hZpos : 0 < Z)
    (hAxpos : 0 < A*x) (hAxx : A*x < x) (hAxb0 : 0 ≤ A*(x+b)) (hεAxb : ε ≤ A*(x+b))
    (hAx : A*x + b = 2*x) (hAxby : A*(x+b) + y = 2*x) (hAx1 : A*(x+1) ≤ x)
    (hAxb_lt : A*(x+b) < x) (hxb : x < b) (hxy : x < y) (hyb : y < b) (hx34 : x < 3*b/4)
    (hy7 : 7*y/10 < b) (hx7 : 7*x/10 < b) (hZ7' : 7*Z/10 < b) (hy : y = 1 - b)
    (hεx : ε ≤ x) (hxAx : x + A*x ≤ 2*x) (hAZ : 0 ≤ A*Z) :
    ∀ es, Runs (twoRate .history A L) (inst x b y Z ε) es →
      ∃ e ∈ es, 2*x + A*Z + Z ≤ finish (inst x b y Z ε) e := by
  intro es hes
  set I := inst x b y Z ε with hI
  have r0 : I.release 0 = 0 := rfl
  have r1 : I.release 1 = 0 := rfl
  have r2 : I.release 2 = ε := rfl
  have r3 : I.release 3 = ε := rfl
  have r4 : I.release 4 = x + ε := rfl
  have r5 : I.release 5 = x + ε := rfl
  have z0 : I.size 0 = x := rfl
  have z1 : I.size 1 = x := rfl
  have z2 : I.size 2 = b := rfl
  have z3 : I.size 3 = y := rfl
  have z4 : I.size 4 = Z := rfl
  have z5 : I.size 5 = Z := rfl
  have hall6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  have hrel_nn : ∀ j : Fin 6, 0 ≤ I.release j := by
    intro j
    rcases hall6 j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0]
    · rw [r1]
    · rw [r2]; exact hε0.le
    · rw [r3]; exact hε0.le
    · rw [r4]; linarith
    · rw [r5]; linarith
  have hsz : ∀ j : Fin 6, 0 < I.size j := by
    intro j
    rcases hall6 j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [z0]; exact hxpos
    · rw [z1]; exact hxpos
    · rw [z2]; exact hbpos
    · rw [z3]; exact hypos
    · rw [z4]; exact hZpos
    · rw [z5]; exact hZpos
  ------------------------------------------------------------------
  -- dispatch 1: job 0 at time 0
  obtain ⟨e1, es1, rfl, c1, x1⟩ := exec_cons hes (by decide)
  have ht1 : e1.time = 0 := by
    have h1 := c1.earliest 0 (by decide) 0
    have h2 := c1.released
    have h3 := hrel_nn e1.job
    simp only [initial, r0, max_self] at h1
    linarith
  have hj1 : e1.job = 0 := by
    rcases hall6 e1.job with h | h | h | h | h | h
    · exact h
    · have := c1.tieOrder 0 (by decide) (by rw [r0, ht1]) (by rw [h, z0, z1])
      rw [h] at this
      exact absurd this (by decide)
    all_goals
      have := c1.released
      first
      | (rw [h, r2, ht1] at this; linarith)
      | (rw [h, r3, ht1] at this; linarith)
      | (rw [h, r4, ht1] at this; linarith)
      | (rw [h, r5, ht1] at this; linarith)
  set s1 := afterDispatch (twoRate .history A L) I (initial 6) e1 with hs1
  have hlock1 : s1.lockEnd = A*x := by
    rw [hs1, lock_after, component_initial, twoRate_nil _ A L I _ _ _ (hsz _), hj1, ht1, z0]
    ring
  have hready1 : ∀ m, s1.ready m = if m = e1.machine then x else 0 := by
    intro m
    rw [hs1, ready_after]
    simp only [finish, ht1, hj1, z0, zero_add, initial]
  have hhist1 : s1.history = [e1] := by
    rw [hs1, history_after, component_initial]
  have hpend1 : s1.pending = (List.finRange 6).erase 0 := by
    rw [hs1, pending_after, hj1]; rfl
  ------------------------------------------------------------------
  -- dispatch 2: job 2 (size b) at time Ax on a second machine
  obtain ⟨e2, es2, rfl, c2, x2⟩ := exec_cons x1 (by rw [hpend1]; decide)
  obtain ⟨m', hm'⟩ : ∃ m' : Machine, m' ≠ e1.machine := by
    obtain ⟨c, hc, -⟩ := fin3_third e1.machine (e1.machine + 1) (fin3_succ_ne _)
    exact ⟨c, hc⟩
  have ht2 : e2.time = A*x := by
    have hlo := hlock1 ▸ c2.lockExpired
    have h1 := c2.earliest 2 (by rw [hpend1]; decide) m'
    rw [r2, hready1, if_neg hm', hlock1, max_eq_right hAxpos.le,
      max_eq_right hεAx] at h1
    linarith
  have hj2 : e2.job = 2 := by
    have hmem := c2.pending
    rw [hpend1] at hmem
    have hall : ∀ j : Fin 6, j ∈ (List.finRange 6).erase 0 →
        j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    have hl := c2.longest 2 (by rw [hpend1]; decide) (by rw [r2, ht2]; exact hεAx)
    rcases hall _ hmem with h | h | h | h | h
    · rw [h, z2, z1] at hl; linarith
    · exact h
    · rw [h, z2, z3] at hl; linarith
    · have := c2.released; rw [h, r4, ht2] at this; linarith
    · have := c2.released; rw [h, r5, ht2] at this; linarith
  have hm12 : e2.machine ≠ e1.machine := by
    intro hm
    have := c2.machineReady
    rw [hready1, if_pos hm, ht2] at this
    linarith
  have hcomp2 : component s1 e2.time = [e1] := by
    rw [component_keep s1 e2.time e1.machine (by rw [hready1, if_pos rfl, ht2]; linarith),
      hhist1]
  set s2 := afterDispatch (twoRate .history A L) I s1 e2 with hs2
  have hlock2 : s2.lockEnd = A*(x+b) := by
    rw [hs2, lock_after, hcomp2,
      twoRate_single _ A L I _ _ e1 _ (by rw [hj1, hj2, z0, z2]; exact hx34), ht2, hj2, z2]
    ring
  have hready2 : ∀ m, s2.ready m = if m = e2.machine then 2*x else s1.ready m := by
    intro m
    rw [hs2, ready_after]
    simp only [finish, ht2, hj2, z2]
    rw [hAx]
  have hhist2 : s2.history = [e2, e1] := by
    rw [hs2, history_after, hcomp2]
  have hpend2 : s2.pending = ((List.finRange 6).erase 0).erase 2 := by
    rw [hs2, pending_after, hpend1, hj2]
  ------------------------------------------------------------------
  -- dispatch 3: job 3 (size y) at time A(x+b) on the third machine
  obtain ⟨e3, es3, rfl, c3, x3⟩ := exec_cons x2 (by rw [hpend2]; decide)
  obtain ⟨m3, hm31, hm32⟩ := fin3_third e1.machine e2.machine (Ne.symm hm12)
  have hlo3 := hlock2 ▸ c3.lockExpired
  have ht3 : e3.time = A*(x+b) := by
    have h1 := c3.earliest 3 (by rw [hpend2]; decide) m3
    rw [r3, hready2, if_neg hm32, hready1, if_neg hm31, hlock2] at h1
    have hpos : 0 ≤ A*(x+b) := by linarith
    rw [max_eq_right hpos, max_eq_right (by linarith : ε ≤ A*(x+b))] at h1
    linarith
  have hj3 : e3.job = 3 := by
    have hmem := c3.pending
    rw [hpend2] at hmem
    have hall : ∀ j : Fin 6, j ∈ ((List.finRange 6).erase 0).erase 2 →
        j = 1 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
    have hl := c3.longest 3 (by rw [hpend2]; decide) (by rw [r3, ht3]; linarith)
    rcases hall _ hmem with h | h | h | h
    · rw [h, z3, z1] at hl; linarith
    · exact h
    · have := c3.released; rw [h, r4, ht3] at this; linarith
    · have := c3.released; rw [h, r5, ht3] at this; linarith
  have hm3 : e3.machine ≠ e1.machine ∧ e3.machine ≠ e2.machine := by
    have hr := c3.machineReady
    constructor
    · intro hm
      rw [hready2, if_neg (hm ▸ Ne.symm hm12), hm, hready1, if_pos rfl, ht3] at hr
      linarith
    · intro hm
      rw [hready2, if_pos hm, ht3] at hr
      linarith
  have hcomp3 : component s2 e3.time = [e2, e1] := by
    rw [component_keep s2 e3.time e1.machine
      (by rw [hready2, if_neg (Ne.symm hm12), hready1, if_pos rfl, ht3]; linarith), hhist2]
  set s3 := afterDispatch (twoRate .history A L) I s2 e3 with hs3
  have hlock3 : s3.lockEnd = A*(x+1) := by
    rw [hs3, lock_after, hcomp3,
      twoRate_long A L I _ _ _ e2 (by simp) _ (by rw [hj2, hj3, z2, z3]; exact hy7), ht3, hj3,
      z3, hy]
    ring
  have hready3 : ∀ m, s3.ready m = if m = e3.machine then 2*x else s2.ready m := by
    intro m
    rw [hs3, ready_after]
    simp only [finish, ht3, hj3, z3]
    rw [hAxby]
  have hhist3 : s3.history = [e3, e2, e1] := by
    rw [hs3, history_after, hcomp3]
  have hpend3 : s3.pending = (((List.finRange 6).erase 0).erase 2).erase 3 := by
    rw [hs3, pending_after, hpend2, hj3]
  have hr3_1 : s3.ready e1.machine = x := by
    rw [hready3, if_neg (Ne.symm hm3.1), hready2, if_neg (Ne.symm hm12), hready1, if_pos rfl]
  have hr3_2 : s3.ready e2.machine = 2*x := by
    rw [hready3, if_neg (Ne.symm hm3.2), hready2, if_pos rfl]
  have hr3_3 : s3.ready e3.machine = 2*x := by
    rw [hready3, if_pos rfl]
  ------------------------------------------------------------------
  -- dispatch 4: job 1 at time x on the first machine
  obtain ⟨e4, es4, rfl, c4, x4⟩ := exec_cons x3 (by rw [hpend3]; decide)
  have hup4 : e4.time ≤ x := by
    have h1 := c4.earliest 1 (by rw [hpend3]; decide) e1.machine
    rw [r1, hr3_1, hlock3, max_eq_left hAx1, max_eq_right hxpos.le] at h1
    exact h1
  have hm4 : e4.machine = e1.machine := by
    have hr := c4.machineReady
    rcases fin3_cover _ _ _ e4.machine (Ne.symm hm12) hm3.1 hm3.2 with h | h | h
    · exact h
    · rw [h, hr3_2] at hr; linarith
    · rw [h, hr3_3] at hr; linarith
  have ht4 : e4.time = x := by
    have hr := c4.machineReady
    rw [hm4, hr3_1] at hr
    linarith
  have hj4 : e4.job = 1 := by
    have hmem := c4.pending
    rw [hpend3] at hmem
    have hall : ∀ j : Fin 6, j ∈ (((List.finRange 6).erase 0).erase 2).erase 3 →
        j = 1 ∨ j = 4 ∨ j = 5 := by decide
    rcases hall _ hmem with h | h | h
    · exact h
    · have := c4.released; rw [h, r4, ht4] at this; linarith
    · have := c4.released; rw [h, r5, ht4] at this; linarith
  have hcomp4 : component s3 e4.time = [e3, e2, e1] := by
    rw [component_keep s3 e4.time e1.machine (by rw [hr3_1, ht4]), hhist3]
  set s4 := afterDispatch (twoRate .history A L) I s3 e4 with hs4
  have hlock4 : s4.lockEnd = x + A*x := by
    rw [hs4, lock_after, hcomp4,
      twoRate_long A L I _ _ _ e2 (by simp) _ (by rw [hj2, hj4, z2, z1]; exact hx7), ht4, hj4,
      z1]
  have hready4 : ∀ m, s4.ready m = 2*x := by
    intro m
    rw [hs4, ready_after]
    have hf : finish I e4 = 2*x := by
      simp only [finish, ht4, hj4, z1]; ring
    rcases fin3_cover _ _ _ m (Ne.symm hm12) hm3.1 hm3.2 with h | h | h
    · rw [if_pos (h.trans hm4.symm), hf]
    · rw [if_neg (by rw [h, hm4]; exact hm12), h, hr3_2]
    · rw [if_neg (by rw [h, hm4]; exact hm3.1), h, hr3_3]
  have hhist4 : s4.history = [e4, e3, e2, e1] := by
    rw [hs4, history_after, hcomp4]
  have hpend4 : s4.pending = ((((List.finRange 6).erase 0).erase 2).erase 3).erase 1 := by
    rw [hs4, pending_after, hpend3, hj4]
  have hlateZ : ∀ j : Fin 6, j ∈ ((((List.finRange 6).erase 0).erase 2).erase 3).erase 1 →
      I.size j = Z := by
    have hall : ∀ j : Fin 6, j ∈ ((((List.finRange 6).erase 0).erase 2).erase 3).erase 1 →
        j = 4 ∨ j = 5 := by decide
    intro j hj
    rcases hall j hj with h | h
    · rw [h, z4]
    · rw [h, z5]
  ------------------------------------------------------------------
  -- dispatch 5: a job of size Z at time 2x, with a long lock
  obtain ⟨e5, es5, rfl, c5, x5⟩ := exec_cons x4 (by rw [hpend4]; decide)
  have ht5 : 2*x ≤ e5.time := by
    have hr := c5.machineReady
    rw [hready4] at hr
    exact hr
  have hz5 : I.size e5.job = Z := hlateZ _ (hpend4 ▸ c5.pending)
  have hcomp5 : component s4 e5.time = [e4, e3, e2, e1] := by
    have hup5 : e5.time ≤ 2*x := by
      have h1 := c5.earliest 4 (by rw [hpend4]; decide) 0
      rw [r4, hready4, hlock4, max_eq_left (by linarith : x + A*x ≤ 2*x),
        max_eq_right (by linarith : x + ε ≤ 2*x)] at h1
      exact h1
    rw [component_keep s4 e5.time 0 (by rw [hready4]; exact hup5), hhist4]
  set s5 := afterDispatch (twoRate .history A L) I s4 e5 with hs5
  have hlock5 : 2*x + A*Z ≤ s5.lockEnd := by
    rw [hs5, lock_after, hcomp5,
      twoRate_long A L I _ _ _ e2 (by simp) _ (by rw [hj2, hz5, z2]; exact hZ7'), hz5]
    linarith
  have hpend5 : s5.pending ≠ [] := by
    rw [hs5, pending_after, hpend4]
    have hall : ∀ j : Fin 6, j ∈ ((((List.finRange 6).erase 0).erase 2).erase 3).erase 1 →
        (((((List.finRange 6).erase 0).erase 2).erase 3).erase 1).erase j ≠ [] := by decide
    exact hall _ (hpend4 ▸ c5.pending)
  ------------------------------------------------------------------
  -- dispatch 6: the other job of size Z, after the lock
  obtain ⟨e6, es6, rfl, c6, -⟩ := exec_cons x5 hpend5
  have hz6 : I.size e6.job = Z := by
    have hmem := c6.pending
    rw [hs5, pending_after] at hmem
    exact hlateZ _ (hpend4 ▸ List.mem_of_mem_erase hmem)
  have ht6 : 2*x + A*Z ≤ e6.time := le_trans hlock5 c6.lockExpired
  refine ⟨e6, by simp, ?_⟩
  unfold finish
  rw [hz6]
  linarith

/-- The offline queues `(x, Z), (x, Z), (b, y)` meet the deadline `1 + ε`. -/
theorem offline (x b y Z ε : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hε0 : 0 ≤ ε) (hy : y = 1 - b) (hZ : Z = 1 - x - ε) :
    OfflineBy (inst x b y Z ε) (1 + ε) := by
  have hall6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  have r0 : (inst x b y Z ε).release 0 = 0 := rfl
  have r1 : (inst x b y Z ε).release 1 = 0 := rfl
  have r2 : (inst x b y Z ε).release 2 = ε := rfl
  have r3 : (inst x b y Z ε).release 3 = ε := rfl
  have r4 : (inst x b y Z ε).release 4 = x + ε := rfl
  have r5 : (inst x b y Z ε).release 5 = x + ε := rfl
  have z0 : (inst x b y Z ε).size 0 = x := rfl
  have z1 : (inst x b y Z ε).size 1 = x := rfl
  have z2 : (inst x b y Z ε).size 2 = b := rfl
  have z3 : (inst x b y Z ε).size 3 = y := rfl
  have z4 : (inst x b y Z ε).size 4 = Z := rfl
  have z5 : (inst x b y Z ε).size 5 = Z := rfl
  let st : Fin 6 → ℝ := ![0, 0, ε, ε + b, x + ε, x + ε]
  let mc : Fin 6 → Machine := ![0, 1, 2, 2, 0, 1]
  have s0 : st 0 = 0 := rfl
  have s1 : st 1 = 0 := rfl
  have s2 : st 2 = ε := rfl
  have s3 : st 3 = ε + b := rfl
  have s4 : st 4 = x + ε := rfl
  have s5 : st 5 = x + ε := rfl
  refine ⟨⟨st, mc⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    show (inst x b y Z ε).release i ≤ st i
    rcases hall6 i with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0, s0]
    · rw [r1, s1]
    · rw [r2, s2]
    · rw [r3, s3]; linarith
    · rw [r4, s4]
    · rw [r5, s5]
  · intro i j hij hm
    change mc i = mc j at hm
    show st i + (inst x b y Z ε).size i ≤ st j ∨ st j + (inst x b y Z ε).size j ≤ st i
    rcases hall6 i with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hall6 j with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd hm (by decide)
      | skip
    · left; rw [s0, z0, s4]; linarith
    · left; rw [s1, z1, s5]; linarith
    · left; rw [s2, z2, s3]
    · right; rw [s2, z2, s3]
    · right; rw [s0, z0, s4]; linarith
    · right; rw [s1, z1, s5]; linarith
  · intro i
    show st i + (inst x b y Z ε).size i ≤ 1 + ε
    rcases hall6 i with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [s0, z0]; linarith
    · rw [s1, z1]; linarith
    · rw [s2, z2]; linarith
    · rw [s3, z3, hy]; linarith
    · rw [s4, z4, hZ]; linarith
    · rw [s5, z5, hZ]; linarith

end Makespan3.SixJobProof

open Makespan3.SixJobProof in
theorem solution (A L : ℝ) (h : Admissible A L) (h1 : 19/100 ≤ A) (h2 : A ≤ 9/40) :
    ForcedLower (twoRate .history A L) (1 + A + (1-A)/(2-A)^2) := by
  obtain ⟨hL, hLA, hA1⟩ := h
  have h2A : 0 < 2 - A := by linarith
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1/(2-A) := ⟨_, rfl⟩
  have hbA : (2 - A) * b = 1 := by rw [hb]; field_simp
  have hAb : A * b = 2*b - 1 := by linarith
  have hb_lo : 100/181 ≤ b := by rw [hb, le_div_iff₀ h2A]; linarith
  have hb_hi : b ≤ 40/71 := by rw [hb, div_le_iff₀ h2A]; linarith
  have hbpos : 0 < b := by linarith
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = b*b := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 - b := ⟨_, rfl⟩
  have hq : 1 + A + (1-A)/(2-A)^2 = 2*x + (1+A)*(1-x) := by
    have : (1-A)/(2-A)^2 = (1-A)*(b*b) := by rw [hb]; field_simp
    rw [this, hx]; ring
  rw [hq]
  have hxpos : 0 < x := by rw [hx]; positivity
  have hAx : A*x + b = 2*x := by rw [hx]; nlinarith
  have hAxby : A*(x+b) + y = 2*x := by rw [hx, hy]; nlinarith
  have hAx1 : A*(x+1) ≤ x := by
    have hA : A = 2 - 1/b := by rw [hb]; field_simp; ring
    have hnum : b*b*b - b*b + 2*b - 1 ≤ 0 := by nlinarith
    have : A*(x+1) - x = (b*b*b - b*b + 2*b - 1)/b := by
      rw [hA, hx]; field_simp; ring
    have : (b*b*b - b*b + 2*b - 1)/b ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hbpos.le
    linarith
  have hAxb_lt : A*(x+b) < x := by rw [hx]; nlinarith
  have hxb : x < b := by rw [hx]; nlinarith
  have hxy : x < y := by rw [hx, hy]; nlinarith
  have hyb : y < b := by rw [hy]; linarith
  have hx34 : x < 3*b/4 := by rw [hx]; nlinarith
  have hy7 : 7*y/10 < b := by rw [hy]; linarith
  have hx7 : 7*x/10 < b := by linarith
  have hZ7 : 7*(1-x)/10 < b := by rw [hx]; nlinarith
  have hx_hi : x < 1/3 := by rw [hx]; nlinarith
  have hA0 : 0 < A := by linarith
  have hAxpos : 0 < A*x := mul_pos hA0 hxpos
  have hAxx : A*x < x := by nlinarith
  have hAxb0 : 0 ≤ A*(x+b) := by positivity
  have hypos : 0 < y := by linarith
  intro ρ hρ
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 2*x + (1+A)*(1-x) := ⟨_, rfl⟩
  rw [← hU] at hρ
  have hden : 0 < 2*(2 + |ρ|) := by positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (A*x) ((U - ρ)/(2*(2 + |ρ|))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min hAxpos (div_pos (by linarith) hden)
  have hεAx : ε ≤ A*x := by rw [hε]; exact min_le_left _ _
  have hερ : ε ≤ (U - ρ)/(2*(2 + |ρ|)) := by rw [hε]; exact min_le_right _ _
  have hεx : ε ≤ x := by linarith
  have hεAxb : ε ≤ A*(x+b) := by nlinarith
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = 1 - x - ε := ⟨_, rfl⟩
  have hZpos : 0 < Z := by rw [hZ]; linarith
  have hZ7' : 7*Z/10 < b := by rw [hZ]; linarith
  have hAZ : 0 ≤ A*Z := by positivity
  have hxAx : x + A*x ≤ 2*x := by linarith
  have hall6 : ∀ j : Fin 6, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by decide
  have r0 : (inst x b y Z ε).release 0 = 0 := rfl
  have r1 : (inst x b y Z ε).release 1 = 0 := rfl
  have r2 : (inst x b y Z ε).release 2 = ε := rfl
  have r3 : (inst x b y Z ε).release 3 = ε := rfl
  have r4 : (inst x b y Z ε).release 4 = x + ε := rfl
  have r5 : (inst x b y Z ε).release 5 = x + ε := rfl
  have z0 : (inst x b y Z ε).size 0 = x := rfl
  have z1 : (inst x b y Z ε).size 1 = x := rfl
  have z2 : (inst x b y Z ε).size 2 = b := rfl
  have z3 : (inst x b y Z ε).size 3 = y := rfl
  have z4 : (inst x b y Z ε).size 4 = Z := rfl
  have z5 : (inst x b y Z ε).size 5 = Z := rfl
  have hvalid : Valid (inst x b y Z ε) := by
    refine ⟨by norm_num, fun j => ?_⟩
    rcases hall6 j with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [r0, z0]; exact ⟨le_refl 0, hxpos⟩
    · rw [r1, z1]; exact ⟨le_refl 0, hxpos⟩
    · rw [r2, z2]; exact ⟨hε0.le, hbpos⟩
    · rw [r3, z3]; exact ⟨hε0.le, hypos⟩
    · rw [r4, z4]; constructor <;> linarith
    · rw [r5, z5]; constructor <;> linarith
  refine ⟨6, inst x b y Z ε, 1 + ε, hvalid, ?_, Makespan3.runs_exist _ 6 _ hvalid, ?_⟩
  · exact offline x b y Z ε hxpos.le (by linarith) hbpos.le (by linarith) hε0.le hy hZ
  · intro es hes
    obtain ⟨e, he, hfe⟩ := trace A L x b y Z ε hA0 hA1 hε0 hεAx hxpos hbpos hypos hZpos hAxpos
      hAxx hAxb0 hεAxb hAx hAxby hAx1 hAxb_lt hxb hxy hyb hx34 hy7 hx7 hZ7' hy hεx hxAx hAZ
      es hes
    refine ⟨e, he, lt_of_lt_of_le ?_ hfe⟩
    -- `2x + (1+A) Z = U - (1+A) ε > ρ (1 + ε)`
    have hkey : ε * (2 + |ρ|) ≤ (U - ρ)/2 := by
      have := mul_le_mul_of_nonneg_right hερ (by positivity : (0:ℝ) ≤ 2*(2 + |ρ|))
      rw [div_mul_cancel₀ _ (ne_of_gt hden)] at this
      linarith
    have hρabs : ρ ≤ |ρ| := le_abs_self ρ
    have h3 : ε * (1 + A + ρ) ≤ ε * (2 + |ρ|) := by
      apply mul_le_mul_of_nonneg_left _ hε0.le
      linarith
    have hid : 2*x + A*Z + Z - ρ*(1+ε) = (U - ρ) - ε*(1 + A + ρ) := by
      rw [hZ, hU]; ring
    have hpos : 0 < U - ρ := by linarith
    linarith
