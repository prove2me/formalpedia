-- Prove2me | solution 1 for OpenProblems.QEDM032.thin_query_beyond
-- status  : ACCEPTED   (disprove)
-- author  : @nirsi_math
-- created : 2026-12-02T19:17:04.866159+00:00
-- url     : https://prove2.me/submissions/a66034b9-c839-4819-9345-8976f67448b6

import Definitions.hex_5a.hex_ac.Def_QED_M032_DS

namespace OpenProblems.QEDM032

lemma memSafe_no_store {prog : List WRInstr} {w B : ℕ} (hB : 0 < B)
    (h : MemSafe prog w B) : ∀ (i a r : ℕ), prog[i]? ≠ some (.store a r) := by
  intro i a r hi
  have h1 := h ⟨i, fun _ => B, fun _ => 0, 0⟩ 1 B (le_refl B)
  have hstep : (wrStep prog w (fun _ => 0)) ⟨i, fun _ => B, fun _ => 0, 0⟩ =
      ⟨i+1, fun _ => B, Function.update (fun _ => 0) B B, 0⟩ := by
    simp [wrStep, hi]
  rw [Function.iterate_one, hstep] at h1
  simp at h1
  omega

lemma step_mem_of_no_store {prog : List WRInstr}
    (h : ∀ (i a r : ℕ), prog[i]? ≠ some (.store a r))
    (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg) :
    (wrStep prog w tape s).mem = s.mem := by
  unfold wrStep
  split
  · rfl
  · rename_i ins hins
    cases ins with
    | store a r => exact absurd hins (h s.pc a r)
    | const d c => rfl
    | load d a => rfl
    | add d a b => rfl
    | sub d a b => rfl
    | mul d a b => rfl
    | div d a b => rfl
    | band d a b => rfl
    | bor d a b => rfl
    | bxor d a b => rfl
    | shl d a b => rfl
    | shr d a b => rfl
    | jmp t => rfl
    | jz a t => rfl
    | jlt a b t => rfl
    | rand d => rfl
    | halt => rfl

lemma mem_eq_of_no_store {prog : List WRInstr}
    (h : ∀ (i a r : ℕ), prog[i]? ≠ some (.store a r))
    (w : ℕ) (tape : ℕ → ℕ) (s : WRCfg) (t : ℕ) :
    ((wrStep prog w tape)^[t] s).mem = s.mem := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (wrStep prog w tape s)).trans (step_mem_of_no_store h w tape s)

lemma mem_zero_of_wrOutput_eq_singleton {s : WRCfg} {z : ℕ}
    (h : wrOutput s = [z]) : s.mem 0 = z := by
  unfold wrOutput at h
  cases hreg : s.reg 0 with
  | zero => simp [hreg] at h
  | succ n =>
    rw [hreg] at h
    simp only [List.range_succ, List.map_append, List.map_singleton] at h
    have hlen := congrArg List.length h
    simp at hlen
    have hn : n = 0 := by omega
    subst hn
    simpa using h

lemma wrPhases_length {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    {xs : List (List ℕ)} {ts : List ℕ} {outs : List (List ℕ)}
    (h : wrPhases prog w tape s xs ts outs) :
    ts.length = xs.length ∧ outs.length = xs.length := by
  induction xs generalizing s ts outs with
  | nil =>
    cases ts with
    | nil =>
      cases outs with
      | nil => simp [wrPhases]
      | cons o os => simp [wrPhases] at h
    | cons t ts =>
      cases outs with
      | nil => simp [wrPhases] at h
      | cons o os => simp [wrPhases] at h
  | cons x xs ih =>
    cases ts with
    | nil =>
      cases outs with
      | nil => simp [wrPhases] at h
      | cons o os => simp [wrPhases] at h
    | cons t ts =>
      cases outs with
      | nil => simp [wrPhases] at h
      | cons o os =>
        simp only [wrPhases] at h
        obtain ⟨_, _, h'⟩ := h
        have := ih h'
        simp [this]

lemma wrPhases_two {prog : List WRInstr} {w : ℕ} {tape : ℕ → ℕ} {s : WRCfg}
    {x y : List ℕ} {ts : List ℕ} {outs : List (List ℕ)}
    (h : wrPhases prog w tape s [x, y] ts outs) :
    ∃ t0 t1 o0 o1, ts = [t0, t1] ∧ outs = [o0, o1] ∧
      WRHalted prog ((wrStep prog w tape)^[t0] (wrFeed s x)) ∧
      wrOutput ((wrStep prog w tape)^[t0] (wrFeed s x)) = o0 ∧
      WRHalted prog ((wrStep prog w tape)^[t1]
        (wrFeed ((wrStep prog w tape)^[t0] (wrFeed s x)) y)) ∧
      wrOutput ((wrStep prog w tape)^[t1]
        (wrFeed ((wrStep prog w tape)^[t0] (wrFeed s x)) y)) = o1 := by
  have hlen := wrPhases_length h
  simp only [List.length_cons, List.length_nil] at hlen
  obtain ⟨t0, t1, rfl⟩ := List.length_eq_two.mp hlen.1
  obtain ⟨o0, o1, rfl⟩ := List.length_eq_two.mp hlen.2
  simp only [wrPhases] at h
  obtain ⟨h1, h2, h3, h4, _⟩ := h
  exact ⟨t0, t1, o0, o1, rfl, rfl, h1, h2, h3, h4⟩

def badX : ℕ → ℕ → ℤ := fun i k => if i = 0 ∧ k = 0 then 1 else 0
def badY : ℕ → ℕ → ℤ := fun k j => if k = 0 ∧ j = 0 then 1 else 0

def badInst (ε : ℝ) (hε : 0 < ε) : ThinInst ε 0 where
  N := 2
  D := 1
  X := badX
  Y := badY
  pairs := [(0,0)]
  hD := by
    constructor
    · norm_num
    · have h : (1:ℝ) ≤ (2:ℝ)^ε := Real.one_le_rpow (by norm_num) (le_of_lt hε)
      simpa using h
  hX := by
    intro i k hi hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [badX]
    split_ifs <;> norm_num
  hY := by
    intro k j hk hj
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [badY]
    split_ifs <;> norm_num
  hP := by
    constructor
    · intro p hp
      simp only [List.mem_singleton] at hp
      subst hp
      norm_num
    · norm_num [Real.sqrt_one]

lemma badInst_prod (ε : ℝ) (hε : 0 < ε) : (badInst ε hε).prod 0 0 = 1 := by
  simp [ThinInst.prod, badInst, badX, badY]

lemma badInst_enc (ε : ℝ) (hε : 0 < ε) :
    (badInst ε hε).enc = [2,1,1,2,0,2,0,0,0] := by
  simp only [ThinInst.enc, badInst, badX, badY, List.range, List.range.loop]
  norm_num [wrInt, wrPairs]

lemma badInst_allWords (ε : ℝ) (hε : 0 < ε) :
    wrAllWords ((ThinQuery ε 0).phases (badInst ε hε)) = [2,1,1,2,0,2,0,0,0,0,0] := by
  have hph : (ThinQuery ε 0).phases (badInst ε hε) = (badInst ε hε).enc :: [[0,0]] := rfl
  rw [hph]
  simp only [wrAllWords, List.foldr_cons, List.foldr_nil, List.append_nil]
  rw [badInst_enc]
  norm_num

theorem not_thinQueryDS_of_pos {ε γp γq : ℝ} (hε : 0 < ε) :
    ¬ ThinQueryDS ε γp γq := by
  intro hds
  obtain ⟨hγp, hγq, hγq', hK⟩ := hds
  obtain ⟨A, C, hwc, hmem, hrun⟩ := hK 0
  let x := badInst ε hε
  let L := wrAllWords ((ThinQuery ε 0).phases x)
  let w := (A.wc + 1) * (Nat.log 2 (L.length + 1) + 1) + 2
  have hL : L = [2,1,1,2,0,2,0,0,0,0,0] := badInst_allWords ε hε
  have hwok : WROK A.wc L w := by
    constructor
    · dsimp [w]
      exact Nat.le_add_right _ 2
    · intro y hy
      have hle : y ≤ 2 := by
        rw [hL] at hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        omega
      have hw2 : 2 ≤ w := by dsimp [w]; omega
      have h2w : 2 < 2 ^ w := by
        calc (2:ℕ) < 2 ^ 2 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw2
      omega
  have hBpos : 0 < 4 * x.enc.length + 100 := by omega
  have hms := hmem x w hwok
  have hnoStore : ∀ (i a r : ℕ), A.prog[i]? ≠ some (.store a r) :=
    memSafe_no_store hBpos hms
  obtain ⟨ts, outs, hph, ht1, ht2, hcorr⟩ := hrun x w hwok
  obtain ⟨t0, t1, o0, o1, rfl, rfl, hHalt0, hout0, hHalt1, hout1⟩ :=
    wrPhases_two (x := x.enc) (y := [0,0]) hph
  have ho1 : o1 = [2] := by
    have h := hcorr
    simp only [ThinQuery, List.drop_succ_cons, List.drop_zero, badInst,
      List.map_cons, List.map_nil] at h
    have hh : o1 = [wrInt ((badInst ε hε).prod 0 0)] := List.singleton_inj.mp h
    rw [hh]
    simp [badInst_prod, wrInt]
  rw [ho1] at hout1
  set s1 := (wrStep A.prog w (fun _ => 0))^[t0] (wrFeed (wrInit w []) x.enc) with hs1
  have hmem0 : ((wrStep A.prog w (fun _ => 0))^[t1] (wrFeed s1 [0,0])).mem 0 = 2 :=
    mem_zero_of_wrOutput_eq_singleton hout1
  have hmeminv : ((wrStep A.prog w (fun _ => 0))^[t1] (wrFeed s1 [0,0])).mem =
      (wrFeed s1 [0,0]).mem :=
    mem_eq_of_no_store hnoStore w (fun _ => 0) _ t1
  rw [hmeminv] at hmem0
  have hzero : (wrFeed s1 [0,0]).mem 0 = 0 := by
    simp [wrFeed]
  omega

theorem not_thin_query_beyond :
    ¬ (∃ ε γp γq : ℝ,
      Real.log 4 / (5 * Real.log 5) < ε ∧ ε < 1 / 2 ∧ ThinQueryDS ε γp γq) := by
  rintro ⟨ε, γp, γq, hwall, hhalf, hds⟩
  have hε : 0 < ε := by
    have hwallpos : 0 < Real.log 4 / (5 * Real.log 5) := by positivity
    linarith
  exact not_thinQueryDS_of_pos hε hds

end OpenProblems.QEDM032

/-- Disproof of the target: `MemSafe` quantifies over all configurations, so any program
containing a `store` violates it; the data structure must store to produce its answers. -/
theorem solution :
    ¬ (∃ ε γp γq : ℝ,
      Real.log 4 / (5 * Real.log 5) < ε ∧ ε < 1 / 2 ∧
        OpenProblems.QEDM032.ThinQueryDS ε γp γq) :=
  OpenProblems.QEDM032.not_thin_query_beyond
