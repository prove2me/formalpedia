-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.solver_substitution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:17:36.57616+00:00
-- url     : https://prove2.me/submissions/bba10936-2c97-4c59-bb25-b5dfb5d18712

import Mathlib
import Definitions.hex_27.hex_88.Def_DirectedGlobalMincut_Sampling_IntegerReduction

open DirectedGlobalMincut.Sampling

namespace SUB
open CongruencyTU

section machine
variable {P : Program} {O : Oracle} {c : ℕ → Bool} {s : State}

lemma step_of_halted (h : isHalted P s = true) : step P O c s = s := by
  unfold isHalted at h
  rcases hp : P[s.pc]? with _ | i
  · simp only [step, hp]
  · rw [hp] at h
    cases i <;> simp_all [step]

lemma isHalted_iff : isHalted P s = true ↔ (P[s.pc]? = none ∨ P[s.pc]? = some .halt) := by
  unfold isHalted
  rcases hp : P[s.pc]? with _ | i
  · simp
  · cases i <;> simp

lemma step_cost_mono : s.cost ≤ (step P O c s).cost := by
  rcases hp : P[s.pc]? with _ | i
  · simp only [step, hp, le_refl]
  · cases i <;> simp [step, hp, State.setNext] <;> omega

lemma step_coin_le (h : s.coinsRead ≤ s.cost) :
    (step P O c s).coinsRead ≤ (step P O c s).cost := by
  rcases hp : P[s.pc]? with _ | i
  · simp only [step, hp]; exact h
  · cases i <;> simp [step, hp, State.setNext] <;> omega

lemma step_cost_nonquery (hq : ∀ a, P[s.pc]? ≠ some (.query a)) :
    (step P O c s).cost = s.cost + (if isHalted P s then 0 else 1) := by
  unfold isHalted
  rcases hp : P[s.pc]? with _ | i
  · simp [step, hp]
  · cases i <;> simp_all [step, State.setNext]

lemma step_coins_congr {c' : ℕ → Bool}
    (h : ∀ d, P[s.pc]? = some (.coin d) → c s.coinsRead = c' s.coinsRead) :
    step P O c s = step P O c' s := by
  rcases hp : P[s.pc]? with _ | i
  · simp only [step, hp]
  · cases i <;> simp_all [step]

lemma step_coin_reads {d : ℕ} (hp : P[s.pc]? = some (.coin d)) :
    (step P O c s).coinsRead = s.coinsRead + 1 := by
  simp [step, hp, State.setNext]

def Eqv (s s' : State) : Prop := s.pc = s'.pc ∧ s.reg = s'.reg ∧ s.coinsRead = s'.coinsRead

lemma step_eqv {O' : Oracle} {s' : State} (he : Eqv s s')
    (hq : ∀ a, P[s.pc]? ≠ some (.query a)) :
    Eqv (step P O c s) (step P O' c s') := by
  obtain ⟨h1, h2, h3⟩ := he
  have hq' : ∀ a, P[s'.pc]? ≠ some (.query a) := by rw [← h1]; exact hq
  rcases hp : P[s.pc]? with _ | i
  · have hp' : P[s'.pc]? = none := by rw [← h1]; exact hp
    simp only [step, hp, hp']; exact ⟨h1, h2, h3⟩
  · have hp' : P[s'.pc]? = some i := by rw [← h1]; exact hp
    cases i <;> simp_all [step, State.setNext, Eqv]

end machine

section runs
variable {P : Program} {O : Oracle} {c : ℕ → Bool} {I : List ℤ}

lemma run_succ (t : ℕ) : run P O c I (t + 1) = step P O c (run P O c I t) := rfl

lemma run_cost_mono {t t' : ℕ} (h : t ≤ t') : (run P O c I t).cost ≤ (run P O c I t').cost := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact ih.trans step_cost_mono

lemma run_coin_le (t : ℕ) : (run P O c I t).coinsRead ≤ (run P O c I t).cost := by
  induction t with
  | zero => simp [run, initState]
  | succ t ih => exact step_coin_le ih

lemma run_stable {t : ℕ} (h : isHalted P (run P O c I t) = true) :
    ∀ t', t ≤ t' → run P O c I t' = run P O c I t := by
  intro t' ht
  induction ht with
  | refl => rfl
  | step _ ih =>
    rw [run_succ, ih]; exact step_of_halted h

lemma run_coins_congr {c' : ℕ → Bool} {M : ℕ} (hc : ∀ i < M, c i = c' i)
    (hcost : (run P O c I M).cost ≤ M) : ∀ t ≤ M, run P O c I t = run P O c' I t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    rw [run_succ, run_succ, ← ih (by omega)]
    apply step_coins_congr
    intro d hd
    apply hc
    have h1 := step_coin_reads (O := O) (c := c) hd
    have h2 := run_coin_le (P := P) (O := O) (c := c) (I := I) (t + 1)
    have h3 := run_cost_mono (P := P) (O := O) (c := c) (I := I) ht
    rw [run_succ] at h2 h3
    omega

end runs

section frac

lemma card_init (B : ℕ) (Q : (Fin B → Bool) → Prop) [DecidablePred Q] :
    (Finset.univ.filter (fun c : Fin (B + 1) → Bool => Q (Fin.init c))).card =
      2 * (Finset.univ.filter Q).card := by
  rw [Finset.card_filter, Finset.card_filter]
  rw [← (Fin.snocEquiv (fun _ : Fin (B + 1) => Bool)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.snocEquiv]
  simp [Fin.init_snoc]

lemma frac_succ {M B : ℕ} (hMB : M ≤ B) (G : (ℕ → Bool) → Prop)
    (hG : ∀ c c' : ℕ → Bool, (∀ i < M, c i = c' i) → (G c ↔ G c')) :
    successFraction (B + 1) G = successFraction B G := by
  classical
  unfold successFraction
  have h1 : (Finset.univ.filter (fun c : Fin (B + 1) → Bool => G (extendCoins c))).card =
      (Finset.univ.filter (fun c : Fin (B + 1) → Bool =>
        (fun d : Fin B → Bool => G (extendCoins d)) (Fin.init c))).card := by
    congr 1
    apply Finset.filter_congr
    intro c _
    apply hG
    intro i hi
    have hiB : i < B := by omega
    simp [extendCoins, hiB, Nat.lt_succ_of_lt hiB, Fin.init]
  have h2 := card_init B (fun d : Fin B → Bool => G (extendCoins d))
  convert_to ((Finset.univ.filter (fun c : Fin (B + 1) → Bool => G (extendCoins c))).card : ℝ)
      / 2 ^ (B + 1) = ((Finset.univ.filter (fun c : Fin B → Bool => G (extendCoins c))).card : ℝ)
      / 2 ^ B
  rw [h1, h2]
  push_cast
  rw [pow_succ]
  field_simp

lemma frac_transfer {M : ℕ} (G : (ℕ → Bool) → Prop)
    (hG : ∀ c c' : ℕ → Bool, (∀ i < M, c i = c' i) → (G c ↔ G c')) :
    ∀ B, M ≤ B → successFraction B G = successFraction M G := by
  intro B hB
  induction hB with
  | refl => rfl
  | step h ih => rw [frac_succ h G hG, ih]

end frac

end SUB

open DirectedGlobalMincut.Sampling

namespace SUB
open CongruencyTU

section sstep
variable {P S : IntegerProgram} {c : ℕ → Bool} {z : SubstitutionState}

lemma sstep_none_nonquery (h1 : z.callee = none) (h2 : ∀ a, P[z.caller.pc]? ≠ some (.query a)) :
    substitutionStep P S c z =
      { z with caller := step P noOracle c z.caller,
               totalWork := z.totalWork + ((step P noOracle c z.caller).cost - z.caller.cost) } := by
  unfold substitutionStep
  rw [h1]
  simp only
  try (split
       · rename_i a h; exact absurd h (h2 a)
       · rfl)

lemma sstep_none_query {a : ℕ} (h1 : z.callee = none) (h2 : P[z.caller.pc]? = some (.query a)) :
    substitutionStep P S c z =
      { z with callee := some (a, initState (readBlock z.caller.reg a (z.caller.reg a).toNat)),
               totalWork := z.totalWork + 1 +
                 (readBlock z.caller.reg a (z.caller.reg a).toNat).length } := by
  unfold substitutionStep
  rw [h1]
  simp only [h2]

lemma sstep_callee_run {a : ℕ} {u : State} (h1 : z.callee = some (a, u))
    (h2 : isHalted S u = false) :
    substitutionStep P S c z =
      { z with callee := some (a, step S noOracle noCoins u),
               totalWork := z.totalWork + ((step S noOracle noCoins u).cost - u.cost) } := by
  unfold substitutionStep
  rw [h1]
  simp only [h2]
  rfl

lemma sstep_callee_done {a : ℕ} {u : State} (h1 : z.callee = some (a, u))
    (h2 : isHalted S u = true) :
    substitutionStep P S c z =
      SubstitutionState.mk
        ({ z.caller with reg := writeBlock z.caller.reg a (outputOf u), pc := z.caller.pc + 1, queries := z.caller.queries + 1 })
        none (z.totalWork + 1 + (outputOf u).length) := by
  unfold substitutionStep
  rw [h1]
  simp only [h2, if_true]

end sstep

lemma readBlock_length (reg : ℕ → ℤ) (a len : ℕ) : (readBlock reg a len).length = len := by
  simp [readBlock]

noncomputable def hT (S : IntegerProgram) (xs : List ℤ) : ℕ := by
  classical
  exact if h : ∃ t, isHalted S (run S noOracle noCoins xs t) = true then Nat.find h else 0

lemma hT_spec {S : IntegerProgram} {xs : List ℤ}
    (h : ∃ t, isHalted S (run S noOracle noCoins xs t) = true) :
    isHalted S (run S noOracle noCoins xs (hT S xs)) = true ∧
    (∀ j < hT S xs, isHalted S (run S noOracle noCoins xs j) = false) ∧
    solverOutput S xs = outputOf (run S noOracle noCoins xs (hT S xs)) := by
  classical
  have e : hT S xs = Nat.find h := by
    unfold hT; rw [dif_pos h]
  rw [e]
  refine ⟨Nat.find_spec h, fun j hj => ?_, ?_⟩
  · have := Nat.find_min h hj
    simpa using this
  · unfold solverOutput; rw [dif_pos h]; rfl

lemma hT_le {S : IntegerProgram} {xs : List ℤ} {t : ℕ}
    (h : isHalted S (run S noOracle noCoins xs t) = true) : hT S xs ≤ t := by
  classical
  have h' : ∃ t, isHalted S (run S noOracle noCoins xs t) = true := ⟨t, h⟩
  unfold hT; rw [dif_pos h']
  exact Nat.find_min' h' h

lemma noq_ne {S : IntegerProgram} (hS : NoQueries S) (s : State) (a : ℕ) :
    S[s.pc]? ≠ some (.query a) := by
  intro h
  exact hS a (List.mem_of_getElem? h)

lemma noq_cost {S : IntegerProgram} (hS : NoQueries S) (xs : List ℤ) :
    ∀ j, (∀ i < j, isHalted S (run S noOracle noCoins xs i) = false) →
      (run S noOracle noCoins xs j).cost = j := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro h
    rw [run_succ, step_cost_nonquery (noq_ne hS _), ih (fun i hi => h i (by omega)),
      h j (by omega)]
    simp

section sim
variable (P S : IntegerProgram) (c : ℕ → Bool) (I : List ℤ)

noncomputable def R (k : ℕ) : State := run P (solverOutput S) c I k

noncomputable def stepD (s : State) : ℕ :=
  match P[s.pc]? with
  | none => 0
  | some .halt => 0
  | some (.query a) => 2 + hT S (readBlock s.reg a (s.reg a).toNat)
  | some _ => 1

noncomputable def qExtra (j : ℕ) : ℕ :=
  match queryAt P (solverOutput S) c I j with
  | none => 0
  | some xs => 1 + hT S xs

noncomputable def D (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, stepD P S (R P S c I j)

noncomputable def W (k : ℕ) : ℕ := (R P S c I k).cost + ∑ j ∈ Finset.range k, qExtra P S c I j

def Sim (z : SubstitutionState) (s : State) (w : ℕ) : Prop :=
  z.callee = none ∧ Eqv z.caller s ∧ z.totalWork = w

lemma subst_succ (t : ℕ) : substitutionRun P S c I (t + 1) =
    substitutionStep P S c (substitutionRun P S c I t) := rfl

lemma callee_phase (hS : NoQueries S) (t0 : ℕ) (a : ℕ) (xs : List ℤ)
    (h0 : (substitutionRun P S c I (t0 + 1)).callee = some (a, initState xs))
    (hh : ∃ t, isHalted S (run S noOracle noCoins xs t) = true) :
    ∀ j ≤ hT S xs,
      (substitutionRun P S c I (t0 + 1 + j)).caller = (substitutionRun P S c I (t0 + 1)).caller ∧
      (substitutionRun P S c I (t0 + 1 + j)).callee = some (a, run S noOracle noCoins xs j) ∧
      (substitutionRun P S c I (t0 + 1 + j)).totalWork =
        (substitutionRun P S c I (t0 + 1)).totalWork + j := by
  obtain ⟨_, hmin, _⟩ := hT_spec hh
  intro j
  induction j with
  | zero => intro _; exact ⟨rfl, h0, rfl⟩
  | succ j ih =>
    intro hj
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have hnh := hmin j (by omega)
    rw [show t0 + 1 + (j + 1) = (t0 + 1 + j) + 1 by omega, subst_succ,
      sstep_callee_run i2 hnh]
    refine ⟨i1, rfl, ?_⟩
    simp only
    rw [i3]
    have c1 := noq_cost hS xs j (fun i hi => hmin i (by omega))
    have c2 := noq_cost hS xs (j + 1) (fun i hi => hmin i (by omega))
    rw [run_succ] at c2
    rw [c1, c2]; omega

lemma stepD_nonquery (s : State) (hq : ∀ a, P[s.pc]? ≠ some (.query a)) :
    stepD P S s = if isHalted P s then 0 else 1 := by
  unfold stepD isHalted
  rcases hp : P[s.pc]? with _ | i
  · simp
  · cases i <;> simp_all

lemma stepD_query (s : State) {a : ℕ} (hp : P[s.pc]? = some (.query a)) :
    stepD P S s = 2 + hT S (readBlock s.reg a (s.reg a).toNat) := by
  unfold stepD; rw [hp]

lemma queryAt_nonquery (j : ℕ) (hq : ∀ a, P[(R P S c I j).pc]? ≠ some (.query a)) :
    queryAt P (solverOutput S) c I j = none := by
  unfold queryAt
  simp only
  unfold R at hq
  split
  · rename_i a h; exact absurd h (hq a)
  · rfl

lemma queryAt_query (j : ℕ) {a : ℕ} (hp : P[(R P S c I j).pc]? = some (.query a)) :
    queryAt P (solverOutput S) c I j =
      some (readBlock (R P S c I j).reg a ((R P S c I j).reg a).toNat) := by
  unfold queryAt
  unfold R at hp ⊢
  simp only [hp]

lemma qExtra_nonquery (j : ℕ) (hq : ∀ a, P[(R P S c I j).pc]? ≠ some (.query a)) :
    qExtra P S c I j = 0 := by
  unfold qExtra; rw [queryAt_nonquery P S c I j hq]

lemma qExtra_query (j : ℕ) {a : ℕ} (hp : P[(R P S c I j).pc]? = some (.query a)) :
    qExtra P S c I j = 1 + hT S (readBlock (R P S c I j).reg a ((R P S c I j).reg a).toNat) := by
  unfold qExtra; rw [queryAt_query P S c I j hp]

lemma sim_main (hS : NoQueries S) (K : ℕ)
    (hhalt : ∀ j < K, ∀ xs, queryAt P (solverOutput S) c I j = some xs →
      ∃ t, isHalted S (run S noOracle noCoins xs t) = true) :
    ∀ k ≤ K, Sim (substitutionRun P S c I (D P S c I k)) (R P S c I k) (W P S c I k) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨rfl, ⟨rfl, rfl, rfl⟩, ?_⟩
    simp [W, R, run, initState, substitutionRun, D]
  | succ k ih =>
    intro hk
    obtain ⟨s1, s2, s3⟩ := ih (by omega)
    have hD : D P S c I (k + 1) = D P S c I k + stepD P S (R P S c I k) :=
      Finset.sum_range_succ _ _
    have hW : W P S c I (k + 1) = (R P S c I (k + 1)).cost +
        (∑ j ∈ Finset.range k, qExtra P S c I j) + qExtra P S c I k := by
      unfold W; rw [Finset.sum_range_succ]; ring
    have hW0 : W P S c I k = (R P S c I k).cost + ∑ j ∈ Finset.range k, qExtra P S c I j := rfl
    have hR : R P S c I (k + 1) = step P (solverOutput S) c (R P S c I k) := rfl
    obtain ⟨e1, e2, e3⟩ := s2
    by_cases hq : ∃ a, P[(R P S c I k).pc]? = some (.query a)
    · obtain ⟨a, hp⟩ := hq
      set s := R P S c I k with hs
      set z := substitutionRun P S c I (D P S c I k) with hz
      set xs := readBlock s.reg a (s.reg a).toNat with hxs
      have hqa := queryAt_query P S c I k hp
      have hh : ∃ t, isHalted S (run S noOracle noCoins xs t) = true :=
        hhalt k (by omega) xs hqa
      obtain ⟨hhalted, _, hout⟩ := hT_spec hh
      have hpz : P[z.caller.pc]? = some (.query a) := by rw [e1]; exact hp
      have h1 : substitutionRun P S c I (D P S c I k + 1) =
          { z with callee := some (a, initState xs),
                   totalWork := z.totalWork + 1 + xs.length } := by
        rw [subst_succ, ← hz, sstep_none_query s1 hpz, e2]
      have hc := callee_phase P S c I hS (D P S c I k) a xs (by rw [h1]) hh (hT S xs) le_rfl
      rw [h1] at hc
      obtain ⟨c1, c2, c3⟩ := hc
      simp only at c1 c3
      have hDk : D P S c I (k + 1) = D P S c I k + 1 + hT S xs + 1 := by
        rw [hD, stepD_query P S s hp, ← hxs]; omega
      rw [hDk, subst_succ, sstep_callee_done c2 hhalted]
      rw [← hout]
      refine ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩
      · simp only; rw [c1, hR]; simp [step, hp, e1]
      · simp only; rw [c1, hR]; simp only [step, hp, e2]; rfl
      · simp only; rw [c1, hR]; simp [step, hp, e3]
      · simp only
        rw [c3, hW, qExtra_query P S c I k hp, hR, s3, hW0]
        simp only [step, hp, readBlock_length]
        rw [← hs, ← hxs]
        have hl : xs.length = (s.reg a).toNat := by rw [hxs, readBlock_length]
        omega
    · push Not at hq
      have hR' : ∀ a, P[(R P S c I k).pc]? ≠ some (.query a) := hq
      have hqz : ∀ a, P[(substitutionRun P S c I (D P S c I k)).caller.pc]? ≠ some (.query a) := by
        rw [e1]; exact hR'
      rw [hD, stepD_nonquery P S _ hR', hW, qExtra_nonquery P S c I k hR']
      by_cases hh : isHalted P (R P S c I k) = true
      · rw [if_pos hh, add_zero, hR, step_of_halted hh]
        exact ⟨s1, ⟨e1, e2, e3⟩, by rw [s3, hW0]; omega⟩
      · rw [if_neg hh, subst_succ, sstep_none_nonquery s1 hqz]
        refine ⟨s1, step_eqv ⟨e1, e2, e3⟩ hqz, ?_⟩
        simp only
        have hh' : isHalted P (substitutionRun P S c I (D P S c I k)).caller = false := by
          unfold isHalted; rw [e1]; unfold isHalted at hh; simpa using hh
        rw [step_cost_nonquery hqz, if_neg (by simp [hh']), hR,
          step_cost_nonquery hR', if_neg hh, s3, hW0]
        omega

end sim

end SUB

open DirectedGlobalMincut.Sampling

namespace SUB
open CongruencyTU

section cover
variable (P S : IntegerProgram) (c : ℕ → Bool) (I : List ℤ)

lemma D_le_W : ∀ k, D P S c I k ≤ W P S c I k := by
  intro k
  induction k with
  | zero => simp [D]
  | succ k ih =>
    have hD : D P S c I (k + 1) = D P S c I k + stepD P S (R P S c I k) :=
      Finset.sum_range_succ _ _
    have hW : W P S c I (k + 1) = (R P S c I (k + 1)).cost +
        (∑ j ∈ Finset.range k, qExtra P S c I j) + qExtra P S c I k := by
      unfold W; rw [Finset.sum_range_succ]; ring
    have hW0 : W P S c I k = (R P S c I k).cost + ∑ j ∈ Finset.range k, qExtra P S c I j := rfl
    have hR : R P S c I (k + 1) = step P (solverOutput S) c (R P S c I k) := rfl
    by_cases hq : ∃ a, P[(R P S c I k).pc]? = some (.query a)
    · obtain ⟨a, hp⟩ := hq
      rw [hD, hW, stepD_query P S _ hp, qExtra_query P S c I k hp, hR]
      have : (R P S c I k).cost + 1 ≤ (step P (solverOutput S) c (R P S c I k)).cost := by
        simp only [step, hp]; omega
      omega
    · push Not at hq
      rw [hD, hW, stepD_nonquery P S _ hq, qExtra_nonquery P S c I k hq, hR,
        step_cost_nonquery hq]
      split_ifs <;> omega

lemma sstep_frozen {z : SubstitutionState} (h1 : z.callee = none)
    (h2 : isHalted P z.caller = true) : substitutionStep P S c z = z := by
  have hq : ∀ a, P[z.caller.pc]? ≠ some (.query a) := by
    intro a h; rw [isHalted_iff, h] at h2; simp at h2
  rw [sstep_none_nonquery h1 hq, step_of_halted h2]
  cases z; simp

lemma eqv_halted {s s' : State} (he : Eqv s s') : isHalted P s = isHalted P s' := by
  unfold isHalted; rw [he.1]

lemma subst_frozen (t0 : ℕ) (h1 : (substitutionRun P S c I t0).callee = none)
    (h2 : isHalted P (substitutionRun P S c I t0).caller = true) :
    ∀ t, t0 ≤ t → substitutionRun P S c I t = substitutionRun P S c I t0 := by
  intro t ht
  induction ht with
  | refl => rfl
  | step _ ih => rw [subst_succ, ih, sstep_frozen P S c h1 h2]

lemma states_cover (hS : NoQueries S) (K : ℕ)
    (hhalt : ∀ j < K, ∀ xs, queryAt P (solverOutput S) c I j = some xs →
      ∃ t, isHalted S (run S noOracle noCoins xs t) = true) :
    ∀ k ≤ K, ∀ t ≤ D P S c I k, ∃ k' ≤ K,
      Eqv (substitutionRun P S c I t).caller (R P S c I k') ∧
      ((substitutionRun P S c I t).callee = none ∨
        ∃ a xs j, (substitutionRun P S c I t).callee = some (a, run S noOracle noCoins xs j) ∧
          j ≤ hT S xs ∧ k' < K ∧ queryAt P (solverOutput S) c I k' = some xs) := by
  intro k
  induction k with
  | zero =>
    intro _ t ht
    have : t = 0 := by simp [D] at ht; exact ht
    subst this
    exact ⟨0, Nat.zero_le _, ⟨rfl, rfl, rfl⟩, Or.inl rfl⟩
  | succ k ih =>
    intro hk t ht
    by_cases htk : t ≤ D P S c I k
    · exact ih (by omega) t htk
    have hsim := sim_main P S c I hS K hhalt
    by_cases hte : t = D P S c I (k + 1)
    · subst hte
      obtain ⟨s1, s2, _⟩ := hsim (k + 1) hk
      exact ⟨k + 1, hk, s2, Or.inl s1⟩
    have hD : D P S c I (k + 1) = D P S c I k + stepD P S (R P S c I k) :=
      Finset.sum_range_succ _ _
    rw [hD] at ht hte
    by_cases hq : ∃ a, P[(R P S c I k).pc]? = some (.query a)
    · obtain ⟨a, hp⟩ := hq
      obtain ⟨s1, s2, _⟩ := hsim k (by omega)
      set xs := readBlock (R P S c I k).reg a ((R P S c I k).reg a).toNat with hxs
      have hqa := queryAt_query P S c I k hp
      have hh : ∃ t, isHalted S (run S noOracle noCoins xs t) = true :=
        hhalt k (by omega) xs hqa
      rw [stepD_query P S _ hp, ← hxs] at ht hte
      have hpz : P[(substitutionRun P S c I (D P S c I k)).caller.pc]? = some (.query a) := by
        rw [s2.1]; exact hp
      have h1 := sstep_none_query (S := S) (c := c) s1 hpz
      rw [s2.2.1] at h1
      have h1' : (substitutionRun P S c I (D P S c I k + 1)).callee = some (a, initState xs) := by
        rw [subst_succ, h1]
      have h1c : (substitutionRun P S c I (D P S c I k + 1)).caller =
          (substitutionRun P S c I (D P S c I k)).caller := by
        rw [subst_succ, h1]
      have hj : t - (D P S c I k + 1) ≤ hT S xs := by omega
      have hk' : k < K := by omega
      obtain ⟨j, rfl⟩ : ∃ j, t = D P S c I k + 1 + j := ⟨t - (D P S c I k + 1), by omega⟩
      have hj' : j ≤ hT S xs := by omega
      obtain ⟨c1, c2, _⟩ := callee_phase P S c I hS (D P S c I k) a xs h1' hh j hj'
      refine ⟨k, hk'.le, ?_, Or.inr ⟨a, xs, j, c2, hj', hk', hqa⟩⟩
      rw [c1, h1c]; exact s2
    · push Not at hq
      have hv : stepD P S (R P S c I k) ≤ 1 := by
        rw [stepD_nonquery P S _ hq]; split_ifs <;> omega
      omega

end cover

end SUB

open DirectedGlobalMincut.Sampling

namespace SUB

lemma logpow_bound (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : ℝ, 1 ≤ x → Real.log (2 + x) ^ k ≤ L * x ^ δ := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    subst hk
    simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hx hδ.le
  · set r : ℝ := δ / k with hr
    have hr0 : 0 < r := by positivity
    refine ⟨(3 ^ r / r) ^ k, by positivity, fun x hx => ?_⟩
    have hx0 : 0 ≤ x := by linarith
    have h1 : Real.log (2 + x) ≤ (2 + x) ^ r / r := Real.log_le_rpow_div (by linarith) hr0
    have h2 : (2 + x) ^ r ≤ (3 * x) ^ r :=
      Real.rpow_le_rpow (by linarith) (by linarith) hr0.le
    have h3 : (3 * x) ^ r = 3 ^ r * x ^ r := Real.mul_rpow (by norm_num) hx0
    have hlog0 : 0 ≤ Real.log (2 + x) := Real.log_nonneg (by linarith)
    have h4 : Real.log (2 + x) ≤ 3 ^ r / r * x ^ r := by
      calc Real.log (2 + x) ≤ (2 + x) ^ r / r := h1
        _ ≤ (3 * x) ^ r / r := by gcongr
        _ = 3 ^ r / r * x ^ r := by rw [h3]; ring
    calc Real.log (2 + x) ^ k ≤ (3 ^ r / r * x ^ r) ^ k := pow_le_pow_left₀ hlog0 h4 k
      _ = (3 ^ r / r) ^ k * (x ^ r) ^ k := by rw [mul_pow]
      _ = (3 ^ r / r) ^ k * x ^ δ := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0, hr]
          congr 1; field_simp

lemma bred_bound {K : ℝ} (hK : 0 < K) (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ n m : ℕ, 1 ≤ m → n ≤ m →
      (reductionClock K k n m : ℝ) ≤ A * (m : ℝ) ^ (1 + δ) := by
  obtain ⟨L, hL, hLb⟩ := logpow_bound k hδ
  refine ⟨K * L + 1, by positivity, fun n m hm hnm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog : Real.log (2 + n) ^ k ≤ Real.log (2 + m) ^ k := by
    have hn0 : (0 : ℝ) ≤ n := by positivity
    apply pow_le_pow_left₀ (Real.log_nonneg (by linarith))
    have : (n : ℝ) ≤ m := by exact_mod_cast hnm
    exact Real.log_le_log (by linarith) (by linarith)
  have hmd : (m : ℝ) ≤ (m : ℝ) ^ (1 + δ) := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)
  have hone : (1 : ℝ) ≤ (m : ℝ) ^ (1 + δ) := le_trans hm1 hmd
  unfold reductionClock
  have hl0 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := by positivity
    linarith)
  have hc := Nat.ceil_lt_add_one (show 0 ≤ K * m * Real.log (2 + n) ^ k from
    mul_nonneg (by positivity) (pow_nonneg hl0 k))
  have hpow : (m : ℝ) * (m : ℝ) ^ δ = (m : ℝ) ^ (1 + δ) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  calc (⌈K * m * Real.log (2 + n) ^ k⌉₊ : ℝ) ≤ K * m * Real.log (2 + n) ^ k + 1 := hc.le
    _ ≤ K * m * (L * m ^ δ) + 1 := by
        gcongr
        exact hlog.trans (hLb m hm1)
    _ = K * L * (m * m ^ δ) + 1 := by ring
    _ ≤ (K * L + 1) * m ^ (1 + δ) := by rw [hpow]; nlinarith

lemma combine_bound {α β A ε δ Wv x m : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hA : 0 ≤ A)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hm : 1 ≤ m) (hx0 : 0 ≤ x) (hx : x ≤ A * m ^ (1 + δ))
    (hW : Wv ≤ α * x + β * x ^ (1 + ε)) :
    Wv ≤ (α * A + β * A ^ (1 + ε)) * m ^ ((1 + δ) * (1 + ε)) := by
  have hm0 : 0 ≤ m := by linarith
  have h1 : m ^ (1 + δ) ≤ m ^ ((1 + δ) * (1 + ε)) :=
    Real.rpow_le_rpow_of_exponent_le hm (by nlinarith)
  have h2 : x ^ (1 + ε) ≤ (A * m ^ (1 + δ)) ^ (1 + ε) :=
    Real.rpow_le_rpow hx0 hx (by linarith)
  have h3 : (A * m ^ (1 + δ)) ^ (1 + ε) = A ^ (1 + ε) * m ^ ((1 + δ) * (1 + ε)) := by
    rw [Real.mul_rpow hA (Real.rpow_nonneg hm0 _), ← Real.rpow_mul hm0]
  have hmpos : 0 ≤ m ^ (1 + δ) := Real.rpow_nonneg hm0 _
  calc Wv ≤ α * x + β * x ^ (1 + ε) := hW
    _ ≤ α * (A * m ^ ((1 + δ) * (1 + ε))) + β * (A ^ (1 + ε) * m ^ ((1 + δ) * (1 + ε))) := by
        gcongr
        · exact hx.trans (mul_le_mul_of_nonneg_left h1 hA)
        · rw [← h3]; exact h2
    _ = _ := by ring

lemma bred_poly {K : ℝ} (hK : 0 < K) (k b : ℕ) :
    ∀ n m : ℕ, 2 ≤ n → m ≤ n ^ b →
      2 + reductionClock K k n m ≤ (2 + n) ^ (b + k + ⌈K⌉₊ + 1) := by
  intro n m hn hmb
  set K' := ⌈K⌉₊ with hK'
  have hKK : K ≤ (K' : ℝ) := Nat.le_ceil K
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : Real.log (2 + n) ≤ 2 + n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 + n by positivity); linarith
  have hlog0 : 0 ≤ Real.log (2 + n) := Real.log_nonneg (by linarith)
  have hmR : (m : ℝ) ≤ (n : ℝ) ^ b := by exact_mod_cast hmb
  have hb1 : (reductionClock K k n m : ℝ) ≤ K' * (2 + n : ℝ) ^ b * (2 + n : ℝ) ^ k + 1 := by
    unfold reductionClock
    have hc := Nat.ceil_lt_add_one (show 0 ≤ K * m * Real.log (2 + n) ^ k from
      mul_nonneg (by positivity) (pow_nonneg hlog0 k))
    have : K * m * Real.log (2 + n) ^ k ≤ K' * (2 + n : ℝ) ^ b * (2 + n : ℝ) ^ k := by
      gcongr
      · exact hmR.trans (pow_le_pow_left₀ (by positivity) (by linarith) b)
    linarith
  have hK'le : (K' : ℝ) + 1 ≤ (2 + n : ℝ) ^ K' := by
    have h1 : (K' : ℝ) + 1 ≤ 2 ^ K' := by
      have : K' + 1 ≤ 2 ^ K' := Nat.lt_two_pow_self
      exact_mod_cast this
    exact h1.trans (pow_le_pow_left₀ (by norm_num) (by linarith) K')
  have key : (2 + reductionClock K k n m : ℝ) ≤ (2 + n : ℝ) ^ (b + k + K' + 1) := by
    have e : (2 + n : ℝ) ^ (b + k + K' + 1) =
        (2 + n : ℝ) ^ b * (2 + n : ℝ) ^ k * (2 + n : ℝ) ^ K' * (2 + n) := by
      rw [pow_add, pow_add, pow_add, pow_one]
    rw [e]
    have hpb : (1 : ℝ) ≤ (2 + n : ℝ) ^ b := one_le_pow₀ (by linarith)
    have hpk : (1 : ℝ) ≤ (2 + n : ℝ) ^ k := one_le_pow₀ (by linarith)
    have hX : (1 : ℝ) ≤ (2 + n : ℝ) ^ b * (2 + n : ℝ) ^ k := one_le_mul_of_one_le_of_one_le hpb hpk
    set X := (2 + n : ℝ) ^ b * (2 + n : ℝ) ^ k
    have : 2 + (K' * X + 1) ≤ X * (K' + 1) * (2 + n) := by nlinarith
    calc (2 + reductionClock K k n m : ℝ) ≤ 2 + (K' * X + 1) := by
          have : (K' : ℝ) * (2 + n : ℝ) ^ b * (2 + n : ℝ) ^ k = K' * X := by ring
          linarith
      _ ≤ X * (K' + 1) * (2 + n) := this
      _ ≤ X * (2 + n : ℝ) ^ K' * (2 + n) := by gcongr
  exact_mod_cast key

lemma log2_pow_le (x d : ℕ) (hx : 1 ≤ x) : Nat.log2 (x ^ d) ≤ d * (Nat.log2 x + 1) := by
  rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]
  have h1 : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by norm_num) x
  have h2 : x ^ d < 2 ^ (d * (Nat.log 2 x + 1)) ∨ d = 0 := by
    rcases Nat.eq_zero_or_pos d with hd | hd
    · right; exact hd
    · left
      rw [pow_mul']
      exact Nat.pow_lt_pow_left h1 (by omega)
  rcases h2 with h2 | h2
  · exact (Nat.log_lt_of_lt_pow (by positivity) h2).le
  · subst h2; simp

lemma log2_scale {v n d : ℕ} (hv : 2 + v ≤ (2 + n) ^ d) :
    1 + Nat.log2 (2 + v) ≤ (d + 1) * (1 + Nat.log2 (2 + n)) := by
  have h1 : Nat.log2 (2 + v) ≤ Nat.log2 ((2 + n) ^ d) := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hv
  have h2 := log2_pow_le (2 + n) d (by omega)
  nlinarith

end SUB

open DirectedGlobalMincut.Sampling

namespace SUB
open CongruencyTU

def RegBdd (reg : ℕ → ℤ) : Prop := ∃ M, ∀ j, Nat.size (reg j).natAbs ≤ M

lemma regBdd_update {reg : ℕ → ℤ} (h : RegBdd reg) (d : ℕ) (v : ℤ) :
    RegBdd (Function.update reg d v) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M + Nat.size v.natAbs, fun j => ?_⟩
  by_cases hj : j = d
  · subst hj; simp
  · rw [Function.update_of_ne hj]; exact (hM j).trans (Nat.le_add_right _ _)

lemma getD_bdd (l : List ℤ) (i : ℕ) :
    Nat.size (l.getD i 0).natAbs ≤ ∑ k ∈ Finset.range l.length, Nat.size (l.getD k 0).natAbs := by
  by_cases hi : i < l.length
  · exact Finset.single_le_sum (f := fun k => Nat.size (l.getD k 0).natAbs)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hi)
  · rw [List.getD_eq_default _ _ (by omega)]; simp

lemma regBdd_writeBlock {reg : ℕ → ℤ} (h : RegBdd reg) (a : ℕ) (l : List ℤ) :
    RegBdd (writeBlock reg a l) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M + Nat.size l.length + ∑ k ∈ Finset.range l.length, Nat.size (l.getD k 0).natAbs,
    fun j => ?_⟩
  unfold writeBlock
  split_ifs
  · simp only [Int.natAbs_natCast]; omega
  · have := getD_bdd l (j - (a + 1)); omega
  · have := hM j; omega

lemma regBdd_init (I : List ℤ) : RegBdd (initState I).reg := by
  refine ⟨Nat.size I.length + ∑ k ∈ Finset.range I.length, Nat.size (I.getD k 0).natAbs,
    fun j => ?_⟩
  simp only [initState]
  split_ifs
  · simp
  · have := getD_bdd I (j - 1); omega

lemma regBdd_step {P : Program} {O : Oracle} {c : ℕ → Bool} {s : State} (h : RegBdd s.reg) :
    RegBdd (step P O c s).reg := by
  rcases hp : P[s.pc]? with _ | i
  · simp only [step, hp]; exact h
  · cases i <;> simp only [step, hp, State.setNext] <;>
      first
      | exact h
      | exact regBdd_update h _ _
      | exact regBdd_writeBlock h _ _

lemma regBdd_upto (P : Program) (O : Oracle) (c : ℕ → Bool) (I : List ℤ) (T : ℕ) :
    ∃ M, ∀ t ≤ T, ∀ j, Nat.size ((run P O c I t).reg j).natAbs ≤ M := by
  induction T with
  | zero =>
    obtain ⟨M, hM⟩ := regBdd_init I
    exact ⟨M, fun t ht j => by
      have : t = 0 := by omega
      subst this; exact hM j⟩
  | succ T ih =>
    obtain ⟨M, hM⟩ := ih
    have hb : RegBdd (run P O c I T).reg := ⟨M, hM T le_rfl⟩
    obtain ⟨M', hM'⟩ := regBdd_step (P := P) (O := O) (c := c) hb
    refine ⟨M + M', fun t ht j => ?_⟩
    rcases Nat.lt_or_ge t (T + 1) with h | h
    · have := hM t (by omega) j; omega
    · have : t = T + 1 := by omega
      subst this
      have := hM' j
      rw [run_succ]; omega

def LSet (L : ℕ) (s : Set ℤ) : Set (List ℤ) := {l | l.length ≤ L ∧ ∀ z ∈ l, z ∈ s}

lemma lset_finite {s : Set ℤ} (hs : s.Finite) : ∀ L, (LSet L s).Finite := by
  intro L
  induction L with
  | zero =>
    apply (Set.finite_singleton ([] : List ℤ)).subset
    intro l hl
    simp only [LSet, Set.mem_setOf_eq, Nat.le_zero, List.length_eq_zero_iff] at hl
    simp [hl.1]
  | succ L ih =>
    apply ((Set.finite_singleton ([] : List ℤ)).union
      ((hs.prod ih).image (fun p : ℤ × List ℤ => p.1 :: p.2))).subset
    intro l hl
    obtain ⟨hlen, hmem⟩ := hl
    cases l with
    | nil => left; rfl
    | cons z l =>
      right
      refine ⟨(z, l), ⟨hmem z (by simp), ?_, ?_⟩, rfl⟩
      · simp at hlen; exact hlen
      · intro y hy; exact hmem y (by simp [hy])

lemma encI_length (Q : MFProblem ℕ) : Q.encI.length = 4 + 3 * Q.m := by
  simp [MFProblem.encI, Function.comp_def, List.sum_ofFn]
  ring

lemma small_finite (N e : ℕ) :
    {xs : List ℤ | ∃ Q : MFProblem ℕ, Q.ValidI ∧ xs = Q.encI ∧ Q.n + Q.m < N ∧
      ∀ i, Q.capacity i ≤ (Q.n + Q.m + 2) ^ e}.Finite := by
  apply (lset_finite (Set.finite_Icc (0 : ℤ) (N + (N + 2) ^ e)) (4 + 3 * N)).subset
  rintro xs ⟨Q, _, rfl, hN, hcap⟩
  refine ⟨by rw [encI_length]; omega, fun z hz => ?_⟩
  have hcapN : ∀ i, Q.capacity i ≤ (N + 2) ^ e := fun i =>
    (hcap i).trans (Nat.pow_le_pow_left (by omega) e)
  have hs := Q.source.isLt
  have ht := Q.sink.isLt
  simp [MFProblem.encI] at hz
  simp only [Set.mem_Icc]
  have hpow : (0 : ℤ) ≤ ((N + 2) ^ e : ℕ) := by positivity
  have key : ∀ x : ℕ, x ≤ N + (N + 2) ^ e → (0 : ℤ) ≤ x ∧ (x : ℤ) ≤ N + (N + 2) ^ e :=
    fun x hx => ⟨by positivity, by exact_mod_cast hx⟩
  rcases hz with rfl | rfl | rfl | rfl | ⟨x, ⟨i, hx⟩, rfl⟩
  · exact key _ (by omega)
  · exact key _ (by omega)
  · exact key _ (by omega)
  · exact key _ (by omega)
  · have h1 := (Q.graph.tail i).isLt
    have h2 := (Q.graph.head i).isLt
    have h3 := hcapN i
    have hx' : x ≤ N + (N + 2) ^ e := by rcases hx with rfl | rfl | rfl <;> omega
    exact key _ hx'

lemma solver_bound {S : IntegerProgram} (hS : FastMaximumFlow S) (e : ℕ) :
    ∃ wS : ℕ, ∀ ε : ℝ, 0 < ε → ∃ Kε : ℝ, 0 < Kε ∧ ∃ Cs : ℕ,
      ∀ Q : MFProblem ℕ, Q.ValidI → (∀ i, Q.capacity i ≤ (Q.n + Q.m + 2) ^ e) →
        (∃ t, isHalted S (run S noOracle noCoins Q.encI t) = true) ∧
        (hT S Q.encI : ℝ) ≤ Cs + Kε * ((Q.n + Q.m + 2 : ℝ)) ^ (1 + ε) ∧
        ∀ j ≤ hT S Q.encI, ∀ r, Nat.size ((run S noOracle noCoins Q.encI j).reg r).natAbs ≤
          Cs + wS * (1 + Nat.log2 (2 + (Q.n + Q.m))) := by
  obtain ⟨_, _, _, hHalt, hFast⟩ := hS
  obtain ⟨wS, hw⟩ := hFast (e + 1) (by omega)
  refine ⟨wS, fun ε hε => ?_⟩
  obtain ⟨Kε, hKε, N, hN⟩ := hw ε hε
  set X := {xs : List ℤ | ∃ Q : MFProblem ℕ, Q.ValidI ∧ xs = Q.encI ∧ Q.n + Q.m < N ∧
      ∀ i, Q.capacity i ≤ (Q.n + Q.m + 2) ^ e} with hX
  let φ : List ℤ → ℕ := fun xs =>
    hT S xs + Classical.choose (regBdd_upto S noOracle noCoins xs (hT S xs))
  obtain ⟨C, hC⟩ := ((small_finite N e).image φ).bddAbove
  refine ⟨Kε, hKε, C + 1, fun Q hQ hcap => ?_⟩
  have hh := hHalt Q hQ
  refine ⟨hh, ?_⟩
  rcases Nat.lt_or_ge (Q.n + Q.m) N with hsmall | hlarge
  · have hmem : φ Q.encI ≤ C := hC ⟨Q.encI, ⟨Q, hQ, rfl, hsmall, hcap⟩, rfl⟩
    have hspec := Classical.choose_spec (regBdd_upto S noOracle noCoins Q.encI (hT S Q.encI))
    refine ⟨?_, fun j hj r => ?_⟩
    · have : (hT S Q.encI : ℝ) ≤ C := by
        have : hT S Q.encI ≤ C := by simp only [φ] at hmem; omega
        exact_mod_cast this
      have : 0 ≤ Kε * ((Q.n + Q.m + 2 : ℝ)) ^ (1 + ε) := by positivity
      push_cast; linarith
    · have := hspec j hj r
      simp only [φ] at hmem
      have : Nat.size ((run S noOracle noCoins Q.encI j).reg r).natAbs ≤ C := by omega
      omega
  · have hcap' : ∀ i, Q.capacity i ≤ (Q.n + Q.m + 2) ^ (e + 1) := fun i =>
      (hcap i).trans (Nat.pow_le_pow_right (by omega) (by omega))
    obtain ⟨hH, _, hW⟩ := hN Q hQ hlarge hcap'
    have hle := hT_le hH
    refine ⟨?_, fun j hj r => ?_⟩
    · have h1 : (hT S Q.encI : ℝ) ≤ (⌈Kε * (Q.n + Q.m + 2 : ℝ) ^ (1 + ε)⌉₊ : ℝ) := by
        exact_mod_cast hle
      have h2 := Nat.ceil_lt_add_one
        (show 0 ≤ Kε * (Q.n + Q.m + 2 : ℝ) ^ (1 + ε) by positivity)
      push_cast; linarith
    · have := hW j (hj.trans hle) r
      omega

end SUB

open DirectedGlobalMincut.Sampling

namespace SUB
open CongruencyTU

lemma wordBound_mono {P : Program} {O : Oracle} {c : ℕ → Bool} {I : List ℤ} {B scale w w' : ℕ}
    (h : w ≤ w') (hb : WordBound P O c I B scale w) : WordBound P O c I B scale w' :=
  fun t ht j => (hb t ht j).trans (Nat.mul_le_mul_right _ h)

lemma vol_encI (Q : MFProblem ℕ) : queryVolumeI Q.encI = Q.n + Q.m := by
  simp [queryVolumeI, MFProblem.encI]

lemma vol_le {P : Program} {O : Oracle} {c : ℕ → Bool} {I : List ℤ} {B j : ℕ} {xs : List ℤ}
    (hj : j < B) (hq : queryAt P O c I j = some xs) :
    queryVolumeI xs ≤ integerVolume P O c I B := by
  unfold integerVolume
  have := Finset.single_le_sum (f := fun t => match queryAt P O c I t with
    | none => 0
    | some xs => queryVolumeI xs) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  simp only [hq] at this
  exact this

section input
variable (P S : IntegerProgram) (c : ℕ → Bool) (I : List ℤ) (Bred exponent : ℕ)

structure RedFacts : Prop where
  halt : isHalted P (run P (solverOutput S) c I Bred) = true
  cost : (run P (solverOutput S) c I Bred).cost ≤ Bred
  vol : integerVolume P (solverOutput S) c I Bred ≤ Bred
  iq : IntegralQuestions P (solverOutput S) c I Bred exponent

lemma red_hhalt (hS : FastMaximumFlow S) (hR : RedFacts P S c I Bred exponent) :
    ∀ j < Bred, ∀ xs, queryAt P (solverOutput S) c I j = some xs →
      ∃ t, isHalted S (run S noOracle noCoins xs t) = true := by
  intro j hj xs hq
  obtain ⟨Q, hQ, rfl, _⟩ := hR.iq j hj xs hq
  exact hS.2.2.2.1 Q hQ

lemma per_input (hS : FastMaximumFlow S) (hR : RedFacts P S c I Bred exponent) (B : ℕ)
    (hB : W P S c I Bred ≤ B) :
    substitutionHalted P (substitutionRun P S c I B) = true ∧
    (substitutionRun P S c I B).totalWork = W P S c I Bred ∧
    outputOf (substitutionRun P S c I B).caller = outputAfter P (solverOutput S) c I Bred ∧
    ∀ t, ∃ k' ≤ Bred,
      Eqv (substitutionRun P S c I t).caller (R P S c I k') ∧
      ((substitutionRun P S c I t).callee = none ∨
        ∃ a xs j, (substitutionRun P S c I t).callee = some (a, run S noOracle noCoins xs j) ∧
          j ≤ hT S xs ∧ k' < Bred ∧ queryAt P (solverOutput S) c I k' = some xs) := by
  have hNQ := hS.1
  have hhalt := red_hhalt P S c I Bred exponent hS hR
  obtain ⟨s1, s2, s3⟩ := sim_main P S c I hNQ Bred hhalt Bred le_rfl
  have hhC : isHalted P (substitutionRun P S c I (D P S c I Bred)).caller = true := by
    rw [eqv_halted P s2]; exact hR.halt
  have hfr := subst_frozen P S c I (D P S c I Bred) s1 hhC
  have hDW := D_le_W P S c I Bred
  have hBe : substitutionRun P S c I B = substitutionRun P S c I (D P S c I Bred) :=
    hfr B (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hBe]; unfold substitutionHalted; rw [s1, hhC]; rfl
  · rw [hBe, s3]
  · rw [hBe]; unfold outputOf outputAfter; rw [s2.2.1]; rfl
  · intro t
    rcases le_or_gt t (D P S c I Bred) with ht | ht
    · exact states_cover P S c I hNQ Bred hhalt Bred le_rfl t ht
    · rw [hfr t ht.le]
      exact states_cover P S c I hNQ Bred hhalt Bred le_rfl _ le_rfl

lemma work_bound (hS : FastMaximumFlow S) (hR : RedFacts P S c I Bred exponent)
    {ε Kε : ℝ} (hε : 0 < ε) (hKε : 0 < Kε) {Cs : ℕ}
    (hSB : ∀ Q : MFProblem ℕ, Q.ValidI → (∀ i, Q.capacity i ≤ (Q.n + Q.m + 2) ^ exponent) →
        (hT S Q.encI : ℝ) ≤ Cs + Kε * ((Q.n + Q.m + 2 : ℝ)) ^ (1 + ε)) :
    (W P S c I Bred : ℝ) ≤ (2 + Cs) * Bred + (Kε * 3 ^ (1 + ε)) * (Bred : ℝ) ^ (1 + ε) := by
  set f : ℕ → ℕ := fun t => match queryAt P (solverOutput S) c I t with
    | none => 0
    | some xs => queryVolumeI xs with hf
  have hvol : (∑ t ∈ Finset.range Bred, (f t : ℝ)) ≤ Bred := by
    have := hR.vol
    unfold integerVolume at this
    exact_mod_cast this
  have hB0 : (0 : ℝ) ≤ Bred := by positivity
  have hper : ∀ j < Bred, (qExtra P S c I j : ℝ) ≤
      (1 + Cs) + Kε * (3 * Bred) ^ ε * ((f j : ℝ) + 2) := by
    intro j hj
    have hpos : 0 ≤ Kε * (3 * (Bred : ℝ)) ^ ε * ((f j : ℝ) + 2) := by positivity
    rcases hq : queryAt P (solverOutput S) c I j with _ | xs
    · unfold qExtra; rw [hq]; push_cast; linarith
    · unfold qExtra; rw [hq]
      have hfj : f j = queryVolumeI xs := by rw [hf]; simp only [hq]
      obtain ⟨Q, hQ, rfl, hcap⟩ := hR.iq j hj _ hq
      have h1 := hSB Q hQ hcap
      rw [vol_encI] at hfj
      have hv : queryVolumeI Q.encI ≤ Bred := (vol_le hj hq).trans hR.vol
      rw [vol_encI] at hv
      have hvR : (Q.n + Q.m : ℝ) ≤ Bred := by exact_mod_cast hv
      have hB1 : (1 : ℝ) ≤ Bred := by exact_mod_cast (show 1 ≤ Bred by omega)
      have hx0 : (0 : ℝ) ≤ Q.n + Q.m + 2 := by positivity
      have h2 : ((Q.n + Q.m + 2 : ℝ)) ^ (1 + ε) ≤ (3 * Bred) ^ ε * ((Q.n + Q.m : ℝ) + 2) := by
        rw [Real.rpow_add' hx0 (by linarith), Real.rpow_one, mul_comm]
        gcongr
        linarith
      rw [hfj]; push_cast
      have := mul_le_mul_of_nonneg_left h2 hKε.le
      linarith
  have hsum : (∑ j ∈ Finset.range Bred, (qExtra P S c I j : ℝ)) ≤
      Bred * (1 + Cs) + Kε * (3 * Bred) ^ ε * (3 * Bred) := by
    calc (∑ j ∈ Finset.range Bred, (qExtra P S c I j : ℝ))
        ≤ ∑ j ∈ Finset.range Bred, ((1 + Cs) + Kε * (3 * Bred) ^ ε * ((f j : ℝ) + 2)) :=
          Finset.sum_le_sum (fun j hj => hper j (Finset.mem_range.1 hj))
      _ = Bred * (1 + Cs) + Kε * (3 * Bred) ^ ε * (∑ j ∈ Finset.range Bred, (f j : ℝ) + 2 * Bred) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, ← Finset.mul_sum,
            Finset.sum_add_distrib, Finset.sum_const, Finset.card_range]
          simp only [nsmul_eq_mul]; ring
      _ ≤ Bred * (1 + Cs) + Kε * (3 * Bred) ^ ε * (3 * Bred) := by
          gcongr; linarith
  have hcost : ((R P S c I Bred).cost : ℝ) ≤ Bred := by exact_mod_cast hR.cost
  have hpow : (3 * (Bred : ℝ)) ^ ε * (3 * Bred) = 3 ^ (1 + ε) * (Bred : ℝ) ^ (1 + ε) := by
    rw [← Real.mul_rpow (by norm_num) hB0]
    rw [Real.rpow_add' (by positivity) (by linarith), Real.rpow_one]; ring
  unfold W; push_cast
  have : Kε * (3 * (Bred : ℝ)) ^ ε * (3 * Bred) = Kε * 3 ^ (1 + ε) * (Bred : ℝ) ^ (1 + ε) := by
    rw [mul_assoc, hpow]; ring
  linarith

end input

end SUB

open DirectedGlobalMincut.Sampling

theorem solution (S : IntegerProgram) (hS : FastMaximumFlow S) (b a : ℕ)
    (hb : 1 ≤ b) (ha : 1 ≤ a) (P : IntegerProgram) (K : ℝ) (k width exponent : ℕ) (hK : 0 < K)
    (hP : ∀ n m (G : DirectedGlobalMincut.Sampling.Graph n m) W w, InputDomain b G W w →
      ReductionCorrect P K k width exponent a G W w) :
    ∃ (K0 : ℝ) (width' : ℕ), 0 < K0 ∧
      (∀ n m (G : DirectedGlobalMincut.Sampling.Graph n m) W w, InputDomain b G W w →
        ReductionCorrect P K k width' exponent a G W w ∧
        SubstitutionCorrect P S K0 K k a width' G W w) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
        ∀ n m (G : DirectedGlobalMincut.Sampling.Graph n m) W w, InputDomain b G W w → N ≤ m →
          ∀ c, (substitutionRun P S c (encGlobal G W w) (standaloneClock K0 m)).totalWork ≤
            C * (m : ℝ) ^ (1 + ε) := by
  obtain ⟨wS, hSB⟩ := SUB.solver_bound hS exponent
  obtain ⟨K2, hK2, Cs2, hB2⟩ := hSB (1 / 2) (by norm_num)
  obtain ⟨A3, hA3, hA3b⟩ := SUB.bred_bound hK k (δ := 1 / 3) (by norm_num)
  obtain ⟨K1, hK1, Cs1, hB1⟩ := hSB 1 one_pos
  set d := b + k + ⌈K⌉₊ + 1 with hd
  set width' := width + wS * (d + 1) + Cs1 with hwidth'
  set C2 : ℝ := (2 + Cs2) * A3 + (K2 * 3 ^ (1 + 1 / 2 : ℝ)) * A3 ^ (1 + 1 / 2 : ℝ) with hC2
  have hC2 : 0 ≤ C2 := by positivity
  set K0 : ℝ := C2 + A3 + 1 with hK0
  have hK0pos : 0 < K0 := by positivity
  have facts : ∀ n m (G : DirectedGlobalMincut.Sampling.Graph n m) W w, InputDomain b G W w → ∀ c,
      SUB.RedFacts P S c (encGlobal G W w) (reductionClock K k n m) exponent ∧
      WordBound P (solverOutput S) c (encGlobal G W w) (reductionClock K k n m) n width := by
    intro n m G W w hdom c
    obtain ⟨h1, _⟩ := hP n m G W w hdom
    obtain ⟨a1, a2, a3, a4, a5, _⟩ := h1 (solverOutput S) hS.2.2.1 c
    exact ⟨⟨a1, a2, a3, a5⟩, a4⟩
  have hm1 : ∀ n m (G : DirectedGlobalMincut.Sampling.Graph n m) W w, InputDomain b G W w → (1 : ℝ) ≤ m := by
    intro n m G W w hdom
    have : 1 ≤ m := by have := hdom.1; have := hdom.2.1; omega
    exact_mod_cast this

  have hclock : ∀ n m (G : DirectedGlobalMincut.Sampling.Graph n m) W w, InputDomain b G W w → ∀ c,
      SUB.W P S c (encGlobal G W w) (reductionClock K k n m) ≤ standaloneClock K0 m ∧
      reductionClock K k n m ≤ standaloneClock K0 m := by
    intro n m G W w hdom c
    have hm := hm1 n m G W w hdom
    have hmN : 1 ≤ m := by have := hdom.1; have := hdom.2.1; omega
    have hBr := hA3b n m hmN hdom.2.1
    have hwb := SUB.work_bound P S c _ _ exponent hS (facts n m G W w hdom c).1
      (by norm_num : (0 : ℝ) < 1 / 2) hK2 (fun Q hQ hc => (hB2 Q hQ hc).2.1)
    have hcomb := SUB.combine_bound (by positivity) (by positivity) hA3.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 3) hm (by positivity) hBr hwb
    rw [show ((1 : ℝ) + 1 / 3) * (1 + 1 / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hcomb
    have hm2 : (m : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith
    have hm43 : (m : ℝ) ^ (1 + 1 / 3 : ℝ) ≤ (m : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hm (by norm_num)
    have hceil : K0 * ((m : ℝ) + 1) ^ 2 ≤ (standaloneClock K0 m : ℝ) := by
      unfold standaloneClock; exact Nat.le_ceil _
    have hsq : 0 ≤ ((m : ℝ) + 1) ^ 2 := by positivity
    constructor
    · have : (SUB.W P S c (encGlobal G W w) (reductionClock K k n m) : ℝ) ≤ standaloneClock K0 m := by
        calc _ ≤ C2 * (m : ℝ) ^ 2 := hcomb
          _ ≤ C2 * ((m : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left hm2 hC2
          _ ≤ K0 * ((m : ℝ) + 1) ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ hsq; rw [hK0]; linarith
          _ ≤ _ := hceil
      exact_mod_cast this
    · have : (reductionClock K k n m : ℝ) ≤ standaloneClock K0 m := by
        calc _ ≤ A3 * (m : ℝ) ^ (1 + 1 / 3 : ℝ) := hBr
          _ ≤ A3 * ((m : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_left (hm43.trans hm2) hA3.le
          _ ≤ K0 * ((m : ℝ) + 1) ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ hsq; rw [hK0]; linarith
          _ ≤ _ := hceil
      exact_mod_cast this
  refine ⟨K0, width', hK0pos, fun n m G W w hdom => ⟨?_, ?_⟩, ?_⟩
  ·
    have h := hP n m G W w hdom
    refine ⟨fun O hO c => ?_, h.2⟩
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h.1 O hO c
    exact ⟨a1, a2, a3, SUB.wordBound_mono (by omega) a4, a5, a6⟩
  ·
    have hpi : ∀ c, _ := fun c => SUB.per_input P S c (encGlobal G W w) (reductionClock K k n m)
      exponent hS (facts n m G W w hdom c).1 (standaloneClock K0 m) (hclock n m G W w hdom c).1
    refine ⟨fun c => ?_, ?_⟩
    · obtain ⟨p1, p2, p3, p4⟩ := hpi c
      obtain ⟨hRF, hWB⟩ := facts n m G W w hdom c
      refine ⟨p1, by rw [p2]; exact (hclock n m G W w hdom c).1, ?_, p3⟩
      intro t _ j
      obtain ⟨k', hk', he, hcal⟩ := p4 t
      have hL : 1 ≤ 1 + Nat.log2 (2 + n) := by omega
      constructor
      · rw [he.2.1]
        have := hWB k' hk' j
        unfold SUB.R
        exact this.trans (Nat.mul_le_mul_right _ (by omega))
      · intro a' u hu
        rcases hcal with hn | ⟨a0, xs, j0, hc, hj0, hk0, hq⟩
        · rw [hn] at hu; exact absurd hu (by simp)
        rw [hc] at hu
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨_, rfl⟩ := hu
        obtain ⟨Q, hQ, rfl, hcap⟩ := hRF.iq k' hk0 _ hq
        have hsz := (hB1 Q hQ hcap).2.2 j0 hj0 j
        have hv : queryVolumeI Q.encI ≤ reductionClock K k n m :=
          (SUB.vol_le hk0 hq).trans hRF.vol
        rw [SUB.vol_encI] at hv
        have hpoly := SUB.bred_poly hK k b n m hdom.1 hdom.2.2.2.1
        have hsc := SUB.log2_scale (v := Q.n + Q.m) (n := n) (d := d) (by rw [hd]; omega)
        have h1 : wS * (1 + Nat.log2 (2 + (Q.n + Q.m))) ≤
            wS * ((d + 1) * (1 + Nat.log2 (2 + n))) := Nat.mul_le_mul_left _ hsc
        have h2 : Cs1 ≤ Cs1 * (1 + Nat.log2 (2 + n)) := Nat.le_mul_of_pos_right _ (by omega)
        calc Nat.size ((CongruencyTU.run S CongruencyTU.noOracle CongruencyTU.noCoins
                Q.encI j0).reg j).natAbs
            ≤ Cs1 + wS * (1 + Nat.log2 (2 + (Q.n + Q.m))) := hsz
          _ ≤ Cs1 * (1 + Nat.log2 (2 + n)) + wS * ((d + 1) * (1 + Nat.log2 (2 + n))) := by omega
          _ ≤ width' * (1 + Nat.log2 (2 + n)) := by
              have e : (width + wS * (d + 1) + Cs1) * (1 + Nat.log2 (2 + n)) =
                  width * (1 + Nat.log2 (2 + n)) + wS * ((d + 1) * (1 + Nat.log2 (2 + n))) +
                  Cs1 * (1 + Nat.log2 (2 + n)) := by ring
              rw [e]; omega
    ·
      have hfun : (fun c => IsMinimumCut G (fun e => (w e : ℝ))
          (integerCut n (CongruencyTU.outputOf
            (substitutionRun P S c (encGlobal G W w) (standaloneClock K0 m)).caller))) =
          (fun c => IsMinimumCut G (fun e => (w e : ℝ))
            (integerCut n (CongruencyTU.outputAfter P (solverOutput S) c (encGlobal G W w)
              (reductionClock K k n m)))) := by
        funext c; rw [(hpi c).2.2.1]
      show 1 - 1 / (n : ℝ) ^ a ≤ successFraction (standaloneClock K0 m) _
      rw [hfun]
      rw [SUB.frac_transfer (M := reductionClock K k n m) _ ?_ (standaloneClock K0 m)
        (hclock n m G W w hdom (fun _ => false)).2]
      · exact (hP n m G W w hdom).2 (solverOutput S) hS.2.2.1
      · intro c c' hcc
        have hcost := (facts n m G W w hdom c).1.cost
        have := SUB.run_coins_congr hcc hcost _ le_rfl
        unfold CongruencyTU.outputAfter
        rw [this]
  ·
    intro εt hεt
    set δ : ℝ := min 1 (εt / 3) with hδ
    have hδpos : 0 < δ := lt_min one_pos (by linarith)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ3 : δ ≤ εt / 3 := min_le_right _ _
    obtain ⟨Kδ, hKδ, Csδ, hBδ⟩ := hSB δ hδpos
    obtain ⟨Aδ, hAδ, hAδb⟩ := SUB.bred_bound hK k hδpos
    refine ⟨(2 + Csδ) * Aδ + (Kδ * 3 ^ (1 + δ)) * Aδ ^ (1 + δ) + 1, by positivity, 0,
      fun n m G W w hdom _ c => ?_⟩
    have hm := hm1 n m G W w hdom
    have hmN : 1 ≤ m := by have := hdom.1; have := hdom.2.1; omega
    obtain ⟨_, p2, _, _⟩ := SUB.per_input P S c (encGlobal G W w) (reductionClock K k n m)
      exponent hS (facts n m G W w hdom c).1 (standaloneClock K0 m) (hclock n m G W w hdom c).1
    rw [p2]
    have hwb := SUB.work_bound P S c _ _ exponent hS (facts n m G W w hdom c).1
      hδpos hKδ (fun Q hQ hc => (hBδ Q hQ hc).2.1)
    have hcomb := SUB.combine_bound (by positivity) (by positivity) hAδ.le hδpos.le hδpos.le hm
      (by positivity) (hAδb n m hmN hdom.2.1) hwb
    have hexp : (1 + δ) * (1 + δ) ≤ 1 + εt := by nlinarith
    have hmp : (m : ℝ) ^ ((1 + δ) * (1 + δ)) ≤ (m : ℝ) ^ (1 + εt) :=
      Real.rpow_le_rpow_of_exponent_le hm hexp
    have hmp0 : 0 ≤ (m : ℝ) ^ (1 + εt) := by positivity
    have hcoef : 0 ≤ (2 + (Csδ : ℝ)) * Aδ + (Kδ * 3 ^ (1 + δ)) * Aδ ^ (1 + δ) := by positivity
    calc _ ≤ ((2 + (Csδ : ℝ)) * Aδ + (Kδ * 3 ^ (1 + δ)) * Aδ ^ (1 + δ)) *
          (m : ℝ) ^ ((1 + δ) * (1 + δ)) := hcomb
      _ ≤ ((2 + (Csδ : ℝ)) * Aδ + (Kδ * 3 ^ (1 + δ)) * Aδ ^ (1 + δ)) * (m : ℝ) ^ (1 + εt) :=
          mul_le_mul_of_nonneg_left hmp hcoef
      _ ≤ _ := by nlinarith
