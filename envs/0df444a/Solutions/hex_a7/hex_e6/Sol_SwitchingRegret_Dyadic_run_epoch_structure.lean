-- Prove2me | solution 1 for SwitchingRegret.Dyadic.run_epoch_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:07:27.372966+00:00
-- url     : https://prove2.me/submissions/446764a7-eab0-42b8-a8e8-f4610b6ccb19

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

noncomputable section

namespace SwitchingRegret.Dyadic.Run
open SwitchingRegret.Dyadic

set_option linter.unusedSectionVars false

variable {K T : ℕ} [NeZero K]

theorem Run_stateAfter_succ (ell : LossTable K) (seeds : ℕ → EpochSeed T) (restart : Bool)
    (tau j n : ℕ) :
    stateAfter ell seeds restart tau j (n + 1) =
      if n + 1 < tau then stateAfter ell seeds restart tau j n else
        update restart (n + 1)
          (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch))
          (ell (n + 1) (choose (stateAfter ell seeds restart tau j n) (n + 1)
            (seeds (stateAfter ell seeds restart tau j n).epoch)).arm) := rfl

theorem Run_trajectory_eq (ell : LossTable K) (seeds : ℕ → EpochSeed T) (restart : Bool)
    (tau j t : ℕ) :
    trajectory ell seeds restart tau j t =
      choose (stateAfter ell seeds restart tau j (t - 1)) t
        (seeds (stateAfter ell seeds restart tau j (t - 1)).epoch) := rfl

theorem Run_update_restart (restart : Bool) (t : ℕ) (c : Choice K T) (obs : ℝ)
    (h : restart = true ∧ 4 * (K : ℝ) * T * eta K T c.state.epoch ≤
      c.state.credit + creditSample c obs ∧ t < T) :
    update restart t c obs = initial K T (c.state.epoch + 1) := by
  unfold update
  simp only
  rw [if_pos h]

theorem Run_update_norestart (restart : Bool) (t : ℕ) (c : Choice K T) (obs : ℝ)
    (h : ¬ (restart = true ∧ 4 * (K : ℝ) * T * eta K T c.state.epoch ≤
      c.state.credit + creditSample c obs ∧ t < T)) :
    (update restart t c obs).epoch = c.state.epoch ∧
      (update restart t c obs).credit = c.state.credit + creditSample c obs ∧
      update restart t c obs = update false t c obs := by
  have h2 : ¬ (false = true ∧ 4 * (K : ℝ) * T * eta K T c.state.epoch ≤
      c.state.credit + creditSample c obs ∧ t < T) := by simp
  unfold update
  simp only
  rw [if_neg h, if_neg h2]
  exact ⟨rfl, rfl, rfl⟩

/-- run states -/
abbrev RS (ell : LossTable K) (omega : RunSeed T) (n : ℕ) : State K T :=
  stateAfter ell (fun e => omega (timeKey T e)) true 1 1 n

abbrev RC (ell : LossTable K) (omega : RunSeed T) (n : ℕ) : Choice K T :=
  choose (RS ell omega n) (n + 1) (omega (timeKey T (RS ell omega n).epoch))

theorem RS_zero (ell : LossTable K) (omega : RunSeed T) : RS ell omega 0 = initial K T 1 := rfl

theorem RS_succ (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    RS ell omega (n + 1) = update true (n + 1) (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) := by
  show stateAfter _ _ _ _ _ (n+1) = _
  rw [Run_stateAfter_succ, if_neg (by omega)]

theorem run_eq (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    run ell omega (n + 1) = RC ell omega n := rfl

theorem RC_epoch (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RC ell omega n).state.epoch = (RS ell omega n).epoch := rfl

theorem RC_credit (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RC ell omega n).state.credit = (RS ell omega n).credit := rfl

/-- one step: either no restart, or restart -/
theorem RS_step (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    ((RS ell omega (n + 1)).epoch = (RS ell omega n).epoch ∧
      (RS ell omega (n + 1)).credit = (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧
      ¬ (4 * (K : ℝ) * T * eta K T (RS ell omega n).epoch ≤ (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T)) ∨
    (RS ell omega (n + 1) = initial K T ((RS ell omega n).epoch + 1) ∧
      4 * (K : ℝ) * T * eta K T (RS ell omega n).epoch ≤ (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T) := by
  rw [RS_succ]
  by_cases h : 4 * (K : ℝ) * T * eta K T (RS ell omega n).epoch ≤ (RS ell omega n).credit +
        creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T
  · right
    refine ⟨?_, h⟩
    rw [Run_update_restart]
    · rfl
    · exact ⟨rfl, h⟩
  · left
    have h' : ¬ (true = true ∧ 4 * (K : ℝ) * T * eta K T (RC ell omega n).state.epoch ≤
        (RC ell omega n).state.credit + creditSample (RC ell omega n)
          (ell (n + 1) (RC ell omega n).arm) ∧ n + 1 < T) := by
      rw [RC_epoch, RC_credit]; simpa using h
    obtain ⟨h1, h2, -⟩ := Run_update_norestart _ _ _ _ h'
    exact ⟨h1, h2, h⟩

theorem RS_epoch_step (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RS ell omega (n + 1)).epoch = (RS ell omega n).epoch ∨
      (RS ell omega (n + 1)).epoch = (RS ell omega n).epoch + 1 := by
  rcases RS_step ell omega n with h | h
  · exact Or.inl h.1
  · right; rw [h.1]; rfl

theorem RS_epoch_bounds (ell : LossTable K) (omega : RunSeed T) (hT : 1 ≤ T) (n : ℕ) :
    1 ≤ (RS ell omega n).epoch ∧ (RS ell omega n).epoch ≤ n + 1 ∧ (RS ell omega n).epoch ≤ T := by
  induction n with
  | zero => simp [RS_zero, initial]; omega
  | succ n ih =>
    rcases RS_step ell omega n with h | h
    · rw [h.1]; omega
    · rw [h.1]; simp only [initial]; omega

theorem RS_epoch_mono (ell : LossTable K) (omega : RunSeed T) {m n : ℕ} (h : m ≤ n) :
    (RS ell omega m).epoch ≤ (RS ell omega n).epoch := by
  induction h with
  | refl => exact le_refl _
  | step _ ih =>
    rename_i k _
    show (RS ell omega m).epoch ≤ (RS ell omega (k+1)).epoch
    rcases RS_epoch_step ell omega k with h | h <;> omega

/-- the epoch label of round t -/
abbrev lab (ell : LossTable K) (omega : RunSeed T) (t : ℕ) : ℕ := (run ell omega t).state.epoch

theorem lab_eq (ell : LossTable K) (omega : RunSeed T) (t : ℕ) :
    lab ell omega t = (RS ell omega (t - 1)).epoch := rfl

abbrev Zs (ell : LossTable K) (omega : RunSeed T) (t : ℕ) : ℝ :=
  creditSample (run ell omega t) (ell t (run ell omega t).arm)

theorem RS_credit (ell : LossTable K) (omega : RunSeed T) (n : ℕ) :
    (RS ell omega n).credit = ∑ t ∈ (Finset.Icc 1 n).filter
      (fun t => lab ell omega t = (RS ell omega n).epoch), Zs ell omega t := by
  induction n with
  | zero => simp [RS_zero, initial]
  | succ n ih =>
    rcases RS_step ell omega n with h | h
    · rw [h.2.1, h.1, ih, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert,
        if_pos (by rw [lab_eq]; rfl), Finset.sum_insert (by simp), add_comm]
      rfl
    · rw [h.1]
      show (0:ℝ) = _
      symm
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_filter, Finset.mem_Icc,
        show ∀ e, (initial K T e).epoch = e from fun _ => rfl] at ht
      exfalso
      have := RS_epoch_mono ell omega (show t - 1 ≤ n by omega)
      rw [lab_eq] at ht
      omega

theorem epochStart_le_of_mem {R : Trajectory K T} {j t : ℕ} (ht : t ∈ epochRounds R j) :
    epochStart R j ≤ t := by
  unfold epochStart
  rw [dif_pos ⟨t, ht⟩]
  exact Finset.min'_le _ _ ht

theorem epochStart_mem {R : Trajectory K T} {j : ℕ} (h : epochStart R j ≤ T) :
    epochStart R j ∈ epochRounds R j := by
  unfold epochStart at h ⊢
  by_cases hne : (epochRounds R j).Nonempty
  · rw [dif_pos hne]; exact Finset.min'_mem _ _
  · rw [dif_neg hne] at h; omega

theorem epochStart_le_T_of_mem {R : Trajectory K T} {j t : ℕ} (ht : t ∈ epochRounds R j) :
    epochStart R j ≤ T := by
  have h1 := epochStart_le_of_mem ht
  unfold epochRounds at ht
  simp only [Finset.mem_filter, Finset.mem_Icc] at ht
  omega

theorem mem_epochRounds_run (ell : LossTable K) (omega : RunSeed T) (j t : ℕ) :
    t ∈ epochRounds (run ell omega) j ↔ (1 ≤ t ∧ t ≤ T) ∧ lab ell omega t = j := by
  unfold epochRounds
  simp only [Finset.mem_filter, Finset.mem_Icc]

/-- reaching level j: some round has label j -/
theorem exists_lab_eq (ell : LossTable K) (omega : RunSeed T) (hT : 1 ≤ T) (j : ℕ)
    (hj1 : 1 ≤ j) (hjN : j ≤ (RS ell omega (T - 1)).epoch) :
    ∃ n, n ≤ T - 1 ∧ (RS ell omega n).epoch = j := by
  classical
  have hex : ∃ n, j ≤ (RS ell omega n).epoch := ⟨T - 1, hjN⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hjN, ?_⟩
  have hspec := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at hspec ⊢
    have : (RS ell omega 0).epoch = 1 := rfl
    omega
  · have hmin := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    have hstep := RS_epoch_step ell omega (Nat.find hex - 1)
    rw [Nat.sub_add_cancel hpos] at hstep
    omega

theorem structure_main {K T : ℕ} [NeZero K] (_hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (omega : RunSeed T) :
    let R := run ell omega
    1 ≤ numEpochs R ∧ numEpochs R ≤ T ∧
      (∀ t ∈ Finset.Icc 1 T, (R t).state.epoch ∈ Finset.Icc 1 (numEpochs R)) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), epochStart R j ≤ T) ∧
      (∀ j, j ∉ Finset.Icc 1 (numEpochs R) → epochRounds R j = ∅) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), j < numEpochs R →
        4 * (K : ℝ) * T * eta K T j ≤ epochCredit R ell j) := by
  intro R
  have hT1 : 1 ≤ T := by omega
  have hN : numEpochs R = (RS ell omega (T - 1)).epoch := rfl
  have hb := RS_epoch_bounds ell omega hT1 (T - 1)
  have hlab : ∀ t ∈ Finset.Icc 1 T, (R t).state.epoch ∈ Finset.Icc 1 (numEpochs R) := by
    intro t ht
    simp only [Finset.mem_Icc] at ht ⊢
    have h1 := RS_epoch_bounds ell omega hT1 (t - 1)
    have h2 := RS_epoch_mono ell omega (show t - 1 ≤ T - 1 by omega)
    show 1 ≤ (RS ell omega (t - 1)).epoch ∧ (RS ell omega (t - 1)).epoch ≤ numEpochs R
    rw [hN]; omega
  refine ⟨by rw [hN]; omega, by rw [hN]; omega, hlab, ?_, ?_, ?_⟩
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    obtain ⟨n, hn, hnj⟩ := exists_lab_eq ell omega hT1 j hj.1 (hN ▸ hj.2)
    apply epochStart_le_T_of_mem (t := n + 1)
    rw [mem_epochRounds_run]
    exact ⟨⟨by omega, by omega⟩, hnj⟩
  · intro j hj
    apply Finset.eq_empty_of_forall_notMem
    intro t ht
    rw [mem_epochRounds_run] at ht
    have := hlab t (Finset.mem_Icc.mpr ht.1)
    exact hj (ht.2 ▸ this)
  · intro j hj hjN
    classical
    simp only [Finset.mem_Icc] at hj
    have hex : ∃ n, j + 1 ≤ (RS ell omega n).epoch := ⟨T - 1, by rw [← hN]; omega⟩
    set n0 := Nat.find hex with hn0
    have hspec : j + 1 ≤ (RS ell omega n0).epoch := Nat.find_spec hex
    have hpos : 0 < n0 := by
      rcases Nat.eq_zero_or_pos n0 with h | h
      · rw [h] at hspec; have : (RS ell omega 0).epoch = 1 := rfl; omega
      · exact h
    have hmin : ¬ j + 1 ≤ (RS ell omega (n0 - 1)).epoch :=
      Nat.find_min hex (show n0 - 1 < n0 by omega)
    obtain ⟨n, hn⟩ : ∃ n, n0 = n + 1 := ⟨n0 - 1, by omega⟩
    rw [hn] at hspec hmin
    simp only [Nat.add_sub_cancel] at hmin
    rcases RS_step ell omega n with h | h
    · omega
    · obtain ⟨heq, hthr, hlt⟩ := h
      have hen : (RS ell omega (n + 1)).epoch = (RS ell omega n).epoch + 1 := by rw [heq]; rfl
      have hej : (RS ell omega n).epoch = j := by omega
      rw [hej] at hthr
      have hcr := RS_credit ell omega n
      rw [hej] at hcr
      have hfin : epochCredit R ell j = (RS ell omega n).credit +
          creditSample (RC ell omega n) (ell (n + 1) (RC ell omega n).arm) := by
        rw [hcr]
        unfold epochCredit
        have hset : epochRounds R j = insert (n + 1)
            ((Finset.Icc 1 n).filter fun t => lab ell omega t = j) := by
          ext t
          rw [mem_epochRounds_run, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3⟩
            by_cases htn : t = n + 1
            · exact Or.inl htn
            · right
              refine ⟨⟨h1, ?_⟩, h3⟩
              by_contra hc
              have := RS_epoch_mono ell omega (show n + 1 ≤ t - 1 by omega)
              rw [lab_eq] at h3
              omega
          · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
            · subst h
              exact ⟨⟨by omega, by omega⟩, by rw [lab_eq]; simpa using hej⟩
            · exact ⟨⟨h1, by omega⟩, h3⟩
        rw [hset, Finset.sum_insert (by simp), add_comm]
        rfl
      rw [hfin]; exact hthr


end SwitchingRegret.Dyadic.Run

end

open SwitchingRegret.Dyadic

theorem solution {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T) :
    let R := run ell omega
    1 ≤ numEpochs R ∧ numEpochs R ≤ T ∧
      (∀ t ∈ Finset.Icc 1 T, (R t).state.epoch ∈ Finset.Icc 1 (numEpochs R)) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), epochStart R j ≤ T) ∧
      (∀ j, j ∉ Finset.Icc 1 (numEpochs R) → epochRounds R j = ∅) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), j < numEpochs R →
        4 * (K : ℝ) * T * eta K T j ≤ epochCredit R ell j) :=
  SwitchingRegret.Dyadic.Run.structure_main hK hT ell omega
