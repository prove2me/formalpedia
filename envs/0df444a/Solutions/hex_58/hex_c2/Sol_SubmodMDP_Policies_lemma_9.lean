-- Prove2me | solution 1 for SubmodMDP.Policies.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:55:47.494697+00:00
-- url     : https://prove2.me/submissions/99fa3189-188c-4750-a24c-a152f317c38b

import Mathlib
import Definitions.hex_81.hex_9c.Def_SubmodMDP_Policies_Layered
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_c8.hex_1d.Def_SubsamplingSM_Offline_IsMonotoneSetFn

open SubmodMDP.Policies

namespace L9Aux

def plain : Instr → Bool
  | .halt => false
  | .rand _ _ => false
  | _ => true

inductive Reach (P : Program) (O : Oracle) (w : ℕ) : State → State → Prop
  | refl (s : State) : Reach P O w s s
  | step (s s' : State) (i : Instr) : P[s.pc]? = some i → plain i = true →
      Reach P O w (stepDet O w s i) s' → Reach P O w s s'

theorem instrCost_pos (w : ℕ) (vals : List ℤ) (m : ℕ) (hm : 1 ≤ m) : 1 ≤ instrCost w vals m := by
  unfold instrCost
  exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))

theorem cost_lt (O : Oracle) (w : ℕ) (s : State) (i : Instr) (h : plain i = true) :
    s.cost < (stepDet O w s i).cost := by
  cases i <;> simp [plain] at h <;> simp only [stepDet] <;>
    first
    | omega
    | (apply Nat.lt_add_of_pos_right; exact instrCost_pos _ _ _ (by omega))

theorem Reach.cost_le {P O w} {s s' : State} (h : Reach P O w s s') : s.cost ≤ s'.cost := by
  induction h with
  | refl => exact le_rfl
  | step s s' i _ hp _ ih => exact le_trans (cost_lt O w s i hp).le ih

theorem Reach.trans {P O w} {s s' s'' : State} (h : Reach P O w s s') (h' : Reach P O w s' s'') :
    Reach P O w s s'' := by
  induction h with
  | refl => exact h'
  | step s s' i h1 h2 _ ih => exact Reach.step _ _ _ h1 h2 (ih h')

theorem exec_halted {P : Program} {O w} {s : State} (h : isHalted P s = true) (n : ℕ) :
    exec P O w n s = PMF.pure (some s) := by
  cases n with
  | zero => simp [exec, h]
  | succ n =>
    unfold isHalted at h
    rw [exec]
    split <;> simp_all

theorem exec_of_reach {P : Program} {O w} {s s' : State} (h : Reach P O w s s')
    (hh : isHalted P s' = true) : ∀ n, s'.cost - s.cost ≤ n → exec P O w n s = PMF.pure (some s') := by
  induction h with
  | refl => intro n _; exact exec_halted hh n
  | step s s' i h1 h2 hr ih =>
    intro n hn
    have hlt := cost_lt O w s i h2
    have hle := hr.cost_le
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [exec, h1]
    have := ih hh m (by omega)
    cases i <;> simp_all [plain]


/-! ## words / cost bounds -/

theorem words_le {w W : ℕ} (hw : 1 ≤ w) {v : ℤ} (h : v.natAbs < 2 ^ (W * w)) : words w v ≤ W := by
  unfold words bitLen
  have h1 : Nat.size v.natAbs ≤ W * w := Nat.size_le.mpr h
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega)]
  have : (W.succ) * w = W * w + w := by rw [Nat.succ_mul]
  omega

theorem foldr_max_le (l : List ℕ) (W : ℕ) (h : ∀ x ∈ l, x ≤ W) : l.foldr max 0 ≤ W := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldr_cons]
    exact max_le (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem le_foldr_max (l : List ℕ) (x : ℕ) (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem instrCost_le {w W : ℕ} (hw : 1 ≤ w) (vals : List ℤ)
    (h : ∀ v ∈ vals, v.natAbs < 2 ^ (W * w)) : instrCost w vals ≤ (1 + W) ^ 2 := by
  unfold instrCost
  rw [one_mul]
  apply Nat.pow_le_pow_left
  have := foldr_max_le (vals.map (words w)) W (by
    intro x hx; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx; exact words_le hw (h v hv))
  omega

/-! ## Level bounds -/

def Lv (Y : ℕ) (n : ℕ) (v : ℤ) : Prop := (v.natAbs : ℤ) ≤ (Y : ℤ) ^ n

theorem lv_mul {Y a b : ℕ} {u v : ℤ} (hu : Lv Y a u) (hv : Lv Y b v) : Lv Y (a + b) (u * v) := by
  unfold Lv at *
  rw [Int.natAbs_mul, Nat.cast_mul, pow_add]
  exact mul_le_mul hu hv (by positivity) (by positivity)

theorem lv_mono {Y a b : ℕ} (hY : 1 ≤ Y) {u : ℤ} (hu : Lv Y a u) (hab : a ≤ b) : Lv Y b u := by
  unfold Lv at *
  exact le_trans hu (pow_le_pow_right₀ (by exact_mod_cast hY) hab)

theorem lv_add {Y a : ℕ} (hY : 2 ≤ Y) {u v : ℤ} (hu : Lv Y a u) (hv : Lv Y a v) :
    Lv Y (a + 1) (u + v) := by
  unfold Lv at *
  have h1 : ((u + v).natAbs : ℤ) ≤ u.natAbs + v.natAbs := by exact_mod_cast Int.natAbs_add_le u v
  have hY' : (2 : ℤ) ≤ Y := by exact_mod_cast hY
  rw [pow_succ]
  nlinarith [pow_nonneg (show (0:ℤ) ≤ Y by omega) a]

theorem lv_sub {Y a : ℕ} (hY : 2 ≤ Y) {u v : ℤ} (hu : Lv Y a u) (hv : Lv Y a v) :
    Lv Y (a + 1) (u - v) := by
  rw [sub_eq_add_neg]; apply lv_add hY hu; unfold Lv at *; simpa using hv

theorem lv_fdiv {Y a : ℕ} {u v : ℤ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : Lv Y a u) :
    Lv Y a (Int.fdiv u v) := by
  unfold Lv at *
  rw [Int.fdiv_eq_ediv_of_nonneg _ hv0]
  refine le_trans ?_ hu
  have h1 : 0 ≤ u / v := Int.ediv_nonneg hu0 hv0
  have h2 : u / v ≤ u := Int.ediv_le_self v hu0
  omega

theorem lv_nat {Y a : ℕ} (n : ℕ) (h : n ≤ Y ^ a) : Lv Y a (n : ℤ) := by
  unfold Lv; simp; exact_mod_cast h

/-! ## Runs with cost -/

def Run (P : Program) (O : Oracle) (w C : ℕ) (s : State) (pc' : ℕ) (n : ℕ)
    (Q : (ℕ → ℤ) → Prop) : Prop :=
  ∃ s', Reach P O w s s' ∧ s'.pc = pc' ∧ s'.cost ≤ s.cost + n * C ∧ Q s'.mem

theorem run_done {P O w C} {s : State} {pc' n : ℕ} {Q : (ℕ → ℤ) → Prop} (h1 : s.pc = pc')
    (h2 : Q s.mem) : Run P O w C s pc' n Q := ⟨s, Reach.refl s, h1, by nlinarith, h2⟩

theorem run_step {P O w C} {s : State} {pc' n : ℕ} {Q : (ℕ → ℤ) → Prop} (i : Instr)
    (hi : P[s.pc]? = some i) (hp : plain i = true)
    (hc : (stepDet O w s i).cost ≤ s.cost + C) (h : Run P O w C (stepDet O w s i) pc' n Q) :
    Run P O w C s pc' (n + 1) Q := by
  obtain ⟨s', h1, h2, h3, h4⟩ := h
  exact ⟨s', Reach.step _ _ _ hi hp h1, h2, by rw [Nat.add_mul]; omega, h4⟩

theorem run_mono {P O w C} {s : State} {pc' k k' : ℕ} {Q Q' : (ℕ → ℤ) → Prop}
    (h : Run P O w C s pc' k Q) (hk : k ≤ k') (hQ : ∀ m, Q m → Q' m) :
    Run P O w C s pc' k' Q' := by
  obtain ⟨s', h1, h2, h3, h4⟩ := h
  exact ⟨s', h1, h2, le_trans h3 (by have := Nat.mul_le_mul_right C hk; omega), hQ _ h4⟩

theorem run_seq {P O w C} {s : State} {pc1 pc2 k1 k2 : ℕ} {Q1 Q2 : (ℕ → ℤ) → Prop}
    (h : Run P O w C s pc1 k1 Q1)
    (h' : ∀ s1 : State, s1.pc = pc1 → Q1 s1.mem → Run P O w C s1 pc2 k2 Q2) :
    Run P O w C s pc2 (k1 + k2) Q2 := by
  obtain ⟨s1, h1, h2, h3, h4⟩ := h
  obtain ⟨s2, h5, h6, h7, h8⟩ := h' s1 h2 h4
  exact ⟨s2, h1.trans h5, h6, by rw [Nat.add_mul]; omega, h8⟩

open Instr in
def prog (M Z : ℕ) : Program :=
  [ copy 2 0, const 3 16, add 2 2 3,
    const 1 20, jlt 2 1 11, sub 1 2 3, load 1 1, store 2 1, div 1 3 3, sub 2 2 1, jmp 3,
    -- 11
    const 15 5, sub 4 0 15, const 15 2, div 4 4 15,
    const 15 15, add 13 0 15, load 5 13, const 15 16, add 13 0 15, load 6 13,
    const 15 (M : ℤ), mul 7 4 15, const 15 1, add 7 7 15, const 15 2, div 7 7 15,
    const 15 (Z : ℤ), mul 7 7 15, mul 13 4 15, sub 8 7 13, mul 8 8 5, div 8 8 5, mul 9 7 6,
    const 10 20, const 11 17, copy 12 4, const 15 1,
    -- 38
    jz 12 50, load 13 10, mul 13 13 9, add 10 10 15, load 14 10, mul 14 14 5, div 13 13 14,
    store 11 13, add 10 10 15, add 11 11 15, sub 12 12 15, jmp 38,
    -- 50
    store 11 8,
    add 0 4 15, const 3 17, add 1 0 3, copy 2 17, store 1 2, const 3 1, add 1 1 3,
    copy 2 18, store 1 2, add 1 1 3, copy 2 19, store 1 2, const 1 4,
    -- 64
    jlt 0 1 72, const 3 16, add 2 1 3, load 2 2, store 1 2, const 3 1, add 1 1 3, jmp 64,
    -- 72
    const 3 17, add 1 0 3, const 3 2, add 3 1 3, load 3 3, const 2 1, add 2 1 2, load 2 2,
    load 1 1 ]

example (M Z : ℕ) : (prog M Z)[38]? = some (Instr.jz 12 50) := rfl
example (M Z : ℕ) : (prog M Z)[64]? = some (Instr.jlt 0 1 72) := rfl
example (M Z : ℕ) : (prog M Z)[81]? = none := rfl

theorem lv_le {Y : ℕ} (hY : 1 ≤ Y) {v : ℤ} (h0 : 0 ≤ v) (h : v ≤ Y) : Lv Y 6 v := by
  unfold Lv
  have : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg h0
  rw [this]
  calc v ≤ (Y:ℤ) := h
    _ = (Y:ℤ) ^ 1 := (pow_one _).symm
    _ ≤ (Y:ℤ) ^ 6 := pow_le_pow_right₀ (by exact_mod_cast hY) (by norm_num)

section
variable (M Z : ℕ) (O : Oracle) (w Y W : ℕ) (hw : 1 ≤ w) (hY : 2 ≤ Y) (hYW : Y ^ 6 < 2 ^ (W * w))
include hw hY hYW

omit hY in
theorem cstep {vals : List ℤ} (c : ℕ) (h : ∀ v ∈ vals, Lv Y 6 v) :
    c + instrCost w vals ≤ c + (1 + W) ^ 2 := by
  apply Nat.add_le_add_left
  apply instrCost_le hw
  intro v hv
  have := h v hv
  unfold Lv at this
  have h2 : (v.natAbs : ℤ) < 2 ^ (W * w) := lt_of_le_of_lt this (by exact_mod_cast hYW)
  exact_mod_cast h2

theorem phaseA_loop (inp : List ℤ) (L : ℕ) (hL : 5 ≤ L)
    (hin : ∀ k, Lv Y 1 (inp.getD k 0)) (hLY : L + 40 ≤ Y) :
    ∀ j, 3 ≤ j → j ≤ L → ∀ (m : ℕ → ℤ) (c : ℕ),
      m 0 = L → m 2 = ((j + 16 : ℕ) : ℤ) → m 3 = 16 →
      (∀ a, 4 ≤ a → m a = if j + 16 < a then inp.getD (a - 17) 0 else inp.getD (a - 1) 0) →
      Run (prog M Z) O w ((1 + W) ^ 2) ⟨3, m, c⟩ 11 ((j - 3) * 8 + 2)
        (fun m' => m' 0 = L ∧ ∀ a, 20 ≤ a → m' a = inp.getD (a - 17) 0) := by
  intro j hj3 hjL
  induction j, hj3 using Nat.le_induction with
  | base =>
    intro m c h0 h2 h3 ha
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h2]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    rw [if_pos (by simp [upd, Function.update_apply, h2])]
    refine run_done rfl ⟨by simp [upd, Function.update_apply, h0], ?_⟩
    intro a ha20
    simp only [upd, Function.update_apply, show a ≠ 1 by omega, if_false]
    rw [ha a (by omega), if_pos (by omega)]
  | succ j hj ih =>
    intro m c h0 h2 h3 ha
    have hj' : ¬ ((j:ℤ) + 1 + 16 < 20) := by omega
    have hj0 : j ≠ 0 := by omega
    have hT : ((j:ℤ) + 1 + 16).toNat = j + 17 := by omega
    have hj1 : j ≠ 1 := by omega
    have hj2 : j ≠ 2 := by omega
    have hmj : m (j + 1) = inp.getD j 0 := by rw [ha (j+1) (by omega), if_neg (by omega)]; simp
    refine run_mono (k := (j - 3) * 8 + 2 + 8) ?_ (by omega) (fun _ h => h)
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h2]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    rw [if_neg (by simp [upd, Function.update_apply, h2]; omega)]
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h2, h3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h2, h3, hj0, hmj, hT]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h2, h3, hj0, hmj, hT]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h2, h3, hj0, hmj, hT]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h2, h3, hj0, hmj, hT]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · simp only [stepDet]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
    refine ih (by omega) _ _ ?_ ?_ ?_ ?_
    · simp [upd, Function.update_apply, h0, h2, hT]
    · simp [upd, Function.update_apply, h2, hT, h3]; push_cast; ring
    · simp [upd, Function.update_apply, h3, h2, hT]
    · intro a ha4
      simp [upd, Function.update_apply, h2, h3, hT, show a ≠ 1 by omega, show a ≠ 2 by omega, hj0, hmj]
      split_ifs with h h' h'
      · subst h; simp
      · omega
      · rw [ha a ha4, if_pos (by omega)]; simp
      · rw [ha a ha4, if_neg (by omega)]; simp


def qv (K M Z : ℕ) : ℤ := Int.fdiv ((K : ℤ) * M + 1) 2 * Z
def Tbv (K M Z : ℕ) (Tn : ℤ) : ℤ := Int.fdiv ((qv K M Z - K * Z) * Tn) Tn

theorem phaseB (inp : List ℤ) (K : ℕ) (hK : 2 ≤ K) (Tn Td : ℤ)
    (hTn : inp.getD (2 * K + 3) 0 = Tn) (hTd : inp.getD (2 * K + 4) 0 = Td)
    (hTn0 : 0 ≤ Tn) (hTd0 : 0 ≤ Td) (hTnY : Lv Y 1 Tn) (hTdY : Lv Y 1 Td)
    (hKY : 2 * K + 45 ≤ Y) (hMY : M + 40 ≤ Y) (hM2 : 2 ≤ M) (hZ : Z ≤ 1)
    (m : ℕ → ℤ) (c : ℕ) (h0 : m 0 = ((2 * K + 5 : ℕ) : ℤ))
    (ha : ∀ a, 20 ≤ a → m a = inp.getD (a - 17) 0) :
    Run (prog M Z) O w ((1 + W) ^ 2) ⟨11, m, c⟩ 38 27
      (fun m' => m' 0 = ((2 * K + 5 : ℕ) : ℤ) ∧ m' 4 = K ∧ m' 5 = Tn ∧ m' 8 = Tbv K M Z Tn ∧
        m' 9 = qv K M Z * Td ∧ m' 10 = 20 ∧ m' 11 = 17 ∧ m' 12 = K ∧ m' 15 = 1 ∧
        ∀ a, 20 ≤ a → m' a = inp.getD (a - 17) 0) := by
  have hY1 : 1 ≤ Y := by omega
  have e1 : Int.fdiv ((2 * (K:ℤ) + 5) - 5) 2 = K := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]; omega
  have e2 : (((2 * (K:ℤ) + 5) + 15)).toNat = 2 * K + 20 := by omega
  have e3 : (((2 * (K:ℤ) + 5) + 16)).toNat = 2 * K + 21 := by omega
  have e4 : m (2 * K + 20) = Tn := by rw [ha _ (by omega), ← hTn]; congr 1
  have e5 : m (2 * K + 21) = Td := by rw [ha _ (by omega), ← hTd]; congr 1
  have lK : Lv Y 1 (K : ℤ) := by unfold Lv; simp; omega
  have lM : Lv Y 1 (M : ℤ) := by unfold Lv; simp; omega
  have lZ : Lv Y 1 (Z : ℤ) := by unfold Lv; simp; omega
  have l1 : Lv Y 2 (1 : ℤ) := by unfold Lv; simp; nlinarith
  have lKM : Lv Y 2 ((K : ℤ) * M) := lv_mul lK lM
  have lKM1 : Lv Y 3 ((K : ℤ) * M + 1) := lv_add hY lKM l1
  have hKM0 : (0:ℤ) ≤ (K : ℤ) * M + 1 := by positivity
  have lq0 : Lv Y 3 (Int.fdiv ((K : ℤ) * M + 1) 2) := lv_fdiv hKM0 (by norm_num) lKM1
  have lq : Lv Y 4 (qv K M Z) := lv_mul lq0 lZ
  have lKZ : Lv Y 4 ((K : ℤ) * Z) := lv_mono hY1 (lv_mul lK lZ) (by norm_num)
  have lqKZ : Lv Y 5 (qv K M Z - K * Z) := lv_sub hY lq lKZ
  have hq0 : (K : ℤ) * Z ≤ qv K M Z := by
    unfold qv
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
    have h2M : (2:ℤ) ≤ M := by exact_mod_cast hM2
    have : (2:ℤ) * K ≤ K * M := by nlinarith
    omega
  have lqKZT : Lv Y 6 ((qv K M Z - K * Z) * Tn) := lv_mul lqKZ hTnY
  have lTb : Lv Y 6 (Tbv K M Z Tn) := lv_fdiv (mul_nonneg (by linarith) hTn0) hTn0 lqKZT
  have lQ : Lv Y 5 (qv K M Z * Td) := lv_mul lq hTdY
  have l6 : ∀ {a : ℕ} {v : ℤ}, Lv Y a v → a ≤ 6 → Lv Y 6 v := fun h h' => lv_mono hY1 h h'
  have lK6 := l6 lK (by norm_num)
  have lM6 := l6 lM (by norm_num)
  have lZ6 := l6 lZ (by norm_num)
  have lKM6 := l6 lKM (by norm_num)
  have lKM16 := l6 lKM1 (by norm_num)
  have lq06 := l6 lq0 (by norm_num)
  have lq6 := l6 lq (by norm_num)
  have lKZ6 := l6 lKZ (by norm_num)
  have lqKZ6 := l6 lqKZ (by norm_num)
  have lQ6 := l6 lQ (by norm_num)
  have lTn6 := l6 hTnY (by norm_num)
  have lTd6 := l6 hTdY (by norm_num)
  push_cast at h0
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
  · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, e1, e2, e4, e3, e5]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
  refine run_done rfl ?_
  simp only [upd, Function.update_apply]
  refine ⟨by simp [h0], by simp [h0, e1], by simp [h0, e1, e2, e4], by simp [h0, e1, e2, e4, e3, e5, Tbv, qv],
    by simp [h0, e1, e2, e4, e3, e5, qv], by simp, by simp, by simp [h0, e1], by simp, ?_⟩
  intro a ha20
  simp [show a ≠ 15 by omega, show a ≠ 13 by omega, show a ≠ 12 by omega, show a ≠ 11 by omega,
    show a ≠ 10 by omega, show a ≠ 9 by omega, show a ≠ 8 by omega, show a ≠ 7 by omega,
    show a ≠ 6 by omega, show a ≠ 5 by omega, show a ≠ 4 by omega, ha a ha20]

def outv (inp : List ℤ) (Q Tn : ℤ) (k : ℕ) : ℤ :=
  Int.fdiv (inp.getD (3 + 2 * k) 0 * Q) (inp.getD (4 + 2 * k) 0 * Tn)

theorem phaseC (inp : List ℤ) (hin : ∀ k, Lv Y 1 (inp.getD k 0)) (K : ℕ) (Tn Q Tb : ℤ)
    (hTn0 : 0 ≤ Tn) (hQ0 : 0 ≤ Q) (hTnY : Lv Y 1 Tn) (hQY : Lv Y 5 Q) (hTbY : Lv Y 6 Tb)
    (hnn : ∀ k, k < K → 0 ≤ inp.getD (3 + 2 * k) 0 ∧ 0 ≤ inp.getD (4 + 2 * k) 0)
    (hKY : 2 * K + 45 ≤ Y) :
    ∀ n i, i + n = K → ∀ (m : ℕ → ℤ) (c : ℕ),
      m 0 = ((2 * K + 5 : ℕ) : ℤ) → m 4 = K → m 5 = Tn → m 8 = Tb → m 9 = Q →
      m 10 = ((20 + 2 * i : ℕ) : ℤ) → m 11 = ((17 + i : ℕ) : ℤ) → m 12 = (n : ℤ) → m 15 = 1 →
      (∀ a, 17 ≤ a → a < 17 + i → m a = outv inp Q Tn (a - 17)) →
      (∀ a, 20 + 2 * i ≤ a → m a = inp.getD (a - 17) 0) →
      Run (prog M Z) O w ((1 + W) ^ 2) ⟨38, m, c⟩ 51 (n * 12 + 2)
        (fun m' => m' 0 = ((2 * K + 5 : ℕ) : ℤ) ∧ m' 4 = K ∧ m' 15 = 1 ∧
          ∀ a, 17 ≤ a → a ≤ 17 + K → m' a = if a < 17 + K then outv inp Q Tn (a - 17) else Tb) := by
  have hY1 : 1 ≤ Y := by omega
  intro n
  induction n with
  | zero =>
    intro i hi m c h0 h4 h5 h8 h9 h10 h11 h12 h15 hlo hhi
    simp only [add_zero] at hi
    subst hi
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h12]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    rw [if_pos (by simp [h12])]
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h11, h8]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_done rfl ?_
    simp only [upd, Function.update_apply]
    have ht : ((17:ℤ) + (i:ℤ)).toNat = 17 + i := by omega
    refine ⟨by simp [h0, h11, ht] <;> omega, by simp [h4, h11, ht] <;> omega,
      by simp [h15, h11, ht] <;> omega, ?_⟩
    intro a ha1 ha2
    simp [h11, ht]
    split_ifs with h1 h2 h2
    · omega
    · exact h8
    · exact hlo a ha1 h2
    · omega
  | succ n ih =>
    intro i hi m c h0 h4 h5 h8 h9 h10 h11 h12 h15 hlo hhi
    have hiK : i < K := by omega
    obtain ⟨hn1, hn2⟩ := hnn i hiK
    have e1 : m (20 + 2 * i) = inp.getD (3 + 2 * i) 0 := by rw [hhi _ le_rfl]; congr 1; omega
    have e2 : m (21 + 2 * i) = inp.getD (4 + 2 * i) 0 := by rw [hhi _ (by omega)]; congr 1; omega
    have l1 := lv_mono hY1 (hin (3 + 2 * i)) (show 1 ≤ 6 by norm_num)
    have l2 := lv_mono hY1 (hin (4 + 2 * i)) (show 1 ≤ 6 by norm_num)
    have l3 : Lv Y 6 (inp.getD (3 + 2 * i) 0 * Q) := lv_mul (hin _) hQY
    have l4 : Lv Y 6 (inp.getD (4 + 2 * i) 0 * Tn) := lv_mono hY1 (lv_mul (hin _) hTnY) (by norm_num)
    have l5 : Lv Y 6 (outv inp Q Tn i) := lv_fdiv (mul_nonneg hn1 hQ0) (mul_nonneg hn2 hTn0) l3
    have lQ := lv_mono hY1 hQY (show 5 ≤ 6 by norm_num)
    have lT := lv_mono hY1 hTnY (show 1 ≤ 6 by norm_num)
    simp only [List.getD_eq_getElem?_getD] at l1 l2 l3 l4
    have l5' : Lv Y 6 (Int.fdiv (inp[3 + 2 * i]?.getD 0 * Q) (inp[4 + 2 * i]?.getD 0 * Tn)) := by
      simpa [outv] using l5
    have q10 : 21 + 2 * i ≠ 10 := by omega
    have q13 : 21 + 2 * i ≠ 13 := by omega
    have q14 : 21 + 2 * i ≠ 14 := by omega
    have p1 : ((20:ℤ) + 2 * (i:ℤ)).toNat = 20 + 2 * i := by omega
    have p2 : ((20:ℤ) + 2 * (i:ℤ) + 1).toNat = 21 + 2 * i := by omega
    have p3 : ((17:ℤ) + (i:ℤ)).toNat = 17 + i := by omega
    refine run_mono (k := n * 12 + 2 + 12) ?_ (by ring_nf; omega) (fun _ h => h)
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h12]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    rw [if_neg (by simp [h12]; omega)]
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15, p2, e2, q10, q13, q14]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · simp only [stepDet]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
    have r1 : 17 + i ≠ 0 := by omega
    have r2 : 17 + i ≠ 4 := by omega
    have r3 : 17 + i ≠ 5 := by omega
    have r4 : 17 + i ≠ 8 := by omega
    have r5 : 17 + i ≠ 9 := by omega
    have r6 : 17 + i ≠ 10 := by omega
    have r7 : 17 + i ≠ 11 := by omega
    have r8 : 17 + i ≠ 12 := by omega
    have r9 : 17 + i ≠ 15 := by omega
    refine ih (i + 1) (by omega) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [upd, Function.update_apply]
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r1] <;> omega
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r2] <;> omega
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r3] <;> omega
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r4] <;> omega
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r5] <;> omega
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r6] <;> first | omega | (push_cast; ring)
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r7] <;> first | omega | (push_cast; ring)
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r8] <;> omega
    · simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, r9] <;> omega
    · intro a ha1 ha2
      simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, show a ≠ 10 by omega, show a ≠ 11 by omega, show a ≠ 12 by omega, show a ≠ 13 by omega, show a ≠ 14 by omega]
      split_ifs with h
      · subst h; simp [outv]
      · exact hlo a ha1 (by omega)
    · intro a ha1
      simp [h10, e1, p1, h9, h15, p2, e2, h5, q10, q13, q14, h11, p3, h0, h4, h8, h12, show a ≠ 10 by omega, show a ≠ 11 by omega, show a ≠ 12 by omega, show a ≠ 13 by omega, show a ≠ 14 by omega]
      rw [if_neg (by omega)]
      simpa using hhi a (by omega)

theorem phaseD_loop (K : ℕ) (hK : 2 ≤ K) (hKY : 2 * K + 45 ≤ Y) (v : ℕ → ℤ)
    (hv : ∀ k, Lv Y 6 (v k)) :
    ∀ n j, j + n = K + 2 → 4 ≤ j → ∀ (m : ℕ → ℤ) (c : ℕ),
      m 0 = ((K + 1 : ℕ) : ℤ) → m 1 = (j : ℤ) →
      (∀ a, 4 ≤ a → a < j → m a = v (a - 1)) →
      (∀ a, j + 16 ≤ a → a ≤ K + 17 → m a = v (a - 17)) →
      m (K + 18) = v 0 → m (K + 19) = v 1 → m (K + 20) = v 2 →
      Run (prog M Z) O w ((1 + W) ^ 2) ⟨64, m, c⟩ 81 (n * 8 + 10)
        (fun m' => m' 0 = ((K + 1 : ℕ) : ℤ) ∧ ∀ k, k ≤ K → m' (k + 1) = v k) := by
  have hY1 : 1 ≤ Y := by omega
  intro n
  induction n with
  | zero =>
    intro j hj hj4 m c h0 h1 hlo hhi hs0 hs1 hs2
    simp only [add_zero] at hj
    subst hj
    push_cast at h0 h1
    have t1 : ((K:ℤ) + 1 + 17).toNat = K + 18 := by omega
    have t2 : ((K:ℤ) + 1 + 17 + 2).toNat = K + 20 := by omega
    have t3 : ((K:ℤ) + 1 + 17 + 1).toNat = K + 19 := by omega
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    rw [if_pos (by simp [h0, h1])]
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, t2, hs2]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, t2, hs2]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, t2, hs2]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, t2, hs2, t3, hs1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, t2, hs2, t3, hs1, hs0]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_done rfl ⟨?_, ?_⟩
    · simp [upd, Function.update_apply, h0]
    · intro k hk
      simp [upd, Function.update_apply, h0, h1, t1, t2, t3, hs0, hs1, hs2]
      split_ifs <;> first | omega | (rw [hlo (k + 1) (by omega) (by omega)]; simp; done) | (subst_vars; simp_all; done)
  | succ n ih =>
    intro j hj hj4 m c h0 h1 hlo hhi hs0 hs1 hs2
    push_cast at h0
    have t1 : ((j:ℤ) + 16).toNat = j + 16 := by omega
    have e1 : m (j + 16) = v (j - 1) := by rw [hhi _ le_rfl (by omega)]; congr 1
    have q1 : j + 16 ≠ 1 := by omega
    have q2 : j + 16 ≠ 2 := by omega
    have q3 : j + 16 ≠ 3 := by omega
    refine run_mono (k := n * 8 + 10 + 8) ?_ (by ring_nf; omega) (fun _ h => h)
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    rw [if_neg (by simp [h0, h1]; omega)]
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, e1, q1, q2, q3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, e1, q1, q2, q3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, e1, q1, q2, q3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, e1, q1, q2, q3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, e1, q1, q2, q3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h1, t1, e1, q1, q2, q3]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · simp only [stepDet]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
    have tj : ((j:ℤ)).toNat = j := by omega
    have r0 : j ≠ 0 := by omega
    have r1 : j ≠ 1 := by omega
    have r2 : j ≠ 2 := by omega
    have r3 : j ≠ 3 := by omega
    refine ih (j + 1) (by omega) (by omega) _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals simp only [upd, Function.update_apply]
    · simp [h0, h1, t1, e1, q1, q2, q3, tj, r0] <;> omega
    · simp [h0, h1, t1, e1, q1, q2, q3, tj, r1] <;> omega
    · intro a ha1 ha2
      simp [h0, h1, t1, e1, q1, q2, q3, tj, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega]
      split_ifs with h
      · subst h; simp [e1]
      · exact hlo a ha1 (by omega)
    · intro a ha1 ha2
      simp [h0, h1, t1, e1, q1, q2, q3, tj, show a ≠ 1 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega]
      rw [if_neg (by omega)]
      exact hhi a (by omega) ha2
    · simp [h0, h1, t1, e1, q1, q2, q3, tj, show K + 18 ≠ j by omega, hs0]
    · simp [h0, h1, t1, e1, q1, q2, q3, tj, show K + 19 ≠ j by omega, hs1]
    · simp [h0, h1, t1, e1, q1, q2, q3, tj, show K + 20 ≠ j by omega, hs2]

theorem phaseD (K : ℕ) (hK : 2 ≤ K) (hKY : 2 * K + 45 ≤ Y) (v : ℕ → ℤ)
    (hv : ∀ k, Lv Y 6 (v k)) (m : ℕ → ℤ) (c : ℕ)
    (h0 : m 0 = ((2 * K + 5 : ℕ) : ℤ)) (h4 : m 4 = K) (h15 : m 15 = 1)
    (hm : ∀ a, 17 ≤ a → a ≤ 17 + K → m a = v (a - 17)) :
    Run (prog M Z) O w ((1 + W) ^ 2) ⟨51, m, c⟩ 81 (13 + ((K - 2) * 8 + 10))
        (fun m' => m' 0 = ((K + 1 : ℕ) : ℤ) ∧ ∀ k, k ≤ K → m' (k + 1) = v k) := by
  have hY1 : 1 ≤ Y := by omega
  have t1 : ((K:ℤ) + 1 + 17).toNat = K + 18 := by omega
  have t2 : ((K:ℤ) + 1 + 17 + 1).toNat = K + 19 := by omega
  have t3 : ((K:ℤ) + 1 + 17 + 1 + 1).toNat = K + 20 := by omega
  have e0 : m 17 = v 0 := by rw [hm 17 (by omega) (by omega)]
  have e1 : m 18 = v 1 := by rw [hm 18 (by omega) (by omega)]
  have e2 : m 19 = v 2 := by rw [hm 19 (by omega) (by omega)]
  have n1 : K + 18 ≠ 18 := by omega
  have n2 : K + 18 ≠ 19 := by omega
  have n3 : K + 19 ≠ 19 := by omega
  have n4 : K + 18 ≠ 17 := by omega
  have kn0 : K ≠ 0 := by omega
  have kn1 : K ≠ 1 := by omega
  push_cast at h0
  refine run_seq (pc1 := 64) (Q1 := fun m => m 0 = ((K + 1 : ℕ) : ℤ) ∧ m 1 = ((4:ℕ):ℤ) ∧
      (∀ a, 4 ≤ a → a < 4 → m a = v (a - 1)) ∧
      (∀ a, 4 + 16 ≤ a → a ≤ K + 17 → m a = v (a - 17)) ∧
      m (K + 18) = v 0 ∧ m (K + 19) = v 1 ∧ m (K + 20) = v 2) ?_ ?_
  · refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_done rfl ?_
    simp only [upd, Function.update_apply]
    refine ⟨by simp [h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1], by simp [h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1], fun a h1 h2 => by omega, ?_, ?_, ?_, ?_⟩
    · intro a ha1 ha2
      simp [h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, show a ≠ 0 by omega, show a ≠ 1 by omega, show a ≠ 2 by omega,
        show a ≠ 3 by omega, show a ≠ K + 18 by omega, show a ≠ K + 19 by omega,
        show a ≠ K + 20 by omega]
      exact hm a (by omega) (by omega)
    · simp [h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]
    · simp [h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]
    · simp [h0, h4, h15, t1, t2, t3, e0, e1, e2, n1, n2, n3, n4, kn0, kn1]
  · rintro ⟨pc, m1, c1⟩ hpc ⟨g0, g1, g2, g3, g4, g5, g6⟩
    simp only at hpc; subst hpc
    exact phaseD_loop M Z O w Y W hw hY hYW K hK hKY v hv (K - 2) 4 (by omega) le_rfl m1 c1
      g0 g1 g2 g3 g4 g5 g6

theorem phaseA (inp : List ℤ) (L : ℕ) (hL : 5 ≤ L) (hlen : inp.length = L)
    (hin : ∀ k, Lv Y 1 (inp.getD k 0)) (hLY : L + 40 ≤ Y) :
    Run (prog M Z) O w ((1 + W) ^ 2) (initState inp) 11 (3 + ((L - 3) * 8 + 2))
        (fun m' => m' 0 = L ∧ ∀ a, 20 ≤ a → m' a = inp.getD (a - 17) 0) := by
  have hY1 : 1 ≤ Y := by omega
  refine run_seq (pc1 := 3) (Q1 := fun m => m 0 = L ∧ m 2 = ((L + 16 : ℕ) : ℤ) ∧ m 3 = 16 ∧
      (∀ a, 4 ≤ a → m a = if L + 16 < a then inp.getD (a - 17) 0 else inp.getD (a - 1) 0)) ?_ ?_
  · unfold initState
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, hlen]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, hlen]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_step _ rfl rfl ?_ ?_; on_goal 2 => simp only [stepDet]
    · (simp only [stepDet]; apply cstep _ _ _ hw hYW; simp [upd, Function.update_apply, hlen]; try and_intros; all_goals (first | assumption | (apply lv_le (by omega) <;> push_cast <;> omega) | (exact lv_mono (by omega) (hin _) (by norm_num)) | (exact hv _)))
    refine run_done rfl ?_
    simp only [upd, Function.update_apply]
    refine ⟨by simp [hlen], by simp [hlen], by simp, ?_⟩
    intro a ha
    simp [show a ≠ 0 by omega, show a ≠ 2 by omega, show a ≠ 3 by omega]
    intro h
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  · rintro ⟨pc, m1, c1⟩ hpc ⟨g0, g2, g3, ga⟩
    simp only at hpc; subst hpc
    exact phaseA_loop M Z O w Y W hw hY hYW inp L hL hin hLY L (by omega) le_rfl m1 c1 g0 g2 g3 ga

omit hw hYW in
theorem qbounds (K : ℕ) (Tn Td : ℤ) (hTn0 : 0 ≤ Tn) (hTnY : Lv Y 1 Tn) (hTdY : Lv Y 1 Td)
    (hKY : 2 * K + 45 ≤ Y) (hMY : M + 40 ≤ Y) (hM2 : 2 ≤ M) (hZ : Z ≤ 1) :
    (K : ℤ) * Z ≤ qv K M Z ∧ 0 ≤ qv K M Z ∧ Lv Y 5 (qv K M Z * Td) ∧ Lv Y 6 (Tbv K M Z Tn) := by
  have hY1 : 1 ≤ Y := by omega
  have lK : Lv Y 1 (K : ℤ) := by unfold Lv; simp; omega
  have lM : Lv Y 1 (M : ℤ) := by unfold Lv; simp; omega
  have lZ : Lv Y 1 (Z : ℤ) := by unfold Lv; simp; omega
  have l1 : Lv Y 2 (1 : ℤ) := by unfold Lv; simp; nlinarith
  have lKM : Lv Y 2 ((K : ℤ) * M) := lv_mul lK lM
  have lKM1 : Lv Y 3 ((K : ℤ) * M + 1) := lv_add hY lKM l1
  have hKM0 : (0:ℤ) ≤ (K : ℤ) * M + 1 := by positivity
  have lq0 : Lv Y 3 (Int.fdiv ((K : ℤ) * M + 1) 2) := lv_fdiv hKM0 (by norm_num) lKM1
  have lq : Lv Y 4 (qv K M Z) := lv_mul lq0 lZ
  have lKZ : Lv Y 4 ((K : ℤ) * Z) := lv_mono hY1 (lv_mul lK lZ) (by norm_num)
  have lqKZ : Lv Y 5 (qv K M Z - K * Z) := lv_sub hY lq lKZ
  have hq0 : (K : ℤ) * Z ≤ qv K M Z := by
    unfold qv
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num)]
    have h2M : (2:ℤ) ≤ M := by exact_mod_cast hM2
    have : (2:ℤ) * K ≤ K * M := by nlinarith
    omega
  have lqKZT : Lv Y 6 ((qv K M Z - K * Z) * Tn) := lv_mul lqKZ hTnY
  refine ⟨hq0, le_trans (by positivity) hq0, lv_mul lq hTdY,
    lv_fdiv (mul_nonneg (by linarith) hTn0) hTn0 lqKZT⟩

theorem full_run (inp : List ℤ) (K : ℕ) (hK : 2 ≤ K) (hlen : inp.length = 2 * K + 5)
    (hin : ∀ k, Lv Y 1 (inp.getD k 0)) (Tn Td : ℤ)
    (hTn : inp.getD (2 * K + 3) 0 = Tn) (hTd : inp.getD (2 * K + 4) 0 = Td)
    (hTn0 : 0 ≤ Tn) (hTd0 : 0 ≤ Td)
    (hnn : ∀ k, k < K → 0 ≤ inp.getD (3 + 2 * k) 0 ∧ 0 ≤ inp.getD (4 + 2 * k) 0)
    (hKY : 2 * K + 45 ≤ Y) (hMY : M + 40 ≤ Y) (hM2 : 2 ≤ M) (hZ : Z ≤ 1) :
    Run (prog M Z) O w ((1 + W) ^ 2) (initState inp) 81 (100 * K)
      (fun m' => m' 0 = ((K + 1 : ℕ) : ℤ) ∧ ∀ k, k ≤ K → m' (k + 1) =
         if k < K then outv inp (qv K M Z * Td) Tn k else Tbv K M Z Tn) := by
  have hY1 : 1 ≤ Y := by omega
  have hTnY : Lv Y 1 Tn := hTn ▸ hin _
  have hTdY : Lv Y 1 Td := hTd ▸ hin _
  obtain ⟨hq0, hq1, hQY, hTbY⟩ := qbounds M Z Y hY K Tn Td hTn0 hTnY hTdY hKY hMY hM2 hZ
  have hQ0 : 0 ≤ qv K M Z * Td := mul_nonneg hq1 hTd0
  refine run_mono ?_ (show (3 + ((2 * K + 5 - 3) * 8 + 2)) + (27 + ((K * 12 + 2) +
    (13 + ((K - 2) * 8 + 10)))) ≤ 100 * K by omega) (fun _ h => h)
  refine run_seq (phaseA M Z O w Y W hw hY hYW inp (2 * K + 5) (by omega) hlen hin (by omega)) ?_
  rintro ⟨pc, m1, c1⟩ hpc ⟨g0, ga⟩
  simp only at hpc; subst hpc
  refine run_seq (phaseB M Z O w Y W hw hY hYW inp K hK Tn Td hTn hTd hTn0 hTd0 hTnY hTdY hKY hMY
    hM2 hZ m1 c1 g0 ga) ?_
  rintro ⟨pc, m2, c2⟩ hpc ⟨f0, f4, f5, f8, f9, f10, f11, f12, f15, fa⟩
  simp only at hpc; subst hpc
  refine run_seq (phaseC M Z O w Y W hw hY hYW inp hin K Tn (qv K M Z * Td) (Tbv K M Z Tn) hTn0 hQ0
    hTnY hQY hTbY hnn hKY K 0 (by omega) m2 c2 f0 f4 f5 f8 f9 (by simpa using f10)
    (by simpa using f11) f12 f15 (fun a h1 h2 => by omega) (by simpa using fa)) ?_
  rintro ⟨pc, m3, c3⟩ hpc ⟨d0, d4, d15, da⟩
  simp only at hpc; subst hpc
  have hv : ∀ k, Lv Y 6 (if k < K then outv inp (qv K M Z * Td) Tn k else Tbv K M Z Tn) := by
    intro k
    split_ifs with hk
    · obtain ⟨a1, a2⟩ := hnn k hk
      exact lv_fdiv (mul_nonneg a1 hQ0) (mul_nonneg a2 hTn0) (lv_mul (hin _) hQY)
    · exact hTbY
  refine run_mono (phaseD M Z O w Y W hw hY hYW K hK hKY _ hv m3 c3 d0 d4 d15 ?_) le_rfl
    (fun _ h => h)
  intro a ha1 ha2
  have := da a ha1 (by omega)
  simp only at this
  rw [this]
  congr 1
  simp only [eq_iff_iff]; omega

end
theorem pInt_run (z : ℤ) (t : List ℤ) : StateT.run pInt (z :: t) = some (z, t) := rfl
theorem pNat_run (z : ℤ) (t : List ℤ) (hz : 0 ≤ z) : StateT.run pNat (z :: t) = some (z.toNat, t) := by
  simp [pNat, StateT.run_bind, pInt_run, hz]
theorem parse_map {α : Type} (l : List α) (rest : List ℤ) (g : α → ℤ) (hg : ∀ a ∈ l, 0 ≤ g a) :
    (l.mapM (fun I => do let z ← pNat; pure (I, z)) : Parser _).run (l.map g ++ rest) =
      some (l.map (fun I => (I, (g I).toNat)), rest) := by
  induction l generalizing rest with
  | nil => rfl
  | cons a t ih =>
    simp only [List.mapM_cons, List.map_cons, List.cons_append]
    have h1 := ih rest (fun x hx => hg x (by simp [hx]))
    have h2 := hg a (by simp)
    simp only [StateT.run_bind, pNat_run _ _ h2]
    simp only [StateT.run_pure] at *
    simp [StateT.run_bind] at h1 ⊢
    rw [h1]; rfl

theorem decodeL9_eq (N r : ℕ) (g : Finset (Fin N) → ℤ) (hg : ∀ I ∈ subsetsLe N (r + 1), 0 ≤ g I) (Tb : ℤ) (hTb : 0 ≤ Tb) :
    decodeL9 N r ((subsetsLe N (r + 1)).map g ++ [Tb]) =
      some (tableFn ((subsetsLe N (r + 1)).map (fun I => (I, (g I).toNat))) 0, Tb.toNat) := by
  unfold decodeL9 parseAll
  simp only [StateT.run_bind, parse_map _ _ g hg]
  simp [pNat_run _ _ hTb]

theorem find_map {β γ : Type} [DecidableEq β] (l : List β) (h : β → γ) (b : β)
    (hb : b ∈ l) : (l.map (fun I => (I, h I))).find? (fun p => decide (p.1 = b)) = some (b, h b) := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    rw [List.map_cons, List.find?_cons]
    by_cases hab : a = b
    · subst hab; simp
    · have : b ∈ t := by simpa [Ne.symm hab] using hb
      simp only [hab, decide_false]
      exact ih this

theorem tableFn_map {β γ : Type} [DecidableEq β] (l : List β) (h : β → γ) (d : γ) (b : β)
    (hb : b ∈ l) : tableFn (l.map (fun I => (I, h I))) d b = h b := by
  unfold tableFn; rw [find_map l h b hb]; rfl

theorem mem_subsetsLe (N k : ℕ) (I : Finset (Fin N)) (hI : I.card ≤ k) : I ∈ subsetsLe N k := by
  unfold subsetsLe
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_sublistsLen]
  refine ⟨I.card, by omega, (List.finRange N).filter (fun v => v ∈ I), ⟨List.filter_sublist, ?_⟩, ?_⟩
  · have hnd : ((List.finRange N).filter (fun v => v ∈ I)).Nodup := (List.nodup_finRange N).filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext v; simp
  · ext v; simp

theorem length_subsetsLe (N k : ℕ) :
    (subsetsLe N k).length = ∑ j ∈ Finset.range (k + 1), N.choose j := by
  induction k with
  | zero => simp [subsetsLe, List.length_sublistsLen]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold subsetsLe
    rw [List.range_succ, List.flatMap_append, List.length_append]
    simp [List.length_sublistsLen]

theorem ksum_le_pow (N k : ℕ) (hN : 2 ≤ N) : ∑ j ∈ Finset.range (k + 1), N.choose j ≤ 2 * N ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : N.choose (k + 1) ≤ N ^ (k + 1) := Nat.choose_le_pow N (k + 1)
    have h2 : 2 * N ^ k ≤ N ^ (k + 1) := by rw [pow_succ]; nlinarith [Nat.one_le_pow k N (by omega)]
    rw [pow_succ] at h1 h2 ⊢
    omega

theorem ksum_le_pow' (N k : ℕ) : ∑ j ∈ Finset.range (k + 1), N.choose j ≤ 2 * (N + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have h1 : N.choose (k + 1) ≤ N ^ (k + 1) := Nat.choose_le_pow N (k + 1)
    have h3 : N ^ (k + 1) ≤ N * (N + 1) ^ k := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have : 2 * (N + 1) ^ (k + 1) = 2 * (N + 1) ^ k * N + 2 * (N + 1) ^ k := by ring
    nlinarith

theorem ksum_ge (N k : ℕ) (hN : 1 ≤ N) (hk : 1 ≤ k) : 2 ≤ ∑ j ∈ Finset.range (k + 1), N.choose j := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have : ∑ j ∈ Finset.range 2, N.choose j ≤ ∑ j ∈ Finset.range (k + 1 + 1), N.choose j :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  have h2 : ∑ j ∈ Finset.range 2, N.choose j = 1 + N := by simp [Finset.sum_range_succ]
  omega

theorem ksum_one (k : ℕ) (hk : 1 ≤ k) : ∑ j ∈ Finset.range (k + 1), (1:ℕ).choose j = 2 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp [Finset.sum_range_succ]
    · rw [ih h, Nat.choose_eq_zero_of_lt (by omega)]

theorem fm_len {β : Type} (l : List β) (f g : β → ℤ) :
    (l.flatMap (fun b => [f b, g b])).length = 2 * l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.flatMap_cons, ih]; omega

theorem fm_get {β : Type} (l : List β) (f g : β → ℤ) (k : ℕ) (hk : k < l.length) :
    (l.flatMap (fun b => [f b, g b]))[2 * k]? = some (f l[k]) ∧
    (l.flatMap (fun b => [f b, g b]))[2 * k + 1]? = some (g l[k]) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    rw [List.flatMap_cons]
    cases k with
    | zero => simp
    | succ k =>
      have := ih k (by simpa using hk)
      rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
      simp only [List.length_cons, List.length_nil, List.getElem_cons_succ]
      refine ⟨?_, ?_⟩
      · rw [show 2 * (k + 1) - (0 + 1 + 1) = 2 * k by omega]; exact this.1
      · rw [show 2 * (k + 1) + 1 - (0 + 1 + 1) = 2 * k + 1 by omega]; exact this.2

theorem inp_facts (N r cD : ℕ) (ℓ : Finset (Fin N) → ℚ) (T : ℚ) :
    let inp : List ℤ := [(N : ℤ), (r : ℤ), (cD : ℤ)] ++ encPoint N (r + 1) ℓ ++ encRat T
    let l := subsetsLe N (r + 1)
    inp.length = 2 * l.length + 5 ∧
    inp.getD (2 * l.length + 3) 0 = T.num ∧ inp.getD (2 * l.length + 4) 0 = (T.den : ℤ) ∧
    ∀ k (hk : k < l.length), inp.getD (3 + 2 * k) 0 = (ℓ l[k]).num ∧
      inp.getD (4 + 2 * k) 0 = ((ℓ l[k]).den : ℤ) := by
  intro inp l
  have he : encPoint N (r + 1) ℓ = l.flatMap (fun I => [(ℓ I).num, ((ℓ I).den : ℤ)]) := rfl
  have hlen := fm_len l (fun I => (ℓ I).num) (fun I => ((ℓ I).den : ℤ))
  simp only [inp, he, encRat, List.append_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [hlen] <;> omega
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp <;> omega)]
    rw [List.getElem?_append_right (by simp [hlen] <;> omega)]
    simp [hlen]
  · simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp <;> omega)]
    rw [List.getElem?_append_right (by simp [hlen] <;> omega)]
    simp [hlen]
  · intro k hk
    have := fm_get l (fun I => (ℓ I).num) (fun I => ((ℓ I).den : ℤ)) k hk
    simp only [List.getD_eq_getElem?_getD]
    refine ⟨?_, ?_⟩
    · rw [List.getElem?_append_right (by simp <;> omega)]
      rw [List.getElem?_append_left (by simp [hlen] <;> omega)]
      simp only [List.length_cons, List.length_nil]
      rw [show 3 + 2 * k - (0 + 1 + 1 + 1) = 2 * k by omega, this.1]
      simp
    · rw [List.getElem?_append_right (by simp <;> omega)]
      rw [List.getElem?_append_left (by simp [hlen] <;> omega)]
      simp only [List.length_cons, List.length_nil]
      rw [show 4 + 2 * k - (0 + 1 + 1 + 1) = 2 * k + 1 by omega, this.2]
      simp


theorem lin_part {ι : Type} (F : Finset ι) (ℓ y b : ι → ℝ) (s T K ε Tb : ℝ) (hs : 0 < s) (hT : 0 < T)
    (hF : (F.card : ℝ) ≤ K) (hy : ∀ I ∈ F, 0 ≤ y I ∧ y I ≤ 1)
    (hb1 : ∀ I ∈ F, b I ≤ ℓ I * s / T) (hb2 : ∀ I ∈ F, ℓ I * s / T - 1 < b I)
    (hTb : Tb = s - K) (hsK : K ≤ s * ε) :
    (∑ I ∈ F, b I * y I < Tb → ∑ I ∈ F, ℓ I * y I < T) ∧
    (∑ I ∈ F, ℓ I * y I < (1 - ε) * T → ∑ I ∈ F, b I * y I < Tb) := by
  have hlow : s / T * ∑ I ∈ F, ℓ I * y I - K ≤ ∑ I ∈ F, b I * y I := by
    have h1 : ∑ I ∈ F, (ℓ I * s / T - 1) * y I ≤ ∑ I ∈ F, b I * y I :=
      Finset.sum_le_sum (fun I hI => mul_le_mul_of_nonneg_right (hb2 I hI).le (hy I hI).1)
    have h2 : ∑ I ∈ F, (ℓ I * s / T - 1) * y I = s / T * ∑ I ∈ F, ℓ I * y I - ∑ I ∈ F, y I := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun I _ => by ring)
    have h3 : ∑ I ∈ F, y I ≤ F.card := by
      have := Finset.sum_le_sum (fun I hI => (hy I hI).2)
      simpa using this
    linarith
  have hup : ∑ I ∈ F, b I * y I ≤ s / T * ∑ I ∈ F, ℓ I * y I := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun I hI => ?_)
    have := mul_le_mul_of_nonneg_right (hb1 I hI) (hy I hI).1
    calc b I * y I ≤ ℓ I * s / T * y I := this
      _ = s / T * (ℓ I * y I) := by ring
  have hsT : 0 < s / T := div_pos hs hT
  constructor
  · intro h
    have : s / T * ∑ I ∈ F, ℓ I * y I < s := by linarith
    have h2 : s / T * ∑ I ∈ F, ℓ I * y I < s / T * T := by rw [div_mul_cancel₀ _ hT.ne']; exact this
    exact lt_of_mul_lt_mul_left h2 hsT.le
  · intro h
    have : s / T * ∑ I ∈ F, ℓ I * y I < s / T * ((1 - ε) * T) := mul_lt_mul_of_pos_left h hsT
    have e : s / T * ((1 - ε) * T) = s - s * ε := by field_simp
    linarith

theorem fdiv_real (num : ℤ) (den q : ℕ) (Tn : ℤ) (Td : ℕ) (hnum : 0 ≤ num) (hden : 0 < den)
    (hTn : 0 < Tn) (hTd : 0 < Td) :
    0 ≤ Int.fdiv (num * ((q : ℤ) * Td)) (den * Tn) ∧
    ((Int.fdiv (num * ((q : ℤ) * Td)) (den * Tn) : ℤ) : ℝ) ≤ ((num : ℝ) / den) * q / ((Tn : ℝ) / Td) ∧
    ((num : ℝ) / den) * q / ((Tn : ℝ) / Td) - 1 < ((Int.fdiv (num * ((q : ℤ) * Td)) (den * Tn) : ℤ) : ℝ) := by
  have hb : (0:ℤ) < den * Tn := by positivity
  rw [Int.fdiv_eq_ediv_of_nonneg _ hb.le]
  set a := num * ((q : ℤ) * Td)
  set b := (den : ℤ) * Tn
  have ha : 0 ≤ a := by positivity
  have h1 : a / b * b ≤ a := Int.ediv_mul_le a hb.ne'
  have h2 : a < (a / b + 1) * b := Int.lt_ediv_add_one_mul_self a hb
  have e : ((num : ℝ) / den) * q / ((Tn : ℝ) / Td) = (a : ℝ) / (b : ℝ) := by
    simp only [a, b]; push_cast
    have : (den : ℝ) ≠ 0 := by positivity
    have : (Tn : ℝ) ≠ 0 := by exact_mod_cast hTn.ne'
    have : (Td : ℝ) ≠ 0 := by positivity
    field_simp
  rw [e]
  have hbR : (0:ℝ) < b := by exact_mod_cast hb
  refine ⟨Int.ediv_nonneg ha hb.le, ?_, ?_⟩
  · rw [le_div_iff₀ hbR]; exact_mod_cast h1
  · have : (a : ℝ) < ((a / b : ℤ) + 1) * b := by exact_mod_cast h2
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hbR]; linarith

theorem bound_pos (N cD K M r : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1) (hN : 1 ≤ N) (hcD : 1 ≤ cD)
    (hK1 : N = 1 → K = 2) (hK2 : 2 ≤ N → K ≤ 2 * N ^ (r + 1)) (hM : (M : ℝ) < 2 / ε + 1) :
    (N : ℝ) * cD * (((K * M + 1) / 2 : ℕ) : ℝ) ≤ 2 * (cD : ℝ) ^ 2 * (N : ℝ) ^ (r + 3) / ε + 1 := by
  have hcR : (1:ℝ) ≤ cD := by exact_mod_cast hcD
  have hie : 1 < 1 / ε := by rw [lt_div_iff₀ hε0]; linarith
  rcases Nat.eq_or_lt_of_le hN with h | h
  · subst h
    have hK := hK1 rfl
    subst hK
    have : (2 * M + 1) / 2 = M := by omega
    rw [this]
    simp only [Nat.cast_one, one_pow, mul_one, one_mul]
    have h3 : (cD : ℝ) * M ≤ cD * (2 / ε + 1) := mul_le_mul_of_nonneg_left hM.le (by positivity)
    have h4 : (cD : ℝ) * (2 / ε + 1) ≤ 2 * cD ^ 2 / ε + 1 := by
      have : 2 * (cD:ℝ) ^ 2 / ε + 1 - cD * (2 / ε + 1) = (cD - 1) * (2 * cD * (1 / ε) - 1) := by ring
      have : 0 ≤ ((cD:ℝ) - 1) * (2 * cD * (1 / ε) - 1) := mul_nonneg (by linarith) (by nlinarith)
      linarith
    linarith
  · have hN2 : 2 ≤ N := h
    have hK := hK2 hN2
    have hNR : (2:ℝ) ≤ N := by exact_mod_cast hN2
    have hq : (((K * M + 1) / 2 : ℕ) : ℝ) ≤ ((K : ℝ) * M + 1) / 2 := by
      have := (Nat.cast_div_le (α := ℝ) (m := K * M + 1) (n := 2)); push_cast at this; exact this
    set P : ℝ := (N : ℝ) ^ (r + 1) with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
    have hKR : (K : ℝ) ≤ 2 * P := by rw [hP]; exact_mod_cast hK
    have hM' : (M : ℝ) ≤ 3 / ε := by
      have : 2 / ε + 1 ≤ 3 / ε := by
        have : 1 ≤ 1 / ε := hie.le
        have e1 : 3 / ε = 2 / ε + 1 / ε := by ring
        linarith
      linarith
    have hKM : (K : ℝ) * M ≤ 2 * P * (3 / ε) :=
      mul_le_mul hKR hM' (by positivity) (by positivity)
    have hq2 : (((K * M + 1) / 2 : ℕ) : ℝ) ≤ 7 / 2 * P / ε := by
      have : (1:ℝ) ≤ P / ε := by rw [le_div_iff₀ hε0]; nlinarith
      have e2 : 2 * P * (3 / ε) = 6 * (P / ε) := by ring
      have e3 : 7 / 2 * P / ε = 7 / 2 * (P / ε) := by ring
      rw [e3]; linarith
    have hNc : (0:ℝ) ≤ N * cD := by positivity
    have h5 : (N : ℝ) * cD * (((K * M + 1) / 2 : ℕ) : ℝ) ≤ N * cD * (7 / 2 * P / ε) :=
      mul_le_mul_of_nonneg_left hq2 hNc
    have e4 : (N : ℝ) ^ (r + 3) = N ^ 2 * P := by rw [hP]; ring
    rw [e4]
    have h6 : (N : ℝ) * cD * (7 / 2 * P / ε) ≤ 2 * (cD : ℝ) ^ 2 * (N ^ 2 * P) / ε := by
      have : (N : ℝ) * cD * (7 / 2 * P / ε) = (7 / 2 * N * cD * P) / ε := by ring
      rw [this, div_le_div_iff_of_pos_right hε0]
      have : (7 / 2 : ℝ) * N * cD * P ≤ 2 * cD ^ 2 * (N ^ 2 * P) := by
        have hPN : 0 ≤ (N:ℝ) * cD * P := by positivity
        nlinarith [mul_le_mul hNR hcR (by norm_num) (by positivity)]
      exact this
    linarith


theorem card_of_mem_subsetsLe (N k : ℕ) (I : Finset (Fin N)) (hI : I ∈ subsetsLe N k) : I.card ≤ k := by
  unfold subsetsLe at hI
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, List.mem_sublistsLen] at hI
  obtain ⟨j, hj, l, ⟨_, hl⟩, rfl⟩ := hI
  have := List.toFinset_card_le l
  omega

theorem run_exec {P : Program} {O : Oracle} {w C : ℕ} {inp : List ℤ} {pc n : ℕ}
    {Q : (ℕ → ℤ) → Prop} (h : Run P O w C (initState inp) pc n Q) (hpc : P[pc]? = none) (B : ℕ)
    (hB : n * C ≤ B) :
    ∃ s', exec P O w B (initState inp) = PMF.pure (some s') ∧ s'.cost ≤ B ∧ Q s'.mem := by
  obtain ⟨s', h1, h2, h3, h4⟩ := h
  have hh : isHalted P s' = true := by unfold isHalted; rw [h2, hpc]
  have h0 : (initState inp).cost = 0 := rfl
  refine ⟨s', exec_of_reach h1 hh B (by omega), by omega, h4⟩

theorem prog_det (M Z : ℕ) : (prog M Z).Deterministic := by
  intro i hi d s heq
  subst heq
  simp [prog] at hi

end L9Aux

open NonmonotoneSubmod.Shared SubsamplingSM.Offline L9Aux

theorem hsK_lemma (K M q ε : ℝ) (hε : 0 < ε) (hK : 0 ≤ K) (h1 : K * M ≤ 2 * q) (h2 : 2 / ε ≤ M) :
    K ≤ q * ε := by
  have h3 : K * (2 / ε) ≤ K * M := mul_le_mul_of_nonneg_left h2 hK
  have h4 : K * (2 / ε) * ε = 2 * K := by field_simp
  nlinarith

theorem solution (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℕ, ∃ Alg : Program, Alg.Deterministic ∧
    ∀ N : ℕ, 1 ≤ N → ∀ r cD : ℕ, 1 ≤ cD →
    ∀ f : Finset (Fin N) → ℚ, (∀ X, 0 ≤ f X) → IsMonotoneSetFn (fun X => (f X : ℝ)) →
      Submodular (fun X => (f X : ℝ)) →
    ∀ ℓ : Finset (Fin N) → ℚ, (∀ I : Finset (Fin N), I.card ≤ r + 1 → 0 ≤ ℓ I ∧ ℓ I ≤ f Finset.univ) →
    ∀ T : ℚ, f Finset.univ / ((N : ℚ) * (cD : ℚ)) ≤ T → T ≤ f Finset.univ →
    let O : Oracle := ⟨N, f⟩
    let inp : List ℤ := [(N : ℤ), (r : ℤ), (cD : ℤ)] ++ encPoint N (r + 1) ℓ ++ encRat T
    let B : ℕ := (N + 1) ^ (c * (r + 1))
    HaltsWithin Alg O (wordLen inp O) inp B ∧
    ∀ σ : List ℤ, some σ ∈ (outLaw Alg O (wordLen inp O) inp B).support →
      ∃ ℓb : Finset (Fin N) → ℕ, ∃ Tb : ℕ, decodeL9 N r σ = some (ℓb, Tb) ∧
        (∀ I : Finset (Fin N), I.card ≤ r + 1 →
          (ℓb I : ℝ) ≤ 2 * (cD : ℝ) ^ 2 * (N : ℝ) ^ (r + 3) / ε + 1) ∧
        (Tb : ℝ) ≤ 2 * (cD : ℝ) ^ 2 * (N : ℝ) ^ (r + 3) / ε + 1 ∧
        ∀ y : Finset (Fin N) → ℝ, (∀ I : Finset (Fin N), I.card ≤ r + 1 → 0 ≤ y I ∧ y I ≤ 1) →
          (linEval r (fun I => (ℓb I : ℝ)) y < (Tb : ℝ) →
              linEval r (fun I => (ℓ I : ℝ)) y < (T : ℝ)) ∧
          (linEval r (fun I => (ℓ I : ℝ)) y < (1 - ε) * (T : ℝ) →
              linEval r (fun I => (ℓb I : ℝ)) y < (Tb : ℝ)) := by
  classical
  obtain ⟨Z, M, hZM⟩ : ∃ Z M : ℕ, (ε < 1 ∧ Z = 1 ∧ M = ⌈2 / ε⌉₊) ∨ (1 ≤ ε ∧ Z = 0 ∧ M = 2) := by
    by_cases h : ε < 1
    · exact ⟨1, _, Or.inl ⟨h, rfl, rfl⟩⟩
    · exact ⟨0, 2, Or.inr ⟨by linarith, rfl, rfl⟩⟩
  have hM2 : 2 ≤ M := by
    rcases hZM with ⟨h1, -, rfl⟩ | ⟨-, -, rfl⟩
    · have : (2:ℝ) < 2 / ε := by rw [lt_div_iff₀ hε]; nlinarith
      have := Nat.le_ceil (2 / ε)
      have : (2:ℝ) < ⌈2 / ε⌉₊ := by linarith
      exact_mod_cast this.le
    · exact le_refl _
  have hZ : Z ≤ 1 := by rcases hZM with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> norm_num
  set m0 := M + 40 with hm0
  set W := 6 * (m0 + 1) + 1 with hW
  set C1 := (1 + W) ^ 2 with hC1
  refine ⟨200 * C1 + 1, prog M Z, prog_det M Z, ?_⟩
  intro N hN r cD hcD f hf0 _ _ ℓ hℓ T hT1 hT2 O inp B
  set l := subsetsLe N (r + 1) with hl
  set K := l.length with hKdef
  obtain ⟨hlen, hTn, hTd, hent⟩ := inp_facts N r cD ℓ T
  have hKsum : K = ∑ j ∈ Finset.range (r + 1 + 1), N.choose j := length_subsetsLe N (r + 1)
  have hK2 : 2 ≤ K := hKsum ▸ ksum_ge N (r + 1) hN (by omega)
  -- word length facts
  set w := wordLen inp O with hwdef
  have hclog : Nat.clog 2 (inp.length + 2) ≤ w := le_max_left _ _
  have hw1 : 1 ≤ w := le_trans (Nat.clog_pos (by norm_num) (by omega)) hclog
  have hL2 : inp.length + 2 ≤ 2 ^ w :=
    le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) hclog)
  have hbit : ∀ z ∈ inp, bitLen z ≤ w := by
    intro z hz
    refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
    exact le_foldr_max _ _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
  set Y := 2 ^ (w + m0) with hYdef
  have h2w : 2 ≤ 2 ^ w := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw1
  have h2m : 42 ≤ 2 ^ m0 := by
    have := Nat.lt_two_pow_self (n := m0); omega
  have hYeq : Y = 2 ^ w * 2 ^ m0 := by rw [hYdef, pow_add]
  have hwY : 2 ^ w ≤ Y := by rw [hYeq]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hmY : 2 ^ m0 ≤ Y := by rw [hYeq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hY : 2 ≤ Y := le_trans h2w hwY
  have hYW : Y ^ 6 < 2 ^ (W * w) := by
    rw [hYdef, ← pow_mul]
    apply Nat.pow_lt_pow_right (by norm_num)
    have h1 : 6 * m0 ≤ 6 * m0 * w := Nat.le_mul_of_pos_right _ hw1
    have h2 : W * w = 6 * m0 * w + 7 * w := by rw [hW]; ring
    omega
  have hin : ∀ k, Lv Y 1 (inp.getD k 0) := by
    intro k
    unfold Lv
    rw [pow_one]
    have hle : (inp.getD k 0).natAbs < 2 ^ w := by
      rw [List.getD_eq_getElem?_getD]
      cases hk : inp[k]? with
      | none => simp
      | some z =>
        simp only [Option.getD_some]
        have hz : z ∈ inp := List.mem_of_getElem? hk
        have := Nat.lt_size_self z.natAbs
        have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (hbit z hz)
        unfold bitLen at *
        omega
    exact_mod_cast (le_trans hle.le hwY)
  have hKY : 2 * K + 45 ≤ Y := by
    rw [hYeq]
    have := Nat.mul_le_mul_left (2 ^ w) h2m
    have hlen' : inp.length = 2 * K + 5 := hlen
    omega
  have hMY : M + 40 ≤ Y := by
    have := Nat.lt_two_pow_self (n := m0)
    omega
  -- T facts
  have hfV0 : (0:ℚ) ≤ f Finset.univ := hf0 _
  have hT0 : (0:ℚ) ≤ T := le_trans (by positivity) hT1
  have hTn0 : 0 ≤ T.num := Rat.num_nonneg.mpr hT0
  have hTd0 : (0:ℤ) ≤ (T.den : ℤ) := by positivity
  have hmemcard : ∀ k (hk : k < K), (l[k]).card ≤ r + 1 :=
    fun k hk => card_of_mem_subsetsLe N (r + 1) _ (List.getElem_mem hk)
  have hnn : ∀ k, k < K → 0 ≤ inp.getD (3 + 2 * k) 0 ∧ 0 ≤ inp.getD (4 + 2 * k) 0 := by
    intro k hk
    rw [(hent k hk).1, (hent k hk).2]
    exact ⟨Rat.num_nonneg.mpr (hℓ _ (hmemcard k hk)).1, by positivity⟩
  -- the run
  have hrun := full_run M Z O w Y W hw1 hY hYW inp K hK2 hlen hin T.num T.den hTn hTd hTn0 hTd0
    hnn hKY hMY hM2 hZ
  have hB : 100 * K * C1 ≤ B := by
    have hKX : K ≤ 2 * (N + 1) ^ (r + 1) := hKsum ▸ ksum_le_pow' N (r + 1)
    set X := (N + 1) ^ (r + 1) with hX
    have hX2 : 2 ≤ X := by
      calc 2 ≤ N + 1 := by omega
        _ = (N + 1) ^ 1 := (pow_one _).symm
        _ ≤ X := Nat.pow_le_pow_right (by omega) (by omega)
    have hBX : B = X ^ (200 * C1) * X := by
      show (N + 1) ^ ((200 * C1 + 1) * (r + 1)) = _
      rw [mul_comm, pow_mul, pow_succ]
    have h1 : 200 * C1 < 2 ^ (200 * C1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (200 * C1) ≤ X ^ (200 * C1) := Nat.pow_le_pow_left hX2 _
    rw [hBX]
    calc 100 * K * C1 ≤ 100 * (2 * X) * C1 := by gcongr
      _ = 200 * C1 * X := by ring
      _ ≤ X ^ (200 * C1) * X := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨s', hexec, hcost, hfin0, hfin⟩ := run_exec hrun rfl B hB
  set Q := qv K M Z * T.den with hQ
  set g : Finset (Fin N) → ℤ := fun I => Int.fdiv ((ℓ I).num * Q) (((ℓ I).den : ℤ) * T.num) with hg
  set Tbz := Tbv K M Z T.num with hTbz
  have hout : s'.output = l.map g ++ [Tbz] := by
    unfold State.output
    rw [hfin0]
    simp only [Int.toNat_natCast]
    apply List.ext_getElem
    · simp [hKdef]
    · intro i h1 h2
      rw [List.length_map, List.length_range] at h1
      rw [List.getElem_map, List.getElem_range, hfin i (by omega)]
      by_cases hi : i < K
      · rw [if_pos hi, List.getElem_append_left (by simpa using hi)]
        simp only [List.getElem_map, outv, hg]
        rw [(hent i hi).1, (hent i hi).2]
      · rw [if_neg hi, List.getElem_append_right (by simp; omega)]
        simp
  have hTn' : inp.getD (2 * K + 3) 0 = T.num := hTn
  have hTd' : inp.getD (2 * K + 4) 0 = (T.den : ℤ) := hTd
  have hTnY : Lv Y 1 T.num := by rw [← hTn']; exact hin _
  have hTdY : Lv Y 1 (T.den : ℤ) := by rw [← hTd']; exact hin _
  have hqKZ := (qbounds M Z Y hY K T.num T.den hTn0 hTnY hTdY hKY hMY hM2 hZ).1
  have hq0 : 0 ≤ qv K M Z := le_trans (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)) hqKZ
  have hQ0 : 0 ≤ Q := mul_nonneg hq0 hTd0
  have hgnn : ∀ I ∈ l, 0 ≤ g I := by
    intro I hI
    have h1 := (hℓ I (card_of_mem_subsetsLe N (r + 1) I hI)).1
    exact Int.fdiv_nonneg (mul_nonneg (Rat.num_nonneg.mpr h1) hQ0) (mul_nonneg (by positivity) hTn0)
  have hTbnn : 0 ≤ Tbz :=
    Int.fdiv_nonneg (mul_nonneg (by linarith) hTn0) hTn0
  have hdec := decodeL9_eq N r g hgnn Tbz hTbnn
  set ℓb := tableFn (l.map (fun I => (I, (g I).toNat))) 0 with hℓbdef
  have hℓb : ∀ I : Finset (Fin N), I.card ≤ r + 1 → ℓb I = (g I).toNat :=
    fun I hI => tableFn_map l _ 0 I (mem_subsetsLe N (r + 1) I hI)
  have hlinℓ : ∀ y : Finset (Fin N) → ℝ, (∀ I : Finset (Fin N), I.card ≤ r + 1 → 0 ≤ y I ∧ y I ≤ 1) →
      0 ≤ linEval r (fun I => (ℓ I : ℝ)) y := by
    intro y hy
    unfold linEval
    refine Finset.sum_nonneg (fun I hI => ?_)
    have hc := (Finset.mem_filter.mp hI).2
    exact mul_nonneg (by show (0:ℝ) ≤ (ℓ I : ℝ); exact_mod_cast (hℓ I hc).1) (hy I hc).1
  refine ⟨?_, ?_⟩
  · intro o ho
    rw [hexec] at ho
    simp only [PMF.support_pure, Set.mem_singleton_iff] at ho
    exact ⟨s', ho, hcost⟩
  intro σ hσ
  unfold outLaw at hσ
  rw [hexec] at hσ
  simp only [PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff, Option.map_some,
    Option.some.injEq] at hσ
  rw [hσ, hout]
  refine ⟨ℓb, Tbz.toNat, hdec, ?_⟩
  clear_value ℓb g Tbz Q
  clear hdec hexec hout hσ hrun
  have hbd0 : (0:ℝ) ≤ 2 * (cD : ℝ) ^ 2 * (N : ℝ) ^ (r + 3) / ε := by positivity
  by_cases hpos : Z = 1 ∧ 0 < T.num
  · obtain ⟨hZ1, hTpos⟩ := hpos
    have hεM : ε < 1 ∧ M = ⌈2 / ε⌉₊ := by
      rcases hZM with ⟨a, -, b⟩ | ⟨-, c, -⟩
      · exact ⟨a, b⟩
      · omega
    obtain ⟨hε1, hMdef⟩ := hεM
    subst hZ1
    set q : ℕ := (K * M + 1) / 2 with hqdef
    have hqv : qv K M 1 = (q : ℤ) := by
      unfold qv
      rw [Int.fdiv_eq_ediv_of_nonneg _ (by norm_num), Nat.cast_one, mul_one, hqdef]
      push_cast; rfl
    have hKM : 2 * K ≤ K * M := by rw [mul_comm]; exact Nat.mul_le_mul_left K hM2
    have hqK : K ≤ q := by omega
    have hTbv : Tbz = (q : ℤ) - K := by
      rw [hTbz]; unfold Tbv
      rw [hqv, Int.fdiv_eq_ediv_of_nonneg _ hTpos.le, Nat.cast_one, mul_one,
        Int.mul_ediv_cancel _ hTpos.ne']
    have hTbR : ((Tbz.toNat : ℕ) : ℝ) = (q : ℝ) - K := by
      have h1 : ((Tbz.toNat : ℕ) : ℤ) = (q : ℤ) - K := by rw [Int.toNat_of_nonneg hTbnn, hTbv]
      have h2 : (((Tbz.toNat : ℕ) : ℤ) : ℝ) = (((q : ℤ) - K : ℤ) : ℝ) := by rw [h1]
      push_cast at h2; exact h2
    have hTR : (0:ℝ) < (T : ℝ) := by
      have : (0:ℚ) < T := Rat.num_pos.mp hTpos
      exact_mod_cast this
    have hTcast : ((T.num : ℝ) / (T.den : ℝ)) = (T : ℝ) := (Rat.cast_def T).symm
    -- per-coordinate facts
    have hcoord : ∀ I : Finset (Fin N), I.card ≤ r + 1 →
        (ℓb I : ℝ) ≤ (ℓ I : ℝ) * q / T ∧ (ℓ I : ℝ) * q / T - 1 < (ℓb I : ℝ) := by
      intro I hI
      have hnum : 0 ≤ (ℓ I).num := Rat.num_nonneg.mpr (hℓ I hI).1
      obtain ⟨f1, f2, f3⟩ := fdiv_real (ℓ I).num (ℓ I).den q T.num T.den hnum (ℓ I).den_pos hTpos
        T.den_pos
      have hgI : g I = Int.fdiv ((ℓ I).num * ((q : ℤ) * T.den)) ((ℓ I).den * T.num) := by
        rw [hg]; simp only; rw [hQ, hqv]
      have hbI : (ℓb I : ℝ) = (g I : ℝ) := by
        rw [hℓb I hI]
        have h1 : (((g I).toNat : ℕ) : ℤ) = g I := Int.toNat_of_nonneg (by rw [hgI]; exact f1)
        exact_mod_cast h1
      have hℓc : ((ℓ I).num : ℝ) / ((ℓ I).den : ℝ) = (ℓ I : ℝ) := (Rat.cast_def (ℓ I)).symm
      rw [hℓc, hTcast] at f2 f3
      rw [hbI, hgI]
      exact ⟨f2, f3⟩
    have hfV : (f Finset.univ : ℝ) ≤ N * cD * T := by
      have hNc : (0:ℚ) < N * cD := by
        have : (1:ℚ) ≤ N := by exact_mod_cast hN
        have : (1:ℚ) ≤ cD := by exact_mod_cast hcD
        positivity
      have h1 : f Finset.univ ≤ T * (N * cD) := (div_le_iff₀ hNc).mp hT1
      have h2 : (f Finset.univ : ℝ) ≤ ((T * (N * cD) : ℚ) : ℝ) := by exact_mod_cast h1
      push_cast at h2; linarith
    have hK1 : N = 1 → K = 2 := by intro h; subst h; rw [hKsum]; exact ksum_one (r + 1) (by omega)
    have hK2' : 2 ≤ N → K ≤ 2 * N ^ (r + 1) := fun h => hKsum ▸ ksum_le_pow N (r + 1) h
    have hMR : (M : ℝ) < 2 / ε + 1 := by rw [hMdef]; exact Nat.ceil_lt_add_one (by positivity)
    have hbp := bound_pos N cD K M r ε hε hε1 hN hcD hK1 hK2' hMR
    have hNcR : (1:ℝ) ≤ N * cD := by
      have : (1:ℝ) ≤ N := by exact_mod_cast hN
      have : (1:ℝ) ≤ cD := by exact_mod_cast hcD
      exact one_le_mul_of_one_le_of_one_le (by assumption) (by assumption)
    have hqR0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
    have hNcq : (q : ℝ) ≤ N * cD * q := le_mul_of_one_le_left hqR0 hNcR
    refine ⟨?_, ?_, ?_⟩
    · intro I hI
      have h1 := (hcoord I hI).1
      have h2 : (ℓ I : ℝ) ≤ f Finset.univ := by exact_mod_cast (hℓ I hI).2
      have h3 : (ℓ I : ℝ) * q / T ≤ N * cD * q := by
        rw [div_le_iff₀ hTR]
        calc (ℓ I : ℝ) * q ≤ N * cD * T * q := mul_le_mul_of_nonneg_right (le_trans h2 hfV) hqR0
          _ = N * cD * q * T := by ring
      linarith
    · rw [hTbR]
      have : (K : ℝ) ≥ 0 := by positivity
      linarith
    · intro y hy
      have hFc : (((Finset.univ : Finset (Finset (Fin N))).filter (fun I => I.card ≤ r + 1)).card : ℝ) ≤ K := by
        have : (Finset.univ : Finset (Finset (Fin N))).filter (fun I => I.card ≤ r + 1) ⊆ l.toFinset := by
          intro I hI
          rw [List.mem_toFinset]
          exact mem_subsetsLe N (r + 1) I (Finset.mem_filter.mp hI).2
        have := le_trans (Finset.card_le_card this) (List.toFinset_card_le l)
        exact_mod_cast this
      have hqpos : (0:ℝ) < q := by
        have : 1 ≤ q := by omega
        exact_mod_cast this
      have hsK : (K : ℝ) ≤ q * ε := by
        have h1 : ((K * M : ℕ) : ℝ) ≤ 2 * q := by exact_mod_cast (show K * M ≤ 2 * q by omega)
        have h2 : (2:ℝ) / ε ≤ M := by rw [hMdef]; exact Nat.le_ceil _
        push_cast at h1
        exact hsK_lemma K M q ε hε (Nat.cast_nonneg _) h1 h2
      obtain ⟨F, hFdef⟩ : ∃ F : Finset (Finset (Fin N)),
          F = (Finset.univ : Finset (Finset (Fin N))).filter (fun I => I.card ≤ r + 1) := ⟨_, rfl⟩
      have hFm : ∀ I ∈ F, I.card ≤ r + 1 := fun I hI => by rw [hFdef] at hI; exact (Finset.mem_filter.mp hI).2
      rw [← hFdef] at hFc
      have hy' : ∀ I ∈ F, 0 ≤ y I ∧ y I ≤ 1 := fun I hI => hy I (hFm I hI)
      have hb1 : ∀ I ∈ F, (ℓb I : ℝ) ≤ (ℓ I : ℝ) * (q : ℝ) / (T : ℝ) := fun I hI => (hcoord I (hFm I hI)).1
      have hb2 : ∀ I ∈ F, (ℓ I : ℝ) * (q : ℝ) / (T : ℝ) - 1 < (ℓb I : ℝ) :=
        fun I hI => (hcoord I (hFm I hI)).2
      have key := lin_part (ι := Finset (Fin N)) F (fun I => (ℓ I : ℝ)) y (fun I => (ℓb I : ℝ))
        (q : ℝ) (T : ℝ) (K : ℝ) ε ((Tbz.toNat : ℕ) : ℝ) hqpos hTR hFc hy' hb1 hb2 hTbR hsK
      unfold linEval
      rw [← hFdef]
      exact key
  · -- degenerate case: all outputs vanish
    have hdeg : Z = 0 ∨ T.num = 0 := by
      by_contra hc
      push_neg at hc
      exact hpos ⟨by omega, lt_of_le_of_ne hTn0 (Ne.symm hc.2)⟩
    have hg0 : ∀ I, g I = 0 := by
      intro I
      rcases hdeg with h | h
      · rw [hg]; simp only; rw [hQ, h]; simp [qv]
      · rw [hg]; simp only; rw [h]; simp
    have hTb0 : Tbz = 0 := by
      rcases hdeg with h | h
      · rw [hTbz]; unfold Tbv qv; rw [h]; simp
      · rw [hTbz]; unfold Tbv; rw [h]; simp
    have hℓb0 : ∀ I : Finset (Fin N), I.card ≤ r + 1 → ℓb I = 0 := by
      intro I hI; rw [hℓb I hI, hg0 I]; rfl
    have hT1ε : (1 - ε) * (T : ℝ) ≤ 0 := by
      rcases hdeg with h | h
      · have : 1 ≤ ε := by
          rcases hZM with ⟨-, a, -⟩ | ⟨b, -, -⟩
          · omega
          · exact b
        have hT0' : (0:ℝ) ≤ T := by exact_mod_cast hT0
        exact mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hT0'⟩)
      · have : T = 0 := Rat.num_eq_zero.mp h
        rw [this]; simp
    have hlin0 : ∀ y : Finset (Fin N) → ℝ, linEval r (fun I => (ℓb I : ℝ)) y = 0 := by
      intro y
      unfold linEval
      refine Finset.sum_eq_zero (fun I hI => ?_)
      show (ℓb I : ℝ) * y I = 0
      rw [hℓb0 I (Finset.mem_filter.mp hI).2, Nat.cast_zero, zero_mul]
    refine ⟨fun I hI => by rw [hℓb0 I hI, Nat.cast_zero]; exact add_nonneg hbd0 zero_le_one,
      by rw [hTb0]; simp only [Int.toNat_zero, Nat.cast_zero]; exact add_nonneg hbd0 zero_le_one, ?_⟩
    intro y hy
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [hlin0, hTb0] at h; simp at h
    · exact absurd (lt_of_lt_of_le h hT1ε) (not_lt.mpr (hlinℓ y hy))
