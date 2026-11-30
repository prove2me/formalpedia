-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.recycle_fibre
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:51:19.037575+00:00
-- url     : https://prove2.me/submissions/3e3f47e7-becc-46ea-be90-cbe4b9ba7e3c

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_d4.hex_f5.Thm_OnlineRealSampling_Exact_proposition_5_2
import Theorems.hex_fa.hex_eb.Thm_OnlineRealSampling_Exact_proposition_5_3
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
import Theorems.hex_2f.hex_e2.Thm_OnlineRealSampling_Exact_Aux_recycle_halts
open MeasureTheory
open scoped ENNReal
namespace OnlineRealSampling.Exact.F9
open OnlineRealSampling.Exact
@[simp] lemma bind_val {α β : Type} (x : Charged α) (f : α → Charged β) :
    (x >>= f).val = (f x.val).val := rfl
@[simp] lemma pure_val {α : Type} (a : α) : (pure a : Charged α).val = a := rfl
@[simp] lemma bigOp_val {α : Type} (v : α) (b : List ℕ) (c : ℕ) : (bigOp v b c).val = v := rfl
@[simp] lemma ite_val {α : Type} (p : Prop) [Decidable p] (x y : Charged α) :
    (if p then x else y).val = if p then x.val else y.val := by split_ifs <;> rfl
@[simp] lemma mapVal_val {α β : Type} (f : α → β) (x : Charged α) : (x.mapVal f).val = f x.val := rfl
open Classical
section Gen
variable {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ)
lemma adv_halt (ω : ℕ → Bool) (c : Config σ) (h : A.step c.st = .halt) :
    A.advance O w ω c = c := by simp [Machine.advance, h]
lemma adv_compute (ω : ℕ → Bool) (c : Config σ) (nx) (h : A.step c.st = .compute nx) :
    (A.advance O w ω c).st = nx.val ∧ (A.advance O w ω c).pos = c.pos := by
  simp [Machine.advance, h, Config.apply]
lemma adv_coin (ω : ℕ → Bool) (c : Config σ) (nx) (h : A.step c.st = .coin nx) :
    (A.advance O w ω c).st = (nx (ω c.pos)).val ∧ (A.advance O w ω c).pos = c.pos + 1 := by
  simp [Machine.advance, h, Config.apply]
lemma adv_coins (ω : ℕ → Bool) (c : Config σ) (m nx) (h : A.step c.st = .coins m nx) :
    (A.advance O w ω c).st = (nx (bitsValue ω c.pos m)).val ∧
      (A.advance O w ω c).pos = c.pos + m := by
  simp [Machine.advance, h, Config.apply]
lemma adv_query (ω : ℕ → Bool) (c : Config σ) (x k nx) (h : A.step c.st = .query x k nx) :
    (A.advance O w ω c).st = (nx (O.φ x k)).val ∧ (A.advance O w ω c).pos = c.pos := by
  simp [Machine.advance, h, Config.apply]
lemma iter_succ (ω : ℕ → Bool) (s : σ) (n : ℕ) :
    A.iter O w ω s (n + 1) = A.advance O w ω (A.iter O w ω s n) := by
  simp [Machine.iter, Function.iterate_succ_apply']
lemma iter_inv (ω : ℕ → Bool) (s : σ) (P : Config σ → Prop) (h0 : P (Config.init A s))
    (hs : ∀ c, P c → P (A.advance O w ω c)) : ∀ n, P (A.iter O w ω s n) := by
  intro n; induction n with
  | zero => simpa [Machine.iter] using h0
  | succ n ih => rw [iter_succ]; exact hs _ ih
lemma run_some (ω : ℕ → Bool) (s : σ) (c : Config σ) (h : A.run O w ω s = some c) :
    ∃ n, c = A.iter O w ω s n ∧ A.HaltsBy O w ω s n := by
  unfold Machine.run at h
  split_ifs at h with hh
  · cases h; exact ⟨_, rfl, Nat.find_spec hh⟩
lemma run_of_halts (ω : ℕ → Bool) (s : σ) (h : A.Halts O w ω s) :
    ∃ c, A.run O w ω s = some c := by
  unfold Machine.run; rw [dif_pos h]; exact ⟨_, rfl⟩
lemma iter_rel (ω₁ ω₂ : ℕ → Bool) (s₁ s₂ : σ) (Rel : σ → σ → Prop) (h0 : Rel s₁ s₂)
    (hs : ∀ c₁ c₂ : Config σ, Rel c₁.st c₂.st →
      Rel (A.advance O w ω₁ c₁).st (A.advance O w ω₂ c₂).st) :
    ∀ n, Rel (A.iter O w ω₁ s₁ n).st (A.iter O w ω₂ s₂ n).st := by
  intro n; induction n with
  | zero => simpa [Machine.iter, Config.init] using h0
  | succ n ih => rw [iter_succ, iter_succ]; exact hs _ _ ih
lemma run_rel (ω₁ ω₂ : ℕ → Bool) (s₁ s₂ : σ) (Rel : σ → σ → Prop) (h0 : Rel s₁ s₂)
    (hs : ∀ c₁ c₂ : Config σ, Rel c₁.st c₂.st →
      Rel (A.advance O w ω₁ c₁).st (A.advance O w ω₂ c₂).st)
    (hh : ∀ a b, Rel a b → (A.step a).isHalt = (A.step b).isHalt)
    (c₁ c₂ : Config σ) (h1 : A.run O w ω₁ s₁ = some c₁) (h2 : A.run O w ω₂ s₂ = some c₂) :
    Rel c₁.st c₂.st := by
  have hr := iter_rel A O w ω₁ ω₂ s₁ s₂ Rel h0 hs
  have hiff : ∀ n, A.HaltsBy O w ω₁ s₁ n ↔ A.HaltsBy O w ω₂ s₂ n := by
    intro n; unfold Machine.HaltsBy; rw [hh _ _ (hr n)]
  unfold Machine.run at h1 h2
  split_ifs at h1 h2 with ha hb
  cases h1; cases h2
  have : Nat.find ha = Nat.find hb :=
    le_antisymm (Nat.find_min' ha ((hiff _).2 (Nat.find_spec hb)))
      (Nat.find_min' hb ((hiff _).1 (Nat.find_spec ha)))
  simp only [this]; exact hr _
end Gen
lemma bitsValue_succ (ω : ℕ → Bool) (st m : ℕ) :
    bitsValue ω st (m + 1) = 2 * bitsValue ω st m + (if ω (st + m) then 1 else 0) := by
  unfold bitsValue
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    split_ifs
    · rw [show m + 1 - 1 - j = (m - 1 - j) + 1 by omega, pow_succ]; ring
    · simp
  · simp
lemma bitsValue_lt (ω : ℕ → Bool) (st m : ℕ) : bitsValue ω st m < 2 ^ m := by
  induction m with
  | zero => simp [bitsValue]
  | succ m ih => rw [bitsValue_succ, pow_succ]; split_ifs <;> omega
lemma bitsValue_add (ω : ℕ → Bool) (r k : ℕ) :
    bitsValue ω 0 (r + k) = bitsValue ω 0 r * 2 ^ k + bitsValue ω r k := by
  induction k with
  | zero => simp [bitsValue]
  | succ k ih =>
    rw [← add_assoc, bitsValue_succ, ih, bitsValue_succ, pow_succ]
    simp only [zero_add]; ring
lemma bitsValue_shift (ω : ℕ → Bool) (a m : ℕ) :
    bitsValue (fun j => ω (a + j)) 0 m = bitsValue ω a m := by
  simp [bitsValue]
lemma size_eq_log (M : ℕ) (hM : 1 ≤ M) : Nat.size M = Nat.log 2 M + 1 := by
  apply le_antisymm
  · rw [Nat.size_le]; exact Nat.lt_pow_succ_log_self (by norm_num) M
  · rw [Nat.succ_le_iff, Nat.lt_size]; exact Nat.pow_log_le_self 2 (by omega)
def ISInv (M : ℕ) (ω : ℕ → Bool) (c : Config ISState) : Prop :=
  c.st.M = M ∧ c.pos = c.st.r ∧ c.st.bs = bitsValue ω 0 c.st.r ∧
  (c.st.pc = ISPC.bit → (c.st.r : ℤ) + 1 = (c.st.t : ℤ) - Nat.log 2 M) ∧
  (c.st.pc ≠ ISPC.bit → (c.st.r : ℤ) = max 0 ((c.st.t : ℤ) - Nat.log 2 M))
lemma isInv_step (O : OracleAccess) (w M : ℕ) (hM : 1 ≤ M) (ω : ℕ → Bool) (c : Config ISState)
    (h : ISInv M ω c) : ISInv M ω ((intervalSample w).advance O w ω c) := by
  obtain ⟨hMM, hpos, hbs, hb, hnb⟩ := h
  rcases hpc : c.st.pc with _ | _ | _ | _ | _
  · 
    rcases hhi : c.st.hi with _ | hv
    · obtain ⟨h1, h2⟩ := adv_compute (intervalSample w) O w ω c _
        (by simp only [intervalSample, isStep, hpc, hhi] <;> rfl)
      have hnb' := hnb (by simp [hpc])
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hMM, hpos, hbs, hnb']
    · obtain ⟨h1, h2⟩ := adv_compute (intervalSample w) O w ω c _
        (by simp only [intervalSample, isStep, hpc, hhi] <;> rfl)
      have hnb' := hnb (by simp [hpc])
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [h1, h2, bind_val, ite_val, pure_val] <;>
        split_ifs <;> simp [hMM, hpos, hbs, hnb']
  · 
    obtain ⟨h1, h2⟩ := adv_query (intervalSample w) O w ω c _ _ _
      (by simp only [intervalSample, isStep, hpc] <;> rfl)
    have hnb' := hnb (by simp [hpc])
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hMM, hpos, hbs, hnb']
  · 
    obtain ⟨h1, h2⟩ := adv_compute (intervalSample w) O w ω c _
      (by simp only [intervalSample, isStep, hpc] <;> rfl)
    have hnb' := hnb (by simp [hpc])
    have hL : (bitLengthZ (c.st.M : ℤ)).val = Nat.log 2 M + 1 := by
      simp [bitLengthZ, bigOp, bitLen, hMM, size_eq_log M hM]
    simp only [bind_val, ite_val, pure_val] at h1
    split_ifs at h1 with q1 q2 q3
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hMM, hpos, hbs, hnb']
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hMM, hpos, hbs, hnb']
    · rw [hL] at q3
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hMM, hpos, hbs] <;> omega
    · rw [hL] at q3
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hMM, hpos, hbs] <;> omega
  · 
    obtain ⟨h1, h2⟩ := adv_coin (intervalSample w) O w ω c _
      (by simp only [intervalSample, isStep, hpc] <;> rfl)
    have hb' := hb (by simp [hpc])
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [h1, hMM]
    · simp [h1, h2, hpos]
    · simp only [h1, bind_val, pure_val]
      simp only [shlZ, addZ, bigOp_val]
      rw [bitsValue_succ, hpos, hbs, zero_add]
      split_ifs <;> simp <;> omega
    · simp [h1]
    · simp [h1]; omega
  · 
    rw [adv_halt (intervalSample w) O w ω c (by simp only [intervalSample, isStep, hpc] <;> rfl)]
    exact ⟨hMM, hpos, hbs, hb, hnb⟩
lemma isStep_halt (w : ℕ) (s : ISState) (h : (isStep w s).isHalt = true) : s.pc = ISPC.done := by
  rcases hpc : s.pc with _ | _ | _ | _ | _
  · rcases hhi : s.hi with _ | hv <;> simp [isStep, hpc, hhi, Action.isHalt] at h
  all_goals simp [isStep, hpc, Action.isHalt] at h ⊢
lemma estStep_cases (w : ℕ) (e : EstState) : estStep w e = .halt ∨
    (∃ x k nx, estStep w e = .query x k nx) ∨ (∃ nx, estStep w e = .compute nx) := by
  unfold estStep
  split
  · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inr (Or.inl ⟨_, _, _, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inl rfl
lemma recStep_halt (w : ℕ) (s : RecState) (h : (recStep w s).isHalt = true) :
    s.pc = RecPC.done := by
  rcases hpc : s.pc with _ | _ | _ | _ | _ | _ | _
  · rcases estStep_cases w s.est with he | ⟨x, k, nx, he⟩ | ⟨nx, he⟩ <;>
      simp [recStep, hpc, he, Action.isHalt, Action.lift] at h
  · simp [recStep, hpc, Action.isHalt] at h
  · simp only [recStep, hpc] at h; split_ifs at h <;> simp [Action.isHalt] at h
  · simp only [recStep, hpc] at h; split_ifs at h <;> simp [Action.isHalt] at h
  all_goals simp [recStep, hpc, Action.isHalt] at h ⊢
def recB (r0 bs0 sv : ℕ) (ω : ℕ → Bool) : ℕ :=
  if r0 < sv then bs0 * 2 ^ (sv - r0) + bitsValue ω 0 (sv - r0) else bs0
def recLow (r0 sv B : ℕ) : ℤ := if r0 ≤ sv then (B : ℤ) else Int.fdiv (B : ℤ) (2 ^ (r0 - sv))
def RInv (Z0 r0 bs0 : ℕ) (ω : ℕ → Bool) (c : Config RecState) : Prop :=
  c.st.Z = Z0 ∧ c.st.r = r0 ∧
  ((c.st.pc = RecPC.est ∨ c.st.pc = RecPC.setS ∨ c.st.pc = RecPC.read) →
    c.pos = 0 ∧ c.st.bs = bs0) ∧
  ((c.st.pc = RecPC.qLo ∨ c.st.pc = RecPC.qHi ∨ c.st.pc = RecPC.final ∨ c.st.pc = RecPC.done) →
     c.pos = c.st.sv - r0 ∧ c.st.bs = recB r0 bs0 c.st.sv ω) ∧
  (c.st.pc = RecPC.done → c.st.V = (Z0 : ℤ) * 2 ^ c.st.sv + recLow r0 c.st.sv c.st.bs ∧
     ((c.st.Um ≤ c.st.V ∧ c.st.V < c.st.Up ∧ (c.st.M' : ℤ) = c.st.Up - c.st.Um ∧
         (c.st.Z' : ℤ) = c.st.V - c.st.Um) ∨
      (¬ (c.st.Um ≤ c.st.V ∧ c.st.V < c.st.Up) ∧ c.st.M' = 1 ∧ c.st.Z' = 0)))
lemma toNat_helper (a k g : ℕ) : ((a : ℤ) * 2 ^ k + (g : ℤ)).toNat = a * 2 ^ k + g := by
  rw [show ((a : ℤ) * 2 ^ k + (g : ℤ)) = ((a * 2 ^ k + g : ℕ) : ℤ) by push_cast; ring]
  exact Int.toNat_natCast _
lemma subZ_toNat (w : ℕ) (b a : ℤ) (h : a ≤ b) : (((subZ w b a).val.toNat : ℕ) : ℤ) = b - a := by
  simp only [subZ, bigOp_val]; omega
lemma lowv (w : ℕ) (s : RecState) :
    (if s.r ≤ s.sv then (pure (s.bs : ℤ) : Charged ℤ) else shrZ w (s.bs : ℤ) (s.r - s.sv)).val =
      recLow s.r s.sv s.bs := by
  unfold recLow; split_ifs <;> rfl
lemma rinv_step (O : OracleAccess) (w Z0 r0 bs0 : ℕ) (ω : ℕ → Bool) (c : Config RecState)
    (h : RInv Z0 r0 bs0 ω c) : RInv Z0 r0 bs0 ω ((recycle w).advance O w ω c) := by
  obtain ⟨hZ, hr, hA, hB, hC⟩ := h
  subst hZ hr
  rcases hpc : c.st.pc with _ | _ | _ | _ | _ | _ | _
  · 
    obtain ⟨hp0, hbs⟩ := hA (by simp [hpc])
    rcases estStep_cases w c.st.est with he | ⟨x, k, nx, he⟩ | ⟨nx, he⟩
    · obtain ⟨h1, h2⟩ := adv_compute (recycle w) O w ω c _
        (by simp only [recycle, recStep, hpc, he] <;> rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hp0, hbs]
    · obtain ⟨h1, h2⟩ := adv_query (recycle w) O w ω c _ _ _
        (by simp only [recycle, recStep, hpc, he, Action.lift] <;> rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hp0, hbs, hpc]
    · obtain ⟨h1, h2⟩ := adv_compute (recycle w) O w ω c _
        (by simp only [recycle, recStep, hpc, he, Action.lift] <;> rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hp0, hbs, hpc]
  · 
    obtain ⟨hp0, hbs⟩ := hA (by simp [hpc])
    obtain ⟨h1, h2⟩ := adv_compute (recycle w) O w ω c _
      (by simp only [recycle, recStep, hpc] <;> rfl)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hp0, hbs]
  · 
    obtain ⟨hp0, hbs⟩ := hA (by simp [hpc])
    by_cases hlt : c.st.r < c.st.sv
    · obtain ⟨h1, h2⟩ := adv_coins (recycle w) O w ω c _ _
        (by simp only [recycle, recStep, hpc, hlt, if_true] <;> rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · intro _
        simp only [h1, h2, bind_val, pure_val, shlZ, addZ, bigOp_val, hp0, zero_add]
        refine ⟨by first | trivial | rfl | omega, ?_⟩
        rw [hbs, toNat_helper]
        simp only [recB, hlt, if_true]
      · simp [h1]
    · obtain ⟨h1, h2⟩ := adv_compute (recycle w) O w ω c _
        (by simp only [recycle, recStep, hpc, hlt, if_false] <;> rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [h1]
      · simp [h1]
      · simp [h1]
      · intro _
        simp only [h1, h2, pure_val, hp0, recB, hlt, if_false, hbs]
        exact ⟨by omega, trivial⟩
      · simp [h1]
  · 
    obtain ⟨hp, hbs⟩ := hB (by simp [hpc])
    by_cases hx : c.st.X = 0
    · obtain ⟨h1, h2⟩ := adv_compute (recycle w) O w ω c _
        (by simp only [recycle, recStep, hpc, hx, if_true] <;> rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hp, hbs]
    · obtain ⟨h1, h2⟩ := adv_query (recycle w) O w ω c _ _ _
        (by simp only [recycle, recStep, hpc, hx, if_false] <;> rfl)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hp, hbs]
  · 
    obtain ⟨hp, hbs⟩ := hB (by simp [hpc])
    obtain ⟨h1, h2⟩ := adv_query (recycle w) O w ω c _ _ _
      (by simp only [recycle, recStep, hpc] <;> rfl)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [h1, h2, hp, hbs]
  · 
    obtain ⟨hp, hbs⟩ := hB (by simp [hpc])
    obtain ⟨h1, h2⟩ := adv_compute (recycle w) O w ω c _
      (by simp only [recycle, recStep, hpc] <;> rfl)
    by_cases hlow : c.st.r ≤ c.st.sv
    · simp only [hlow, if_true] at h1
      simp only [bind_val, pure_val, ite_val] at h1
      split_ifs at h1 with hc
      · simp only [leZ, ltZ, bigOp_val, Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [h1]
        · simp [h1]
        · simp [h1]
        · intro _; simp only [h1, h2]; exact ⟨hp, hbs⟩
        · intro _
          simp only [h1]
          refine ⟨?_, Or.inl ⟨hc.1, hc.2, ?_, ?_⟩⟩
          · simp only [addZ, shlZ, shrZ, bigOp_val, recLow, hlow, if_true, if_false]
          · exact subZ_toNat w _ _ (by omega)
          · exact subZ_toNat w _ _ hc.1
      · simp only [leZ, ltZ, bigOp_val, Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [h1]
        · simp [h1]
        · simp [h1]
        · intro _; simp only [h1, h2]; exact ⟨hp, hbs⟩
        · intro _
          simp only [h1]
          refine ⟨?_, Or.inr ⟨hc, by first | trivial | rfl, by first | trivial | rfl⟩⟩
          simp only [addZ, shlZ, shrZ, bigOp_val, recLow, hlow, if_true, if_false]
    · simp only [hlow, if_false] at h1
      simp only [bind_val, pure_val, ite_val] at h1
      split_ifs at h1 with hc
      · simp only [leZ, ltZ, bigOp_val, Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [h1]
        · simp [h1]
        · simp [h1]
        · intro _; simp only [h1, h2]; exact ⟨hp, hbs⟩
        · intro _
          simp only [h1]
          refine ⟨?_, Or.inl ⟨hc.1, hc.2, ?_, ?_⟩⟩
          · simp only [addZ, shlZ, shrZ, bigOp_val, recLow, hlow, if_true, if_false]
          · exact subZ_toNat w _ _ (by omega)
          · exact subZ_toNat w _ _ hc.1
      · simp only [leZ, ltZ, bigOp_val, Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp [h1]
        · simp [h1]
        · simp [h1]
        · intro _; simp only [h1, h2]; exact ⟨hp, hbs⟩
        · intro _
          simp only [h1]
          refine ⟨?_, Or.inr ⟨hc, by first | trivial | rfl, by first | trivial | rfl⟩⟩
          simp only [addZ, shlZ, shrZ, bigOp_val, recLow, hlow, if_true, if_false]
  · 
    rw [adv_halt (recycle w) O w ω c (by simp only [recycle, recStep, hpc])]
    exact ⟨rfl, rfl, hA, hB, hC⟩
def RRel (a b : RecState) : Prop :=
  a.est = b.est ∧ a.sv = b.sv ∧ a.κ = b.κ ∧ a.aLo = b.aLo ∧ a.aHi = b.aHi ∧ a.Um = b.Um ∧
  a.Up = b.Up ∧ a.pc = b.pc ∧ a.M = b.M ∧ a.Δ = b.Δ ∧ a.X = b.X
lemma rrel_halt (w : ℕ) (a b : RecState) (h : RRel a b) :
    (recStep w a).isHalt = (recStep w b).isHalt := by
  obtain ⟨e1, -, -, -, -, -, -, e8, -, -, e11⟩ := h
  rcases hpc : a.pc with _ | _ | _ | _ | _ | _ | _ <;> have hpc2 := e8 ▸ hpc <;>
    simp only [recStep, hpc, hpc2]
  all_goals try (split_ifs <;> rfl)
  all_goals try rfl
  rw [e1]
  rcases estStep_cases w b.est with he | ⟨x, k, nx, he⟩ | ⟨nx, he⟩ <;>
    simp [he, Action.lift, Action.isHalt]
lemma rrel_symm {a b : RecState} (h : RRel a b) : RRel b a := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  exact ⟨e1.symm, e2.symm, e3.symm, e4.symm, e5.symm, e6.symm, e7.symm, e8.symm, e9.symm,
    e10.symm, e11.symm⟩
lemma rrel_trans {a b c : RecState} (h : RRel a b) (h' : RRel b c) : RRel a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11⟩ := h'
  exact ⟨e1.trans f1, e2.trans f2, e3.trans f3, e4.trans f4, e5.trans f5, e6.trans f6,
    e7.trans f7, e8.trans f8, e9.trans f9, e10.trans f10, e11.trans f11⟩
def U1 (w : ℕ) (s : RecState) : ℤ :=
  (cdivZ w (mulZ w (shlZ w (s.M : ℤ) s.sv).val (addZ w s.aLo 1).val).val (pow2 w (s.κ + 1)).val).val
def U2 (w : ℕ) (s : RecState) : ℤ :=
  (fdivZ w (mulZ w (shlZ w (s.M : ℤ) s.sv).val (subZ w s.aHi 1).val).val (pow2 w (s.κ + 1)).val).val
lemma read_step (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (c : Config RecState)
    (hpc : c.st.pc = RecPC.read) :
    RRel ((recycle w).advance O w ω c).st { c.st with pc := RecPC.qLo } := by
  by_cases hlt : c.st.r < c.st.sv
  · obtain ⟨h1, -⟩ := adv_coins (recycle w) O w ω c _ _
      (by simp only [recycle, recStep, hpc, hlt, if_true] <;> rfl)
    rw [h1]; unfold RRel; simp
  · obtain ⟨h1, -⟩ := adv_compute (recycle w) O w ω c _
      (by simp only [recycle, recStep, hpc, hlt, if_false] <;> rfl)
    rw [h1]; unfold RRel; simp
lemma final_step (O : OracleAccess) (w : ℕ) (ω : ℕ → Bool) (c : Config RecState)
    (hpc : c.st.pc = RecPC.final) :
    RRel ((recycle w).advance O w ω c).st
      { c.st with Um := U1 w c.st, Up := U2 w c.st, pc := RecPC.done } := by
  obtain ⟨h1, -⟩ := adv_compute (recycle w) O w ω c _
    (by simp only [recycle, recStep, hpc] <;> rfl)
  by_cases hlow : c.st.r ≤ c.st.sv
  · simp only [hlow, if_true] at h1
    simp only [bind_val, pure_val, ite_val] at h1
    split_ifs at h1 <;> (rw [h1]; unfold RRel U1 U2; simp)
  · simp only [hlow, if_false] at h1
    simp only [bind_val, pure_val, ite_val] at h1
    split_ifs at h1 <;> (rw [h1]; unfold RRel U1 U2; simp)
lemma rrel_step (O : OracleAccess) (w : ℕ) (ω₁ ω₂ : ℕ → Bool) (c₁ c₂ : Config RecState)
    (h : RRel c₁.st c₂.st) :
    RRel ((recycle w).advance O w ω₁ c₁).st ((recycle w).advance O w ω₂ c₂).st := by
  have h0 := h
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := h
  rcases hpc : c₁.st.pc with _ | _ | _ | _ | _ | _ | _ <;> have hpc2 := e8 ▸ hpc
  · 
    rcases estStep_cases w c₁.st.est with he | ⟨x, k, nx, he⟩ | ⟨nx, he⟩
    · have he' : estStep w c₂.st.est = .halt := by rw [← e1]; exact he
      obtain ⟨a1, -⟩ := adv_compute (recycle w) O w ω₁ c₁ _
        (by simp only [recycle, recStep, hpc, he] <;> rfl)
      obtain ⟨a2, -⟩ := adv_compute (recycle w) O w ω₂ c₂ _
        (by simp only [recycle, recStep, hpc2, he'] <;> rfl)
      rw [a1, a2]; unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11]
    · have he' : estStep w c₂.st.est = .query x k nx := by rw [← e1]; exact he
      obtain ⟨a1, -⟩ := adv_query (recycle w) O w ω₁ c₁ _ _ _
        (by simp only [recycle, recStep, hpc, he, Action.lift] <;> rfl)
      obtain ⟨a2, -⟩ := adv_query (recycle w) O w ω₂ c₂ _ _ _
        (by simp only [recycle, recStep, hpc2, he', Action.lift] <;> rfl)
      rw [a1, a2]; unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11, hpc, hpc2]
    · have he' : estStep w c₂.st.est = .compute nx := by rw [← e1]; exact he
      obtain ⟨a1, -⟩ := adv_compute (recycle w) O w ω₁ c₁ _
        (by simp only [recycle, recStep, hpc, he, Action.lift] <;> rfl)
      obtain ⟨a2, -⟩ := adv_compute (recycle w) O w ω₂ c₂ _
        (by simp only [recycle, recStep, hpc2, he', Action.lift] <;> rfl)
      rw [a1, a2]; unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11, hpc, hpc2]
  · 
    obtain ⟨a1, -⟩ := adv_compute (recycle w) O w ω₁ c₁ _
      (by simp only [recycle, recStep, hpc] <;> rfl)
    obtain ⟨a2, -⟩ := adv_compute (recycle w) O w ω₂ c₂ _
      (by simp only [recycle, recStep, hpc2] <;> rfl)
    rw [a1, a2]; unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11]
  · 
    refine rrel_trans (read_step O w ω₁ c₁ hpc) (rrel_trans ?_ (rrel_symm (read_step O w ω₂ c₂ hpc2)))
    unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11]
  · 
    by_cases hx : c₁.st.X = 0
    · have hx2 : c₂.st.X = 0 := by rw [← e11]; exact hx
      obtain ⟨a1, -⟩ := adv_compute (recycle w) O w ω₁ c₁ _
        (by simp only [recycle, recStep, hpc, hx, if_true] <;> rfl)
      obtain ⟨a2, -⟩ := adv_compute (recycle w) O w ω₂ c₂ _
        (by simp only [recycle, recStep, hpc2, hx2, if_true] <;> rfl)
      rw [a1, a2]; unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11]
    · have hx2 : ¬ c₂.st.X = 0 := by rw [← e11]; exact hx
      obtain ⟨a1, -⟩ := adv_query (recycle w) O w ω₁ c₁ _ _ _
        (by simp only [recycle, recStep, hpc, hx, if_false] <;> rfl)
      obtain ⟨a2, -⟩ := adv_query (recycle w) O w ω₂ c₂ _ _ _
        (by simp only [recycle, recStep, hpc2, hx2, if_false] <;> rfl)
      rw [a1, a2]; unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11]
  · 
    obtain ⟨a1, -⟩ := adv_query (recycle w) O w ω₁ c₁ _ _ _
      (by simp only [recycle, recStep, hpc] <;> rfl)
    obtain ⟨a2, -⟩ := adv_query (recycle w) O w ω₂ c₂ _ _ _
      (by simp only [recycle, recStep, hpc2] <;> rfl)
    rw [a1, a2]; unfold RRel; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11]
  · 
    refine rrel_trans (final_step O w ω₁ c₁ hpc)
      (rrel_trans ?_ (rrel_symm (final_step O w ω₂ c₂ hpc2)))
    unfold RRel U1 U2; simp [e1, e2, e3, e4, e5, e6, e7, e9, e10, e11]
  · 
    rw [adv_halt (recycle w) O w ω₁ c₁ (by simp only [recycle, recStep, hpc]),
      adv_halt (recycle w) O w ω₂ c₂ (by simp only [recycle, recStep, hpc2])]
    exact h0
lemma bits_combine (ω : ℕ → Bool) (r s : ℕ) :
    recLow r s (recB r (bitsValue ω 0 r) s (fun j => ω (r + j))) = (bitsValue ω 0 s : ℤ) := by
  unfold recLow recB
  rw [bitsValue_shift]
  by_cases h1 : r < s
  · rw [if_pos h1, if_pos h1.le]
    have := bitsValue_add ω r (s - r)
    rw [Nat.add_sub_cancel' h1.le] at this
    rw [this]
  · rw [if_neg h1]
    by_cases h2 : r ≤ s
    · rw [if_pos h2]; obtain rfl : r = s := by omega
      rfl
    · rw [if_neg h2]
      have := bitsValue_add ω s (r - s)
      rw [Nat.add_sub_cancel' (by omega : s ≤ r)] at this
      have hlt := bitsValue_lt ω s (r - s)
      rw [Int.fdiv_eq_ediv, if_pos (Or.inl (by positivity)), sub_zero,
        show ((2 : ℤ) ^ (r - s)) = ((2 ^ (r - s) : ℕ) : ℤ) by push_cast; rfl, ← Int.natCast_div,
        this, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hlt,
        zero_add]
lemma isInv_init (M : ℕ) (ω : ℕ → Bool) :
    ISInv M ω (Config.init (intervalSample 0) (ISState.init 0 M)) := by
  refine ⟨rfl, rfl, by simp [Config.init, ISState.init, bitsValue], by simp [Config.init, ISState.init], ?_⟩
  intro _; simp [Config.init, ISState.init]
lemma sample_struct (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (hM : 1 ≤ M) (Z : ℕ) (ω : ℕ → Bool)
    (out : SampleOut) (h : sampleRun w O Z M Δ ω = some out) :
    ∃ c1 c2, (intervalSample w).run O w ω (ISState.init Z M) = some c1 ∧
      (recycle w).run O w (fun j => ω (c1.pos + j))
        (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) = some c2 ∧
      out.X = c1.st.lo ∧ out.sv = c2.st.sv ∧ out.Um = c2.st.Um ∧ out.Up = c2.st.Up ∧
      out.T = max out.r out.sv ∧
      (out.r : ℤ) = max 0 ((out.tFinal : ℤ) - (Nat.log 2 M : ℤ)) ∧
      out.V = (Z : ℤ) * 2 ^ out.sv + (bitsValue ω 0 out.sv : ℤ) ∧
      ((out.Um ≤ out.V ∧ out.V < out.Up ∧ (out.M' : ℤ) = out.Up - out.Um ∧
          (out.Z' : ℤ) = out.V - out.Um) ∨
        (¬ (out.Um ≤ out.V ∧ out.V < out.Up) ∧ out.M' = 1 ∧ out.Z' = 0)) := by
  unfold sampleRun at h
  rcases h1 : (intervalSample w).run O w ω (ISState.init Z M) with _ | c1
  · simp [h1] at h
  rcases h2 : (recycle w).run O w (fun j => ω (c1.pos + j))
      (RecState.init Z M Δ c1.st.lo c1.st.r c1.st.bs) with _ | c2
  · simp [h1, h2] at h
  simp only [h1, h2, Option.some.injEq] at h
  subst h
  obtain ⟨n1, hc1, hh1⟩ := run_some _ _ _ _ _ _ h1
  have I1 : ISInv M ω c1 := by
    rw [hc1]
    refine iter_inv _ _ _ _ _ _ ?_ (fun c hc => isInv_step O w M hM ω c hc) n1
    refine ⟨rfl, rfl, by simp [Config.init, ISState.init, bitsValue],
      by simp [Config.init, ISState.init], ?_⟩
    intro _; simp [Config.init, ISState.init]
  have hd1 : c1.st.pc = ISPC.done := by
    rw [hc1]; exact isStep_halt w _ hh1
  obtain ⟨n2, hc2, hh2⟩ := run_some _ _ _ _ _ _ h2
  have I2 : RInv Z c1.st.r c1.st.bs (fun j => ω (c1.pos + j)) c2 := by
    rw [hc2]
    refine iter_inv _ _ _ _ _ _ ?_ (fun c hc => rinv_step O w _ _ _ _ c hc) n2
    refine ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩ <;> simp [Config.init, RecState.init]
  have hd2 : c2.st.pc = RecPC.done := by
    rw [hc2]; exact recStep_halt w _ hh2
  obtain ⟨-, hpos, hbs, -, hnb⟩ := I1
  obtain ⟨-, -, -, hB, hC⟩ := I2
  obtain ⟨hp2, hbs2⟩ := hB (by simp [hd2])
  obtain ⟨hV, hdisj⟩ := hC hd2
  refine ⟨c1, c2, rfl, h2, rfl, rfl, rfl, rfl, ?_, hnb (by simp [hd1]), ?_, hdisj⟩
  · show c1.pos + c2.pos = max c1.st.r c2.st.sv
    omega
  · show c2.st.V = (Z : ℤ) * 2 ^ c2.st.sv + (bitsValue ω 0 c2.st.sv : ℤ)
    rw [hV, hbs2, hbs, ← bits_combine ω c1.st.r c2.st.sv, hpos]
lemma sample_det (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (hM : 1 ≤ M) (Z Z' : ℕ) (ω ω' : ℕ → Bool)
    (out out' : SampleOut) (h : sampleRun w O Z M Δ ω = some out)
    (h' : sampleRun w O Z' M Δ ω' = some out') (hX : out.X = out'.X) :
    out.sv = out'.sv ∧ out.Um = out'.Um ∧ out.Up = out'.Up := by
  obtain ⟨c1, c2, -, h2, hX1, e1, e2, e3, -⟩ := sample_struct w O M Δ hM Z ω out h
  obtain ⟨c1', c2', -, h2', hX1', e1', e2', e3', -⟩ := sample_struct w O M Δ hM Z' ω' out' h'
  have hlo : c1.st.lo = c1'.st.lo := by rw [← hX1, ← hX1', hX]
  have R := run_rel (recycle w) O w _ _ _ _ RRel
    (by unfold RRel; simp [RecState.init, hlo]) (fun a b hab => rrel_step O w _ _ a b hab)
    (fun a b hab => rrel_halt w a b hab) c2 c2' h2 h2'
  obtain ⟨-, f2, -, -, -, f6, f7, -⟩ := R
  exact ⟨e1.trans (f2.trans e1'.symm), e2.trans (f6.trans e2'.symm), e3.trans (f7.trans e3'.symm)⟩
lemma bitsValue_congr (ω ω' : ℕ → Bool) (st m : ℕ) (h : ∀ j, j < m → ω (st + j) = ω' (st + j)) :
    bitsValue ω st m = bitsValue ω' st m := by
  unfold bitsValue
  apply Finset.sum_congr rfl
  intro j hj; rw [h j (Finset.mem_range.1 hj)]
lemma bitsValue_inj (ω ω' : ℕ → Bool) (s : ℕ) (h : bitsValue ω 0 s = bitsValue ω' 0 s) :
    ∀ j, j < s → ω j = ω' j := by
  induction s with
  | zero => intro j hj; omega
  | succ s ih =>
    rw [bitsValue_succ, bitsValue_succ] at h
    have e1 : (if ω (0 + s) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have e2 : (if ω' (0 + s) = true then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hlow : bitsValue ω 0 s = bitsValue ω' 0 s := by
      generalize (if ω (0 + s) = true then 1 else 0) = a at h e1
      generalize (if ω' (0 + s) = true then 1 else 0) = b at h e2
      omega
    have hmod : (if ω (0 + s) = true then 1 else 0) = (if ω' (0 + s) = true then 1 else 0) := by
      generalize (if ω (0 + s) = true then 1 else 0) = a at h e1
      generalize (if ω' (0 + s) = true then 1 else 0) = b at h e2
      omega
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact ih hlow j hj
    · simp only [zero_add] at hmod
      cases h1 : ω j <;> cases h2 : ω' j <;> simp_all
lemma bitsValue_surj (s b : ℕ) (hb : b < 2 ^ s) : ∃ ω : ℕ → Bool, bitsValue ω 0 s = b := by
  induction s generalizing b with
  | zero => exact ⟨fun _ => false, by simp [bitsValue]; omega⟩
  | succ s ih =>
    obtain ⟨ω₁, h₁⟩ := ih (b / 2) (by rw [pow_succ] at hb; omega)
    refine ⟨Function.update ω₁ s (decide (b % 2 = 1)), ?_⟩
    rw [bitsValue_succ, bitsValue_congr _ ω₁ 0 s (fun j hj => by
      simp [Function.update, show j ≠ s by omega]), h₁]
    simp only [zero_add, Function.update_self]
    by_cases hb2 : b % 2 = 1 <;> simp [hb2] <;> omega
instance fairBit_prob : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_div, ← two_mul, ENNReal.inv_mul_cancel_left] <;> norm_num
lemma fairBit_singleton (b : Bool) : fairBit {b} = 1 / 2 := by
  cases b <;> simp [fairBit]
lemma coin_cyl (ω₀ : ℕ → Bool) (s : ℕ) :
    coinMeasure {ω | ∀ j, j < s → ω j = ω₀ j} = (1 / 2 : ℝ≥0∞) ^ s := by
  have : {ω : ℕ → Bool | ∀ j, j < s → ω j = ω₀ j} =
      Set.pi (↑(Finset.range s)) (fun j => ({ω₀ j} : Set Bool)) := by
    ext ω; simp
  rw [this, coinMeasure]
  refine (Measure.infinitePi_pi (μ := fun _ : ℕ => fairBit) (fun _ _ => measurableSet_singleton _)).trans ?_
  simp [fairBit_singleton]
lemma coin_bits (s b : ℕ) (hb : b < 2 ^ s) :
    coinMeasure {ω | bitsValue ω 0 s = b} = (1 / 2 : ℝ≥0∞) ^ s := by
  obtain ⟨ω₀, h₀⟩ := bitsValue_surj s b hb
  have : {ω : ℕ → Bool | bitsValue ω 0 s = b} = {ω | ∀ j, j < s → ω j = ω₀ j} := by
    ext ω; simp only [Set.mem_setOf_eq]
    constructor
    · intro h; exact bitsValue_inj ω ω₀ s (h.trans h₀.symm)
    · intro h; rw [← h₀]; exact bitsValue_congr ω ω₀ 0 s (fun j hj => by simpa using h j hj)
  rw [this, coin_cyl]
lemma uniformNat_apply (M : ℕ) (S : Set ℕ) :
    uniformNat M S = (M : ℝ≥0∞)⁻¹ * ∑ z ∈ Finset.range M, S.indicator 1 z := by
  simp [uniformNat]
lemma coinFraction_bounds (ω : ℕ → Bool) (s : ℕ) :
    (bitsValue ω 0 s : ℝ) / 2 ^ s ≤ coinFraction ω ∧
      coinFraction ω ≤ ((bitsValue ω 0 s : ℝ) + 1) / 2 ^ s := by
  set f : ℕ → ℝ := fun j => bitReal (ω j) / 2 ^ (j + 1) with hf
  have f0 : ∀ j, 0 ≤ f j := fun j => by
    simp only [hf, bitReal]; split_ifs <;> positivity
  have f1 : ∀ j, f j ≤ (1 / 2) ^ j * (1 / 2) := fun j => by
    simp only [hf, bitReal]
    rw [← pow_succ, div_pow, one_pow]
    split_ifs <;> simp
  have hg : Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * (1 / 2)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  have hs : Summable f := Summable.of_nonneg_of_le f0 f1 hg
  have hsplit := hs.sum_add_tsum_nat_add s
  have hpart : ∀ s, ∑ i ∈ Finset.range s, f i = (bitsValue ω 0 s : ℝ) / 2 ^ s := by
    intro s
    induction s with
    | zero => simp [bitsValue]
    | succ s ih =>
      rw [Finset.sum_range_succ, ih, bitsValue_succ]
      simp only [hf, bitReal, zero_add]
      split_ifs <;> push_cast <;> field_simp <;> ring
  have htail0 : 0 ≤ ∑' i, f (i + s) := tsum_nonneg (fun i => f0 _)
  have htail1 : ∑' i, f (i + s) ≤ 1 / 2 ^ s := by
    have hg' : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i * (1 / 2) ^ (s + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    calc ∑' i, f (i + s) ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i * (1 / 2) ^ (s + 1) := by
          refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff s).2 hs) hg'
          refine (f1 _).trans (le_of_eq ?_)
          rw [← pow_succ, ← pow_add]; ring_nf
      _ = 1 / 2 ^ s := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          rw [pow_succ]; field_simp; rw [← mul_pow]; norm_num
  have hcf : coinFraction ω = ∑ i ∈ Finset.range s, f i + ∑' i, f (i + s) := by
    rw [hsplit]; rfl
  rw [hcf, hpart s]
  constructor
  · linarith
  · rw [add_div]; linarith
lemma uniformNat_ge (M : ℕ) : uniformNat M {z | M ≤ z} = 0 := by
  rw [uniformNat_apply]
  rw [Finset.sum_eq_zero (fun z hz => ?_), mul_zero]
  rw [Set.indicator_of_notMem]
  simp only [Set.mem_setOf_eq, not_le]; exact Finset.mem_range.1 hz
lemma uniformNat_single (M z0 : ℕ) (hz : z0 < M) : uniformNat M {z0} = (M : ℝ≥0∞)⁻¹ := by
  rw [uniformNat_apply, Finset.sum_eq_single z0]
  · simp
  · intro b _ hb; rw [Set.indicator_of_notMem]; simpa using hb
  · intro h; exact absurd (Finset.mem_range.2 hz) h
instance coin_prob : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance
lemma stepMeasure_prod (M : ℕ) (A : Set ℕ) (B : Set (ℕ → Bool)) :
    stepMeasure M (A ×ˢ B) = uniformNat M A * coinMeasure B := by
  unfold stepMeasure
  rw [Measure.prod_prod]
lemma F_nonneg (O : CDFOracle) (hO : O.Valid) (n : ℕ) : 0 ≤ O.F n :=
  hO.cdf.nonneg_zero.trans (hO.cdf.mono (Nat.zero_le n))
lemma F_le_one (O : CDFOracle) (hO : O.Valid) (n : ℕ) : O.F n ≤ 1 :=
  hO.cdf.mono.ge_of_tendsto hO.cdf.tendsto_one n
lemma cdfPrev_nonneg (O : CDFOracle) (hO : O.Valid) (n : ℕ) : 0 ≤ cdfPrev O.F n := by
  unfold cdfPrev; split_ifs
  · exact le_rfl
  · exact F_nonneg O hO _
lemma ofReal_eq (s M : ℕ) (hM : 1 ≤ M) :
    ENNReal.ofReal (1 / (2 ^ s * M)) = (M : ℝ≥0∞)⁻¹ * (1 / 2 : ℝ≥0∞) ^ s := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_natCast,
    ENNReal.ofReal_ofNat, one_div, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
    one_div, ENNReal.inv_pow, mul_comm]
end OnlineRealSampling.Exact.F9
open OnlineRealSampling.Exact
open OnlineRealSampling.Exact.F9
theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M)
    (hMΔ : M ≤ Δ) (x : ℕ) (hx : 0 < pmf O.F x) :
    ∃ (s : ℕ) (Um Up : ℤ),
      (∀ (p : ℕ × (ℕ → Bool)) (out : SampleOut), sampleOn w O.toOracleAccess M Δ p = some out →
        out.X = x →
          out.sv = s ∧ out.Um = Um ∧ out.Up = Up ∧ out.T = max out.r s ∧
          (out.r : ℤ) = max 0 ((out.tFinal : ℤ) - (Nat.log 2 M : ℤ)) ∧
          ((Um ≤ out.V ∧ out.V < Up ∧ (out.M' : ℤ) = Up - Um ∧ (out.Z' : ℤ) = out.V - Um) ∨
            (¬ (Um ≤ out.V ∧ out.V < Up) ∧ out.M' = 1 ∧ out.Z' = 0))) ∧
      ∀ v : ℤ, Um ≤ v → v < Up →
        stepMeasure M {p | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧ out.X = x ∧
            out.V = v} = ENNReal.ofReal (1 / (2 ^ s * M)) := by
  have hlaw := (Aux.sample_law w O hO M Δ hM).2 x
  have hpos : stepMeasure M (sampleEvent w O.toOracleAccess M Δ x) ≠ 0 := by
    rw [hlaw]; exact ENNReal.ofReal_pos.2 hx |>.ne'
  have hbig : stepMeasure M {p : ℕ × (ℕ → Bool) | M ≤ p.1} = 0 := by
    have : {p : ℕ × (ℕ → Bool) | M ≤ p.1} = {z | M ≤ z} ×ˢ Set.univ := by ext p; simp
    rw [this, stepMeasure_prod, uniformNat_ge, zero_mul]
  obtain ⟨p0, ⟨out0, h0, hX0⟩, hp0⟩ : ∃ p ∈ sampleEvent w O.toOracleAccess M Δ x, ¬ M ≤ p.1 := by
    by_contra hcon
    push Not at hcon
    exact hpos (measure_mono_null (fun p hp => hcon p hp) hbig)
  have hz0 : p0.1 < M := by omega
  refine ⟨out0.sv, out0.Um, out0.Up, ?_, ?_⟩
  · intro p out h hX
    obtain ⟨c1, c2, -, -, -, -, -, -, hT, hr, -, hdisj⟩ := sample_struct w _ M Δ hM p.1 p.2 out h
    obtain ⟨e1, e2, e3⟩ := sample_det w _ M Δ hM p.1 p0.1 p.2 p0.2 out out0 h h0 (hX.trans hX0.symm)
    rw [← e1, ← e2, ← e3]
    exact ⟨rfl, rfl, rfl, hT, hr, hdisj⟩
  · intro v hv1 hv2
    set s := out0.sv with hs
    have P52 := proposition_5_2 w O hO M Δ p0.1 hM hMΔ hz0 p0.2 out0 h0
    rw [hX0] at P52
    obtain ⟨-, -, -, hUp, hUm, -, -, -⟩ := P52
    have hP : (0 : ℝ) < 2 ^ s := by positivity
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hv0 : 0 ≤ v := by
      have : (0 : ℝ) ≤ out0.Um :=
        le_trans (by have := cdfPrev_nonneg O hO x; positivity) hUm
      have : (0 : ℤ) ≤ out0.Um := by exact_mod_cast this
      omega
    have hvlt : v < 2 ^ s * M := by
      have h1 : (out0.Up : ℝ) ≤ 2 ^ s * M := by
        have := F_le_one O hO x
        calc (out0.Up : ℝ) ≤ 2 ^ s * M * O.F x := hUp
          _ ≤ 2 ^ s * M * 1 := by gcongr
          _ = 2 ^ s * M := by ring
      have : out0.Up ≤ 2 ^ s * (M : ℤ) := by exact_mod_cast h1
      omega
    set N := v.toNat with hN
    have hNv : (N : ℤ) = v := Int.toNat_of_nonneg hv0
    have hNlt : N < 2 ^ s * M := by
      have : (N : ℤ) < 2 ^ s * (M : ℤ) := by rw [hNv]; exact hvlt
      exact_mod_cast this
    set z0 := N / 2 ^ s with hz0def
    set b0 := N % 2 ^ s with hb0def
    have hP' : 0 < 2 ^ s := by positivity
    have hz0M : z0 < M := by
      rw [hz0def, Nat.div_lt_iff_lt_mul hP', mul_comm]; exact hNlt
    have hb0 : b0 < 2 ^ s := Nat.mod_lt _ hP'
    have hNdec : N = z0 * 2 ^ s + b0 := by
      rw [hz0def, hb0def, mul_comm]; exact (Nat.div_add_mod N (2 ^ s)).symm
    set S := {p : ℕ × (ℕ → Bool) | ∃ out, sampleOn w O.toOracleAccess M Δ p = some out ∧
      out.X = x ∧ out.V = v} with hS
    set Ev := ({z0} : Set ℕ) ×ˢ {ω : ℕ → Bool | bitsValue ω 0 s = b0} with hEv
    have P53 := (proposition_5_3 w O hO M hM).1
    rw [ae_iff] at P53
    set Bad := {p : ℕ × (ℕ → Bool) | ¬∃ c : Config ISState,
        intervalSampleOn w O.toOracleAccess M p = some c ∧
        cdfPrev O.F c.st.lo ≤ Qvar M p.1 p.2 ∧ Qvar M p.1 p.2 ≤ O.F c.st.lo ∧
        ∀ y : ℕ, cdfPrev O.F y ≤ Qvar M p.1 p.2 → Qvar M p.1 p.2 ≤ O.F y → y = c.st.lo}
      with hBad
    have hSE : S ⊆ Ev := by
      rintro p ⟨out, h, hX, hV⟩
      obtain ⟨c1, c2, -, -, -, -, -, -, -, -, hVf, -⟩ := sample_struct w _ M Δ hM p.1 p.2 out h
      obtain ⟨e1, -, -⟩ := sample_det w _ M Δ hM p.1 p0.1 p.2 p0.2 out out0 h h0 (hX.trans hX0.symm)
      rw [e1, hV] at hVf
      have hbl := bitsValue_lt p.2 0 s
      have hNe : N = p.1 * 2 ^ s + bitsValue p.2 0 s := by
        have : (N : ℤ) = (p.1 * 2 ^ s + bitsValue p.2 0 s : ℕ) := by
          rw [hNv, hVf]; push_cast; ring
        exact_mod_cast this
      refine ⟨?_, ?_⟩
      · show p.1 = z0
        rw [hz0def, hNe, mul_comm, Nat.mul_add_div hP', Nat.div_eq_of_lt hbl, add_zero]
      · show bitsValue p.2 0 s = b0
        rw [hb0def, hNe, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbl]
    have hES : Ev ⊆ S ∪ Bad := by
      rintro p ⟨hp1, hp2⟩
      simp only [Set.mem_singleton_iff] at hp1
      simp only [Set.mem_setOf_eq] at hp2
      by_cases hg : p ∈ Bad
      · exact Or.inr hg
      left
      simp only [hBad, Set.mem_setOf_eq, not_not] at hg
      obtain ⟨c, hc, -, -, huniq⟩ := hg
      obtain ⟨cf1, cf2⟩ := coinFraction_bounds p.2 s
      rw [hp2] at cf1 cf2
      have hQ : (M : ℝ) * Qvar M p.1 p.2 = z0 + coinFraction p.2 := by
        unfold Qvar; rw [hp1]; field_simp
      have hb1 : (b0 : ℝ) ≤ coinFraction p.2 * 2 ^ s := (div_le_iff₀ hP).1 cf1
      have hb2 : coinFraction p.2 * 2 ^ s ≤ (b0 : ℝ) + 1 := (le_div_iff₀ hP).1 cf2
      have hvR : (v : ℝ) = z0 * 2 ^ s + b0 := by
        have : (v : ℤ) = (z0 * 2 ^ s + b0 : ℕ) := by rw [← hNv, hNdec]
        rw [this]; push_cast; ring
      have hUmR : (out0.Um : ℝ) ≤ v := by exact_mod_cast hv1
      have hUpR : (v : ℝ) + 1 ≤ out0.Up := by
        have : v + 1 ≤ out0.Up := by omega
        exact_mod_cast this
      have hPMQ : 2 ^ s * (M : ℝ) * Qvar M p.1 p.2 = 2 ^ s * z0 + 2 ^ s * coinFraction p.2 := by
        rw [mul_assoc, hQ]; ring
      have hlo1 : cdfPrev O.F x ≤ Qvar M p.1 p.2 := by
        have key : 2 ^ s * (M : ℝ) * cdfPrev O.F x ≤ 2 ^ s * (M : ℝ) * Qvar M p.1 p.2 := by
          rw [hPMQ]; nlinarith
        exact le_of_mul_le_mul_left key (by positivity)
      have hlo2 : Qvar M p.1 p.2 ≤ O.F x := by
        have key : 2 ^ s * (M : ℝ) * Qvar M p.1 p.2 ≤ 2 ^ s * (M : ℝ) * O.F x := by
          rw [hPMQ]; nlinarith
        exact le_of_mul_le_mul_left key (by positivity)
      have hlo : x = c.st.lo := huniq x hlo1 hlo2
      have hc' : (intervalSample w).run O.toOracleAccess w p.2 (ISState.init p.1 M) = some c := hc
      obtain ⟨c2, hc2⟩ := run_of_halts _ _ _ _ _
        (Aux.recycle_halts w O hO p.1 M Δ c.st.lo c.st.r c.st.bs (hlo ▸ hx)
          (fun j => p.2 (c.pos + j)))
      have hso : ∃ out, sampleOn w O.toOracleAccess M Δ p = some out := by
        unfold sampleOn sampleRun; rw [hc']; dsimp only; rw [hc2]; exact ⟨_, rfl⟩
      obtain ⟨out, hout⟩ := hso
      obtain ⟨c1, c2', h1, -, hX1, -, -, -, -, -, hVf, -⟩ :=
        sample_struct w _ M Δ hM p.1 p.2 out hout
      have hc1 : c1 = c := Option.some.inj (h1.symm.trans hc')
      have hXx : out.X = x := by rw [hX1, hc1, hlo]
      obtain ⟨e1, -, -⟩ :=
        sample_det w _ M Δ hM p.1 p0.1 p.2 p0.2 out out0 hout h0 (hXx.trans hX0.symm)
      refine ⟨out, hout, hXx, ?_⟩
      rw [hVf, e1, hp2, hp1, ← hNv, hNdec]; push_cast; ring
    have hEvm : stepMeasure M Ev = ENNReal.ofReal (1 / (2 ^ s * M)) := by
      rw [hEv, stepMeasure_prod, uniformNat_single M z0 hz0M, coin_bits s b0 hb0, ofReal_eq s M hM]
    rw [← hEvm]
    refine le_antisymm (measure_mono hSE) ?_
    calc stepMeasure M Ev ≤ stepMeasure M (S ∪ Bad) := measure_mono hES
      _ ≤ stepMeasure M S + stepMeasure M Bad := measure_union_le _ _
      _ = stepMeasure M S := by rw [P53, add_zero]
