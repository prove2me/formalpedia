-- Prove2me | solution 1 for SimpleOmega94.speedup_ram
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T21:37:49.052511+00:00
-- url     : https://prove2.me/submissions/e4af9c5f-8142-43b8-9f08-7da2658c7165

import Definitions.hex_9b.hex_30.Def_SimpleOmega94_Networks
import Theorems.hex_50.hex_7c.Thm_SimpleOmega94_speedup_ram_shell
import Theorems.hex_b5.hex_3c.Thm_SimpleOmega94_speedup_ram_p3
import Theorems.hex_ec.hex_d8.Thm_SimpleOmega94_speedup_ram_p4a
import Theorems.hex_ce.hex_8e.Thm_SimpleOmega94_speedup_ram_p4b
import Theorems.hex_0c.hex_56.Thm_SimpleOmega94_speedup_ram_p4c
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

set_option autoImplicit false

open BigOperators
open scoped Classical

namespace SimpleOmega94.SpeedupRAM

/-! ## Section 1: Pure Execution, Packet-List, Memory-Preservation, and Greedy Bin-Packing Helpers -/

private def progAt (prog : RAMProgram) (pc₀ : ℕ) (sub : RAMProgram) : Prop :=
  ∀ (i : ℕ) (hi : i < sub.length), prog[pc₀ + i]? = some sub[i]

private def evalCount (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} (prog : RAMProgram)
    (n : ℕ) (st : RAMState w) : ZMod p :=
  Nat.rec (motive := fun _ => RAMState w → ZMod p)
    (fun st => if st.halted && st.accepted then 1 else 0)
    (fun _ ih st =>
      if st.halted then (if st.accepted then 1 else 0)
      else
        match prog[st.pc]? with
        | some (.guessBit _) =>
          ih (ramStep prog st false).1 + ih (ramStep prog st true).1
        | _ =>
          ih (ramStep prog st false).1) n st

private def haltsWithin {w : ℕ} (prog : RAMProgram) (n : ℕ) (st : RAMState w) : Prop :=
  Nat.rec (motive := fun _ => RAMState w → Prop)
    (fun st => st.halted = true)
    (fun _ ih st => st.halted = true ∨ ∀ c : Bool, ih (ramStep prog st c).1) n st

private def DetExec {w : ℕ} (prog : RAMProgram) (k : ℕ) (s₁ s₂ : RAMState w) : Prop :=
  Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
    (fun s₁ s₂ => s₁ = s₂)
    (fun _ ih s₁ s₂ =>
      s₁.halted = false ∧
      (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
      ih (ramStep prog s₁ false).1 s₂) k s₁ s₂

private lemma progAt_split {prog p₁ p₂ : RAMProgram} {pc₀ : ℕ}
    (h : progAt prog pc₀ (p₁ ++ p₂)) :
    progAt prog pc₀ p₁ ∧ progAt prog (pc₀ + p₁.length) p₂ := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · have h1 := h i (by simp; omega)
    simpa [List.getElem_append_left hi] using h1
  · have h2 := h (p₁.length + i) (by simp; omega)
    have hidx : pc₀ + (p₁.length + i) = pc₀ + p₁.length + i := by omega
    rw [hidx, List.getElem_append_right (by omega)] at h2
    simpa [Nat.add_sub_cancel_left] using h2

private lemma progAt_peel {prog p₁ p₂ : RAMProgram} {pc₀ len : ℕ}
    (h : progAt prog pc₀ (p₁ ++ p₂)) (hlen : p₁.length = len) :
    progAt prog pc₀ p₁ ∧ progAt prog (pc₀ + len) p₂ := by
  subst hlen; exact progAt_split h

private lemma ramStep_nonGuess {w : ℕ} (prog : RAMProgram) (st : RAMState w)
    (hng : ∀ d, prog[st.pc]? ≠ some (.guessBit d)) (c : Bool) :
    ramStep prog st c = ((ramStep prog st false).1, false) := by
  unfold ramStep
  by_cases hh : st.halted = true
  · simp [hh]
  · simp only [hh]
    cases hg : prog[st.pc]? with
    | none => simp
    | some instr =>
      cases instr with
      | guessBit d => exact absurd hg (hng d)
      | _ => simp

private lemma ramState_pc_eq {w : ℕ} {pc₁ pc₂ : ℕ} {regs : Fin 8 → BitVec w}
    {mem : ℕ → BitVec w} {h a : Bool} (hpc : pc₁ = pc₂) :
    ({ pc := pc₁, regs := regs, mem := mem, halted := h, accepted := a } : RAMState w) =
    { pc := pc₂, regs := regs, mem := mem, halted := h, accepted := a } := by
  subst hpc; rfl

private lemma detExec_cast {w : ℕ} {prog : RAMProgram} {k : ℕ} {s₁ s₂ s₁' s₂' : RAMState w}
    (d : (fun {w : ℕ} (prog : RAMProgram) (k : ℕ) =>
      Nat.rec (motive := fun _ => RAMState w → RAMState w → Prop)
        (fun s₁ s₂ => s₁ = s₂)
        (fun _ ih s₁ s₂ =>
          s₁.halted = false ∧
          (∀ d, prog[s₁.pc]? ≠ some (.guessBit d)) ∧
          ih (ramStep prog s₁ false).1 s₂) k) prog k s₁ s₂)
    (h1 : s₁ = s₁') (h2 : s₂ = s₂') : DetExec prog k s₁' s₂' := by
  subst h1; subst h2; exact d

private lemma DetExec.trans {w : ℕ} {prog : RAMProgram} {k₁ k₂ : ℕ} {s₀ s₁ s₂ : RAMState w}
    (h₁ : DetExec prog k₁ s₀ s₁) (h₂ : DetExec prog k₂ s₁ s₂) :
    DetExec prog (k₁ + k₂) s₀ s₂ := by
  induction k₁ generalizing s₀ with
  | zero =>
    change s₀ = s₁ at h₁; subst h₁
    simpa [Nat.zero_add] using h₂
  | succ k ih =>
    obtain ⟨hh, hng, hrest⟩ := h₁
    rw [Nat.succ_add]
    exact ⟨hh, hng, ih hrest⟩

private lemma detExec_haltsWithin {w : ℕ} {prog : RAMProgram} {k : ℕ} {s₀ s₁ : RAMState w}
    (h : DetExec prog k s₀ s₁) {fuel : ℕ} (hf : k ≤ fuel)
    (h1 : haltsWithin prog (fuel - k) s₁) : haltsWithin prog fuel s₀ := by
  induction k generalizing s₀ fuel with
  | zero => change s₀ = s₁ at h; subst h; simpa using h1
  | succ k ih =>
    obtain ⟨_, hng, hrest⟩ := h
    cases fuel with
    | zero => omega
    | succ f =>
      change s₀.halted = true ∨ ∀ c : Bool, haltsWithin prog f (ramStep prog s₀ c).1
      refine Or.inr fun c => ?_
      rw [congrArg Prod.fst (ramStep_nonGuess prog s₀ hng c)]
      exact ih hrest (by omega) (by simpa [Nat.succ_sub_succ] using h1)

private lemma detExec_evalCount_eq (p : ℕ) [Fact (Nat.Prime p)] {w : ℕ} {prog : RAMProgram}
    {k : ℕ} {s₀ s₁ : RAMState w}
    (h : DetExec prog k s₀ s₁) {fuel : ℕ} (hf : k ≤ fuel) :
    evalCount p prog fuel s₀ = evalCount p prog (fuel - k) s₁ := by
  induction k generalizing s₀ fuel with
  | zero => change s₀ = s₁ at h; subst h; simp
  | succ k ih =>
    obtain ⟨hh, hng, hrest⟩ := h
    cases fuel with
    | zero => omega
    | succ f =>
      change (if s₀.halted then (if s₀.accepted then 1 else 0)
        else match prog[s₀.pc]? with
          | some (.guessBit _) =>
            evalCount p prog f (ramStep prog s₀ false).1 +
            evalCount p prog f (ramStep prog s₀ true).1
          | _ => evalCount p prog f (ramStep prog s₀ false).1) = _
      simp only [hh, Bool.false_eq_true, ite_false]
      cases hpc : prog[s₀.pc]? with
      | none => rw [ih hrest (by omega), Nat.succ_sub_succ]
      | some instr =>
        cases instr with
        | guessBit d => exact absurd hpc (hng d)
        | _ => rw [ih hrest (by omega), Nat.succ_sub_succ]

private def mkPkt (w : ℕ) (a0 a1 a2 a3 a4 a5 a6 a7 : ℕ) (w8 : BitVec w) : Fin 10 → BitVec w :=
  fun f => match f.1 with
  | 0 => BitVec.ofNat w a0 | 1 => BitVec.ofNat w a1 | 2 => BitVec.ofNat w a2
  | 3 => BitVec.ofNat w a3 | 4 => BitVec.ofNat w a4 | 5 => BitVec.ofNat w a5
  | 6 => BitVec.ofNat w a6 | 7 => BitVec.ofNat w a7 | 8 => w8 | _ => 0

private def isCellTemp (SBase a : ℕ) : Prop :=
  a = SBase + 16 ∨ a = SBase + 17 ∨ a = SBase + 18 ∨ (SBase + 20 ≤ a ∧ a ≤ SBase + 31)

/-- Compact memory-preservation predicate: `m` agrees with `mem0` everywhere below `batchBufBase`
outside the dynamic Phase 4/5 scratch block `[SBase + 8, SBase + 31]`. -/
private def memPres {w : ℕ} (SBase batchBufBase : ℕ) (mem0 m : ℕ → BitVec w) : Prop :=
  ∀ a, a < batchBufBase → ¬ (SBase + 8 ≤ a ∧ a ≤ SBase + 31) → m a = mem0 a

private def emitListMem {w : ℕ} (bitPos : ℕ) (L : List (Fin 10 → BitVec w))
    (m : ℕ → BitVec w) : ℕ → BitVec w := fun a =>
  if _h : bitPos ≤ a ∧ a < bitPos + L.length * (10 * w) then
    let d := a - bitPos
    let k := d / (10 * w)
    let rem := d % (10 * w)
    if _h9 : rem < 9 * w then
      if ((L.getD k (fun _ => 0)) ⟨rem / w, Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)⟩).getLsbD (rem % w)
      then BitVec.ofNat w 1 else 0
    else m a
  else m a

private def packPkts {w ℓ N_pkt : ℕ} (hw : 1 ≤ w)
    (pkts : Fin N_pkt → Fin 10 → BitVec w) : Fin ℓ → Bool := fun idx =>
  if h : idx.1 < N_pkt * (10 * w) then
    let k := idx.1 / (10 * w)
    let rem := idx.1 % (10 * w)
    have hk : k < N_pkt := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
    have hf : rem / w < 10 := Nat.div_lt_of_lt_mul (by
      have hmod : rem < 10 * w := Nat.mod_lt idx.1 (by omega)
      rw [mul_comm]; exact hmod)
    (pkts ⟨k, hk⟩ ⟨rem / w, hf⟩).getLsbD (rem % w)
  else false

private def packList {w ℓ N_pkt : ℕ} (hw : 1 ≤ w)
    (L : List (Fin 10 → BitVec w)) : Fin ℓ → Bool :=
  packPkts (N_pkt := N_pkt) hw (fun k : Fin N_pkt => L.getD k.1 (fun _ => 0))

private lemma packList_nil {w ℓ N_pkt : ℕ} (hw : 1 ≤ w) (i : Fin ℓ) :
    packList (N_pkt := N_pkt) hw [] i = false := by
  unfold packList packPkts; split_ifs <;> simp

private lemma emitListMem_outside {w : ℕ} {bitPos a : ℕ} {L : List (Fin 10 → BitVec w)} {m : ℕ → BitVec w}
    (h : ¬ (bitPos ≤ a ∧ a < bitPos + L.length * (10 * w))) :
    emitListMem bitPos L m a = m a := by
  unfold emitListMem; rw [dif_neg h]

private lemma emitListMem_append {w : ℕ} (hw : 1 ≤ w) (bitPos : ℕ)
    (L₁ L₂ : List (Fin 10 → BitVec w)) (m : ℕ → BitVec w) :
    emitListMem (bitPos + L₁.length * (10 * w)) L₂ (emitListMem bitPos L₁ m) =
      emitListMem bitPos (L₁ ++ L₂) m := by
  funext a
  have hlen : (L₁ ++ L₂).length * (10 * w) = L₁.length * (10 * w) + L₂.length * (10 * w) := by
    rw [List.length_append, add_mul]
  by_cases h2 : bitPos + L₁.length * (10 * w) ≤ a ∧ a < bitPos + L₁.length * (10 * w) + L₂.length * (10 * w)
  · have h12 : bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w) := by rw [hlen]; omega
    have hnot1 : ¬ (bitPos ≤ a ∧ a < bitPos + L₁.length * (10 * w)) := by omega
    have hsub : a - bitPos = (10 * w) * L₁.length + (a - (bitPos + L₁.length * (10 * w))) := by
      have : (10 * w) * L₁.length = L₁.length * (10 * w) := mul_comm _ _
      omega
    have hpos : 0 < 10 * w := by omega
    have hdiv : (a - bitPos) / (10 * w) = L₁.length + (a - (bitPos + L₁.length * (10 * w))) / (10 * w) := by
      rw [hsub, Nat.mul_add_div hpos]
    have hmod : (a - bitPos) % (10 * w) = (a - (bitPos + L₁.length * (10 * w))) % (10 * w) := by
      rw [hsub, Nat.mul_add_mod]
    have hgetD : (L₁ ++ L₂).getD ((a - bitPos) / (10 * w)) (fun _ => 0) =
        L₂.getD ((a - (bitPos + L₁.length * (10 * w))) / (10 * w)) (fun _ => 0) := by
      rw [hdiv]
      set q2 := (a - (bitPos + L₁.length * (10 * w))) / (10 * w)
      by_cases hlt : q2 < L₂.length
      · have hlt12 : L₁.length + q2 < (L₁ ++ L₂).length := by rw [List.length_append]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt12,
          List.getElem?_eq_getElem hlt, List.getElem_append_right (Nat.le_add_right _ _)]
      · have hge12 : (L₁ ++ L₂).length ≤ L₁.length + q2 := by rw [List.length_append]; omega
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge12,
          List.getElem?_eq_none (by omega : L₂.length ≤ q2)]
    unfold emitListMem; rw [dif_pos h2, dif_pos h12]
    by_cases h9 : (a - (bitPos + L₁.length * (10 * w))) % (10 * w) < 9 * w
    · rw [dif_pos h9, dif_pos (by rw [hmod]; exact h9)]; simp only [hgetD, hmod]
    · have h9' : ¬ (a - bitPos) % (10 * w) < 9 * w := by rw [hmod]; exact h9
      simp only [dif_neg h9, dif_neg h9', dif_neg hnot1]
  · by_cases h1 : bitPos ≤ a ∧ a < bitPos + L₁.length * (10 * w)
    · have h12 : bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w) := by rw [hlen]; omega
      have hk : (a - bitPos) / (10 * w) < L₁.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
      have hgetD : (L₁ ++ L₂).getD ((a - bitPos) / (10 * w)) (fun _ => 0) =
          L₁.getD ((a - bitPos) / (10 * w)) (fun _ => 0) := by
        simp [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_append]; omega : (a - bitPos) / (10 * w) < (L₁ ++ L₂).length),
          List.getElem?_eq_getElem hk, List.getElem_append_left hk]
      unfold emitListMem; rw [dif_neg h2, dif_pos h1, dif_pos h12]
      by_cases h9 : (a - bitPos) % (10 * w) < 9 * w
      · rw [dif_pos h9, dif_pos h9, hgetD]
      · rw [dif_neg h9, dif_neg h9]
    · have hnot12 : ¬ (bitPos ≤ a ∧ a < bitPos + (L₁ ++ L₂).length * (10 * w)) := by rw [hlen]; omega
      unfold emitListMem; rw [dif_neg h2, dif_neg h1, dif_neg hnot12]

private lemma emitListMem_congr {w : ℕ} {bitPos a : ℕ} {L : List (Fin 10 → BitVec w)} {m₁ m₂ : ℕ → BitVec w}
    (hm : m₁ a = m₂ a) : emitListMem bitPos L m₁ a = emitListMem bitPos L m₂ a := by
  unfold emitListMem; split_ifs <;> simp [hm]

private lemma emitListMem_eq_packList {w ℓ N_pkt chunkBase : ℕ} (hw : 1 ≤ w)
    (L : List (Fin 10 → BitVec w)) (hLen : L.length ≤ N_pkt)
    (h9Zero : ∀ pkt ∈ L, pkt ⟨9, by omega⟩ = 0)
    (m : ℕ → BitVec w) (hmZero : ∀ i : Fin ℓ, m (chunkBase + i.1) = 0) :
    ∀ i : Fin ℓ, emitListMem chunkBase L m (chunkBase + i.1) =
      if packList (ℓ := ℓ) (N_pkt := N_pkt) hw L i then BitVec.ofNat w 1 else 0 := by
  intro i
  unfold emitListMem packList packPkts
  have hsub : chunkBase + i.1 - chunkBase = i.1 := Nat.add_sub_cancel_left _ _
  by_cases hL : i.1 < L.length * (10 * w)
  · have hN : i.1 < N_pkt * (10 * w) := lt_of_lt_of_le hL (Nat.mul_le_mul_right _ hLen)
    rw [dif_pos (by omega), dif_pos hN]; simp only [hsub]
    by_cases h9 : i.1 % (10 * w) < 9 * w
    · rw [dif_pos h9]
    · rw [dif_neg h9, hmZero i]
      have hmodLt : i.1 % (10 * w) < 10 * w := Nat.mod_lt _ (by omega)
      have hdiv9 : i.1 % (10 * w) / w = 9 := by
        have hge : 9 ≤ i.1 % (10 * w) / w := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hlt : i.1 % (10 * w) / w < 10 := Nat.div_lt_of_lt_mul (by omega : i.1 % (10 * w) < w * 10)
        omega
      have hkLt : i.1 / (10 * w) < L.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hL)
      have hfLt : i.1 % (10 * w) / w < 10 := Nat.div_lt_of_lt_mul (by omega : i.1 % (10 * w) < w * 10)
      have hpkt : L.getD (i.1 / (10 * w)) (fun _ => 0) ⟨i.1 % (10 * w) / w, hfLt⟩ = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkLt, Option.getD_some]
        have hmem : L[i.1 / (10 * w)] ∈ L := List.getElem_mem hkLt
        have hfin : (⟨i.1 % (10 * w) / w, hfLt⟩ : Fin 10) = ⟨9, by omega⟩ := Fin.ext hdiv9
        rw [hfin]; exact h9Zero _ hmem
      have hzeroBit : (L.getD (i.1 / (10 * w)) (fun _ => 0) ⟨i.1 % (10 * w) / w, hfLt⟩).getLsbD (i.1 % (10 * w) % w) = false := by
        rw [hpkt]; simp
      simp only [hzeroBit, Bool.false_eq_true, ↓reduceIte]
  · rw [dif_neg (by omega), hmZero i]
    by_cases hN : i.1 < N_pkt * (10 * w)
    · rw [dif_pos hN]
      have hkGe : L.length ≤ i.1 / (10 * w) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hkGe]
    · rw [dif_neg hN]; simp

private lemma outerWordOff_le_sum (w : ℕ) {nO : ℕ} (outerW : Fin nO → ℕ) :
    (∑ i : Fin nO, if i.1 < nO then (outerW i + w - 1) / w else 0) ≤ ∑ i : Fin nO, outerW i := by
  refine Finset.sum_le_sum fun i _ => ?_
  rw [if_pos i.2]
  by_cases hw0 : w = 0
  · subst hw0; simp
  · by_cases ha0 : outerW i = 0
    · rw [ha0]; simp [Nat.div_eq_of_lt (by omega : w - 1 < w)]
    · have hle : outerW i + w - 1 ≤ outerW i * w := by
        have h1 : 1 * (w - 1) ≤ outerW i * (w - 1) := Nat.mul_le_mul_right (w - 1) (by omega)
        have h2 : outerW i * w = outerW i + outerW i * (w - 1) := by
          conv_lhs => rw [show w = 1 + (w - 1) by omega]
          rw [mul_add, mul_one]
        omega
      have hcomm : w * outerW i = outerW i * w := mul_comm _ _
      exact (Nat.div_le_iff_le_mul_add_pred (by omega)).mpr (by omega)

private lemma outerWordOff_add_le (w : ℕ) {nOuter : ℕ} (outerW : Fin nOuter → ℕ) (b : Fin nOuter) :
    (∑ i : Fin nOuter, if i.1 < b.1 then (outerW i + w - 1) / w else 0) + (outerW b + w - 1) / w ≤
      ∑ i : Fin nOuter, if i.1 < nOuter then (outerW i + w - 1) / w else 0 := by
  have h1 : (∑ i : Fin nOuter, if i.1 < b.1 then (outerW i + w - 1) / w else 0) + (outerW b + w - 1) / w =
      ∑ i : Fin nOuter, if i.1 ≤ b.1 then (outerW i + w - 1) / w else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    have hu : Finset.univ.filter (fun i : Fin nOuter => i.1 ≤ b.1) =
        insert b (Finset.univ.filter (fun i : Fin nOuter => i.1 < b.1)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]; omega
    rw [hu, Finset.sum_insert (by simp)]; omega
  rw [h1]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [if_pos i.2]
  split_ifs
  · exact le_refl _
  · exact Nat.zero_le _

/-- Pure greedy flush counter matching `phase4BinCheckProg` exactly. -/
private def remFlushes (j N_pkt : ℕ) (sz : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | rem + 1, c, slot, curPkts =>
    let s := sz c
    if curPkts + s ≤ N_pkt then remFlushes j N_pkt sz rem (c + 1) slot (curPkts + s)
    else if slot + 1 < j then remFlushes j N_pkt sz rem (c + 1) (slot + 1) s
    else remFlushes j N_pkt sz rem (c + 1) 0 s + 1

private def adjGt (N_pkt : ℕ) : List ℕ → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => N_pkt < a + b ∧ adjGt N_pkt (b :: rest)

private lemma adjGt_sum_ge {N_pkt : ℕ} : ∀ {ps : List ℕ}, adjGt N_pkt ps → ps.length / 2 * N_pkt ≤ ps.sum
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: rest, ⟨hab, hrest⟩ => by
    have ih : rest.length / 2 * N_pkt ≤ rest.sum :=
      match rest, hrest with
      | [], _ => by simp
      | [_], _ => by simp
      | c :: d :: rs, ⟨_, hrs⟩ => adjGt_sum_ge hrs
    have hlen : (a :: b :: rest).length / 2 = rest.length / 2 + 1 := by simp; omega
    rw [hlen, add_mul, one_mul, List.sum_cons, List.sum_cons]
    omega

private lemma remFlushes_bound {j N_pkt : ℕ} (hj : 1 ≤ j) (hN : 1 ≤ N_pkt)
    (sz : ℕ → ℕ) (n : ℕ) :
    remFlushes j N_pkt sz n 0 0 0 + 1 ≤ 2 * ((∑ i : Fin n, sz i.1) / (j * N_pkt) + 1) := by
  have hgen : ∀ (rem c slot curPkts fPrev : ℕ) (ps : List ℕ),
      slot < j →
      ps.head? = some curPkts →
      ps.length = fPrev * j + slot + 1 →
      adjGt N_pkt ps →
      ∃ psF : List ℕ,
        (fPrev + remFlushes j N_pkt sz rem c slot curPkts) * j + 1 ≤ psF.length ∧
        psF.sum = ps.sum + ∑ i : Fin rem, sz (c + i.1) ∧
        adjGt N_pkt psF := by
    intro rem
    induction rem with
    | zero =>
      intro c slot curPkts fPrev ps _ _ hlen hadj
      exact ⟨ps, by simp [remFlushes]; omega, by simp, hadj⟩
    | succ rem ih =>
      intro c slot curPkts fPrev ps hslot hhead hlen hadj
      have hsumSplit : (∑ i : Fin (rem + 1), sz (c + i.1)) = sz c + ∑ i : Fin rem, sz (c + 1 + i.1) := by
        rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, add_zero, Fin.val_succ]
        congr 1; refine Finset.sum_congr rfl fun i _ => by congr 1; omega
      cases ps with
      | nil => simp at hhead
      | cons hd tl =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        rcases hhead with rfl
        by_cases hfit : hd + sz c ≤ N_pkt
        · have hadj' : adjGt N_pkt ((hd + sz c) :: tl) := by
            cases tl with
            | nil => trivial
            | cons b rs => exact ⟨by have := hadj.1; omega, hadj.2⟩
          obtain ⟨psF, hlenF, hsumF, hadjF⟩ :=
            ih (c + 1) slot (hd + sz c) fPrev ((hd + sz c) :: tl) hslot rfl (by simpa using hlen) hadj'
          have hrf : remFlushes j N_pkt sz (rem + 1) c slot hd = remFlushes j N_pkt sz rem (c + 1) slot (hd + sz c) := by
            simp [remFlushes, hfit]
          refine ⟨psF, by rw [hrf]; exact hlenF, ?_, hadjF⟩
          rw [hsumF, hsumSplit]; simp; omega
        · by_cases hsl : slot + 1 < j
          · have hadj' : adjGt N_pkt (sz c :: hd :: tl) := ⟨by omega, hadj⟩
            obtain ⟨psF, hlenF, hsumF, hadjF⟩ :=
              ih (c + 1) (slot + 1) (sz c) fPrev (sz c :: hd :: tl) hsl rfl (by simp at hlen ⊢; omega) hadj'
            have hrf : remFlushes j N_pkt sz (rem + 1) c slot hd = remFlushes j N_pkt sz rem (c + 1) (slot + 1) (sz c) := by
              simp [remFlushes, hfit, hsl]
            refine ⟨psF, by rw [hrf]; exact hlenF, ?_, hadjF⟩
            rw [hsumF, hsumSplit]; simp; omega
          · have hadj' : adjGt N_pkt (sz c :: hd :: tl) := ⟨by omega, hadj⟩
            have hlen' : (sz c :: hd :: tl).length = (fPrev + 1) * j + 0 + 1 := by
              have : slot + 1 = j := by omega
              have hmul : (fPrev + 1) * j = fPrev * j + j := by ring
              simp at hlen ⊢; omega
            obtain ⟨psF, hlenF, hsumF, hadjF⟩ :=
              ih (c + 1) 0 (sz c) (fPrev + 1) (sz c :: hd :: tl) (by omega) rfl hlen' hadj'
            have hrf : remFlushes j N_pkt sz (rem + 1) c slot hd = remFlushes j N_pkt sz rem (c + 1) 0 (sz c) + 1 := by
              simp [remFlushes, hfit, hsl]
            refine ⟨psF, ?_, ?_, hadjF⟩
            · rw [hrf]; have : fPrev + (remFlushes j N_pkt sz rem (c + 1) 0 (sz c) + 1) =
                fPrev + 1 + remFlushes j N_pkt sz rem (c + 1) 0 (sz c) := by omega
              rw [this]; exact hlenF
            · rw [hsumF, hsumSplit]; simp; omega
  obtain ⟨psF, hlenF, hsumF, hadjF⟩ := hgen n 0 0 0 0 [0] (by omega) rfl (by simp) trivial
  simp only [zero_add, List.sum_cons, List.sum_nil, add_zero] at hlenF hsumF
  set F := remFlushes j N_pkt sz n 0 0 0
  set P := ∑ i : Fin n, sz i.1
  have hge := adjGt_sum_ge hadjF
  rw [hsumF] at hge
  have h2div : F * j ≤ 2 * (psF.length / 2) := by omega
  have hmul : F * (j * N_pkt) ≤ 2 * P := by
    calc F * (j * N_pkt) = (F * j) * N_pkt := by ring
      _ ≤ (2 * (psF.length / 2)) * N_pkt := Nat.mul_le_mul_right _ h2div
      _ = 2 * (psF.length / 2 * N_pkt) := by ring
      _ ≤ 2 * P := Nat.mul_le_mul_left 2 hge
  have hdPos : 0 < j * N_pkt := Nat.mul_pos (by omega) (by omega)
  have hlt : 2 * P < (2 * (P / (j * N_pkt)) + 2) * (j * N_pkt) := by
    have hdm := Nat.div_add_mod P (j * N_pkt)
    have hmod : P % (j * N_pkt) < j * N_pkt := Nat.mod_lt _ hdPos
    have hcomm : j * N_pkt * (P / (j * N_pkt)) = (P / (j * N_pkt)) * (j * N_pkt) := mul_comm _ _
    have hexp : (2 * (P / (j * N_pkt)) + 2) * (j * N_pkt) = 2 * ((P / (j * N_pkt)) * (j * N_pkt)) + 2 * (j * N_pkt) := by ring
    omega
  have hFlt : F < 2 * (P / (j * N_pkt)) + 2 := by
    by_contra hgeF
    have hle : (2 * (P / (j * N_pkt)) + 2) * (j * N_pkt) ≤ F * (j * N_pkt) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  omega


/-! ## Section 2: Tape `D` Encoding & Batch/Slice Lemmas -/

private def mkTapeD {p w s_exp ν R H numEdges B u t ϱ ℓ j : ℕ} [Fact (Nat.Prime p)]
    (src dst : Fin numEdges → Fin H)
    (shift : Fin numEdges → (Fin (ν - s_exp) → Bool))
    (width : Fin numEdges → ℕ)
    (ℬ : TensorNet (ZMod p) (j * ℓ))
    (memBound : ℕ) : ℕ → BitVec w := fun a =>
  let hostLen := 7 + 4 * numEdges
  let R_D := 20 + hostLen + 16 * ℬ.numVerts
  let N_pkt := ℓ / (10 * w)
  if a < 20 then
    match a with
    | 0 => BitVec.ofNat w R_D
    | 1 => BitVec.ofNat w memBound
    | 2 => BitVec.ofNat w 20
    | 3 => BitVec.ofNat w hostLen
    | 4 => BitVec.ofNat w s_exp
    | 5 => BitVec.ofNat w (2 ^ s_exp)
    | 6 => BitVec.ofNat w (min R (2 ^ ν))
    | 7 => BitVec.ofNat w w
    | 8 => BitVec.ofNat w ℓ
    | 9 => BitVec.ofNat w N_pkt
    | 10 => BitVec.ofNat w j
    | 11 => BitVec.ofNat w p
    | 12 => BitVec.ofNat w (Nat.clog 2 p)
    | 13 => BitVec.ofNat w ℬ.numVerts
    | 14 => BitVec.ofNat w ℬ.numIntEdges
    | 15 => BitVec.ofNat w (20 + hostLen)
    | 16 => BitVec.ofNat w (memBound + R_D)
    | 17 => BitVec.ofNat w (j * ℓ)
    | 18 => BitVec.ofNat w (w - 1)
    | _ => 0
  else if a < 20 + hostLen then
    let idx := a - 20
    if idx = 0 then BitVec.ofNat w (ν - s_exp)
    else if idx = 1 then BitVec.ofNat w H
    else if idx = 2 then BitVec.ofNat w numEdges
    else if idx = 3 then BitVec.ofNat w B
    else if idx = 4 then BitVec.ofNat w u
    else if idx = 5 then BitVec.ofNat w t
    else if idx = 6 then BitVec.ofNat w ϱ
    else
      let e := (idx - 7) / 4
      let f := (idx - 7) % 4
      if he : e < numEdges then
        match f with
        | 0 => BitVec.ofNat w (src ⟨e, he⟩).1
        | 1 => BitVec.ofNat w (dst ⟨e, he⟩).1
        | 2 => BitVec.ofNat w (bitsToNat (shift ⟨e, he⟩))
        | _ => BitVec.ofNat w (width ⟨e, he⟩)
      else 0
  else if a < R_D then
    let off := a - (20 + hostLen)
    let v := off / 16
    let f := off % 16
    if hv : v < ℬ.numVerts then
      let vf : Fin ℬ.numVerts := ⟨v, hv⟩
      if f = 0 then BitVec.ofNat w (ℬ.deg vf)
      else if f < 7 then
        let r := (f - 1) / 2
        let isIdx := (f - 1) % 2
        if hr : r < ℬ.deg vf then
          match ℬ.wire vf ⟨r, hr⟩ with
          | Sum.inl e => if isIdx = 0 then 0 else BitVec.ofNat w e.1
          | Sum.inr x => if isIdx = 0 then BitVec.ofNat w 1 else BitVec.ofNat w x.1
        else 0
      else if f < 15 then
        BitVec.ofNat w (ℬ.table vf fun r => Nat.testBit (f - 7) r.1).val
      else 0
    else 0
  else 0

private lemma mkTapeD_zero {p w s_exp ν R H numEdges B u t ϱ ℓ j : ℕ} [Fact (Nat.Prime p)]
    (src dst : Fin numEdges → Fin H)
    (shift : Fin numEdges → (Fin (ν - s_exp) → Bool))
    (width : Fin numEdges → ℕ)
    (ℬ : TensorNet (ZMod p) (j * ℓ))
    (memBound a : ℕ) (ha : 20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts ≤ a) :
    mkTapeD (w := w) (s_exp := s_exp) (ν := ν) (R := R) (B := B) (u := u) (t := t) (ϱ := ϱ)
      src dst shift width ℬ memBound a = 0 := by
  unfold mkTapeD
  have h1 : ¬ a < 20 := by omega
  have h2 : ¬ a < 20 + (7 + 4 * numEdges) := by omega
  have h3 : ¬ a < 20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts := by omega
  simp [h1, h2, h3]

private lemma mkTapeD_hdr {p w s_exp ν R H numEdges B u t ϱ ℓ j : ℕ} [Fact (Nat.Prime p)]
    (src dst : Fin numEdges → Fin H)
    (shift : Fin numEdges → (Fin (ν - s_exp) → Bool))
    (width : Fin numEdges → ℕ)
    (ℬ : TensorNet (ZMod p) (j * ℓ))
    (memBound : ℕ) :
    let D := mkTapeD (w := w) (s_exp := s_exp) (ν := ν) (R := R) (B := B) (u := u) (t := t) (ϱ := ϱ)
      src dst shift width ℬ memBound
    let hostLen := 7 + 4 * numEdges
    let R_D := 20 + hostLen + 16 * ℬ.numVerts
    let N_pkt := ℓ / (10 * w)
    D 0 = BitVec.ofNat w R_D ∧ D 1 = BitVec.ofNat w memBound ∧ D 2 = BitVec.ofNat w 20 ∧
    D 3 = BitVec.ofNat w hostLen ∧ D 4 = BitVec.ofNat w s_exp ∧ D 5 = BitVec.ofNat w (2 ^ s_exp) ∧
    D 6 = BitVec.ofNat w (min R (2 ^ ν)) ∧ D 7 = BitVec.ofNat w w ∧ D 8 = BitVec.ofNat w ℓ ∧
    D 9 = BitVec.ofNat w N_pkt ∧ D 10 = BitVec.ofNat w j ∧ D 11 = BitVec.ofNat w p ∧
    D 12 = BitVec.ofNat w (Nat.clog 2 p) ∧ D 13 = BitVec.ofNat w ℬ.numVerts ∧
    D 14 = BitVec.ofNat w ℬ.numIntEdges ∧ D 15 = BitVec.ofNat w (20 + hostLen) ∧
    D 16 = BitVec.ofNat w (memBound + R_D) ∧ D 17 = BitVec.ofNat w (j * ℓ) ∧
    D 18 = BitVec.ofNat w (w - 1) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma mkTapeD_host {p w s_exp ν R H numEdges B u t ϱ ℓ j : ℕ} [Fact (Nat.Prime p)]
    (src dst : Fin numEdges → Fin H)
    (shift : Fin numEdges → (Fin (ν - s_exp) → Bool))
    (width : Fin numEdges → ℕ)
    (ℬ : TensorNet (ZMod p) (j * ℓ))
    (memBound : ℕ) :
    let D := mkTapeD (w := w) (s_exp := s_exp) (ν := ν) (R := R) (B := B) (u := u) (t := t) (ϱ := ϱ)
      src dst shift width ℬ memBound
    D (20 + 0) = BitVec.ofNat w (ν - s_exp) ∧
    D (20 + 1) = BitVec.ofNat w H ∧
    D (20 + 2) = BitVec.ofNat w numEdges ∧
    D (20 + 3) = BitVec.ofNat w B ∧
    D (20 + 4) = BitVec.ofNat w u ∧
    D (20 + 5) = BitVec.ofNat w t ∧
    D (20 + 6) = BitVec.ofNat w ϱ ∧
    (∀ e : Fin numEdges,
      D (20 + (7 + 4 * e.1 + 0)) = BitVec.ofNat w (src e).1 ∧
      D (20 + (7 + 4 * e.1 + 1)) = BitVec.ofNat w (dst e).1 ∧
      D (20 + (7 + 4 * e.1 + 2)) = BitVec.ofNat w (bitsToNat (shift e)) ∧
      D (20 + (7 + 4 * e.1 + 3)) = BitVec.ofNat w (width e)) := by
  dsimp only
  refine ⟨by unfold mkTapeD; rw [if_neg (by omega), if_pos (by omega)]; simp,
    by unfold mkTapeD; rw [if_neg (by omega), if_pos (by omega)]; simp,
    by unfold mkTapeD; rw [if_neg (by omega), if_pos (by omega)]; simp,
    by unfold mkTapeD; rw [if_neg (by omega), if_pos (by omega)]; simp,
    by unfold mkTapeD; rw [if_neg (by omega), if_pos (by omega)]; simp,
    by unfold mkTapeD; rw [if_neg (by omega), if_pos (by omega)]; simp,
    by unfold mkTapeD; rw [if_neg (by omega), if_pos (by omega)]; simp,
    fun e => ?_⟩
  have he := e.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold mkTapeD
    rw [if_neg (by omega), if_pos (by omega)]
    have hsub : 20 + (7 + 4 * e.1 + 0) - 20 = 7 + 4 * e.1 := by omega
    rw [hsub]
    simp only [show 7 + 4 * e.1 ≠ 0 by omega, show 7 + 4 * e.1 ≠ 1 by omega, show 7 + 4 * e.1 ≠ 2 by omega,
      show 7 + 4 * e.1 ≠ 3 by omega, show 7 + 4 * e.1 ≠ 4 by omega, show 7 + 4 * e.1 ≠ 5 by omega,
      show 7 + 4 * e.1 ≠ 6 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.mul_div_right _ (by omega : 0 < 4), Nat.mul_mod_right, dif_pos he]
  · unfold mkTapeD
    rw [if_neg (by omega), if_pos (by omega)]
    have hsub : 20 + (7 + 4 * e.1 + 1) - 20 = 7 + (4 * e.1 + 1) := by omega
    rw [hsub]
    simp only [show 7 + (4 * e.1 + 1) ≠ 0 by omega, show 7 + (4 * e.1 + 1) ≠ 1 by omega, show 7 + (4 * e.1 + 1) ≠ 2 by omega,
      show 7 + (4 * e.1 + 1) ≠ 3 by omega, show 7 + (4 * e.1 + 1) ≠ 4 by omega, show 7 + (4 * e.1 + 1) ≠ 5 by omega,
      show 7 + (4 * e.1 + 1) ≠ 6 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.mul_add_div (by omega : 0 < 4), Nat.mul_add_mod]
    simp [he]
  · unfold mkTapeD
    rw [if_neg (by omega), if_pos (by omega)]
    have hsub : 20 + (7 + 4 * e.1 + 2) - 20 = 7 + (4 * e.1 + 2) := by omega
    rw [hsub]
    simp only [show 7 + (4 * e.1 + 2) ≠ 0 by omega, show 7 + (4 * e.1 + 2) ≠ 1 by omega, show 7 + (4 * e.1 + 2) ≠ 2 by omega,
      show 7 + (4 * e.1 + 2) ≠ 3 by omega, show 7 + (4 * e.1 + 2) ≠ 4 by omega, show 7 + (4 * e.1 + 2) ≠ 5 by omega,
      show 7 + (4 * e.1 + 2) ≠ 6 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.mul_add_div (by omega : 0 < 4), Nat.mul_add_mod]
    simp [he]
  · unfold mkTapeD
    rw [if_neg (by omega), if_pos (by omega)]
    have hsub : 20 + (7 + 4 * e.1 + 3) - 20 = 7 + (4 * e.1 + 3) := by omega
    rw [hsub]
    simp only [show 7 + (4 * e.1 + 3) ≠ 0 by omega, show 7 + (4 * e.1 + 3) ≠ 1 by omega, show 7 + (4 * e.1 + 3) ≠ 2 by omega,
      show 7 + (4 * e.1 + 3) ≠ 3 by omega, show 7 + (4 * e.1 + 3) ≠ 4 by omega, show 7 + (4 * e.1 + 3) ≠ 5 by omega,
      show 7 + (4 * e.1 + 3) ≠ 6 by omega, ↓reduceIte, Nat.add_sub_cancel_left,
      Nat.mul_add_div (by omega : 0 < 4), Nat.mul_add_mod]
    simp [he]

private lemma mkTapeD_netEncoded {p w s_exp ν R H numEdges B u t ϱ ℓ j : ℕ} [Fact (Nat.Prime p)]
    (src dst : Fin numEdges → Fin H)
    (shift : Fin numEdges → (Fin (ν - s_exp) → Bool))
    (width : Fin numEdges → ℕ)
    (ℬ : TensorNet (ZMod p) (j * ℓ)) (hTri : ℬ.isTrivalent)
    (memBound : ℕ) (mem : ℕ → BitVec w)
    (hAgree : ∀ a, a < 20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts →
      mem (memBound + a) =
        mkTapeD (w := w) (s_exp := s_exp) (ν := ν) (R := R) (B := B) (u := u) (t := t) (ϱ := ϱ)
          src dst shift width ℬ memBound a) :
    ∀ v : Fin ℬ.numVerts,
      let vp := memBound + (20 + (7 + 4 * numEdges)) + 16 * v.1
      mem vp = BitVec.ofNat w (ℬ.deg v) ∧
      (∀ r : Fin (ℬ.deg v),
        match ℬ.wire v r with
        | Sum.inl e =>
          mem (vp + 1 + 2 * r.1) = 0 ∧ mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w e.1
        | Sum.inr x =>
          mem (vp + 1 + 2 * r.1) = BitVec.ofNat w 1 ∧
          mem (vp + 1 + 2 * r.1 + 1) = BitVec.ofNat w x.1) ∧
      (∀ m : Fin 8,
        mem (vp + 7 + m.1) = BitVec.ofNat w (ℬ.table v fun r => Nat.testBit m.1 r.1).val) := by
  dsimp only
  let hostLen := 7 + 4 * numEdges
  let B_ptr := 20 + hostLen
  intro v
  have hv := v.2
  have hdeg : ℬ.deg v ≤ 3 := hTri v
  refine ⟨?_, ?_, ?_⟩
  · have hEq : memBound + B_ptr + 16 * v.1 = memBound + (B_ptr + 16 * v.1) := by omega
    rw [hEq, hAgree (B_ptr + 16 * v.1) (by dsimp only [B_ptr, hostLen]; omega)]
    unfold mkTapeD
    rw [if_neg (by dsimp only [B_ptr, hostLen]; omega), if_neg (by dsimp only [B_ptr, hostLen]; omega),
        if_pos (by dsimp only [B_ptr, hostLen]; omega)]
    simp only [show B_ptr + 16 * v.1 - (20 + (7 + 4 * numEdges)) = 16 * v.1 by dsimp only [B_ptr, hostLen]; omega,
      Nat.mul_div_right _ (by omega : 0 < 16), Nat.mul_mod_right, dif_pos hv, ↓reduceIte]
  · intro r
    have hr := r.2
    have hr3 : r.1 < 3 := by omega
    have h1 : mem (memBound + B_ptr + 16 * v.1 + 1 + 2 * r.1) =
        match ℬ.wire v r with | Sum.inl _ => 0 | Sum.inr _ => BitVec.ofNat w 1 := by
      have hEq : memBound + B_ptr + 16 * v.1 + 1 + 2 * r.1 = memBound + (B_ptr + (16 * v.1 + (1 + 2 * r.1))) := by omega
      rw [hEq, hAgree _ (by dsimp only [B_ptr, hostLen]; omega)]
      unfold mkTapeD
      rw [if_neg (by dsimp only [B_ptr, hostLen]; omega), if_neg (by dsimp only [B_ptr, hostLen]; omega),
          if_pos (by dsimp only [B_ptr, hostLen]; omega)]
      dsimp only
      have hsub : B_ptr + (16 * v.1 + (1 + 2 * r.1)) - (20 + (7 + 4 * numEdges)) = 16 * v.1 + (1 + 2 * r.1) := by
        dsimp only [B_ptr, hostLen]; omega
      rw [hsub, Nat.mul_add_div (by omega : 0 < 16), Nat.mul_add_mod]
      have hdiv0 : (1 + 2 * r.1) / 16 = 0 := Nat.div_eq_of_lt (by omega)
      have hmod0 : (1 + 2 * r.1) % 16 = 1 + 2 * r.1 := Nat.mod_eq_of_lt (by omega)
      rw [hdiv0, add_zero, hmod0, dif_pos hv, if_neg (by omega), if_pos (by omega)]
      have hsub2 : 1 + 2 * r.1 - 1 = 2 * r.1 := by omega
      rw [hsub2, Nat.mul_div_right _ (by omega : 0 < 2), Nat.mul_mod_right, dif_pos hr]
      cases ℬ.wire v r <;> simp
    have h2 : mem (memBound + B_ptr + 16 * v.1 + 1 + 2 * r.1 + 1) =
        match ℬ.wire v r with | Sum.inl e => BitVec.ofNat w e.1 | Sum.inr x => BitVec.ofNat w x.1 := by
      have hEq : memBound + B_ptr + 16 * v.1 + 1 + 2 * r.1 + 1 = memBound + (B_ptr + (16 * v.1 + (2 + 2 * r.1))) := by omega
      rw [hEq, hAgree _ (by dsimp only [B_ptr, hostLen]; omega)]
      unfold mkTapeD
      rw [if_neg (by dsimp only [B_ptr, hostLen]; omega), if_neg (by dsimp only [B_ptr, hostLen]; omega),
          if_pos (by dsimp only [B_ptr, hostLen]; omega)]
      dsimp only
      have hsub : B_ptr + (16 * v.1 + (2 + 2 * r.1)) - (20 + (7 + 4 * numEdges)) = 16 * v.1 + (2 + 2 * r.1) := by
        dsimp only [B_ptr, hostLen]; omega
      rw [hsub, Nat.mul_add_div (by omega : 0 < 16), Nat.mul_add_mod]
      have hdiv0 : (2 + 2 * r.1) / 16 = 0 := Nat.div_eq_of_lt (by omega)
      have hmod0 : (2 + 2 * r.1) % 16 = 2 + 2 * r.1 := Nat.mod_eq_of_lt (by omega)
      rw [hdiv0, add_zero, hmod0, dif_pos hv, if_neg (by omega), if_pos (by omega)]
      have hsub2 : 2 + 2 * r.1 - 1 = 2 * r.1 + 1 := by omega
      rw [hsub2, Nat.mul_add_div (by omega : 0 < 2), Nat.mul_add_mod]
      simp only [show (1 : ℕ) / 2 = 0 by decide, add_zero, show (1 : ℕ) % 2 = 1 by decide, dif_pos hr]
      cases ℬ.wire v r <;> simp
    cases hwv : ℬ.wire v r <;> rw [hwv] at h1 h2 <;> exact ⟨h1, h2⟩
  · intro m
    have hm := m.2
    have hEq : memBound + B_ptr + 16 * v.1 + 7 + m.1 = memBound + (B_ptr + (16 * v.1 + (7 + m.1))) := by omega
    rw [hEq, hAgree _ (by dsimp only [B_ptr, hostLen]; omega)]
    unfold mkTapeD
    rw [if_neg (by dsimp only [B_ptr, hostLen]; omega), if_neg (by dsimp only [B_ptr, hostLen]; omega),
        if_pos (by dsimp only [B_ptr, hostLen]; omega)]
    dsimp only
    have hsub : B_ptr + (16 * v.1 + (7 + m.1)) - (20 + (7 + 4 * numEdges)) = 16 * v.1 + (7 + m.1) := by
      dsimp only [B_ptr, hostLen]; omega
    rw [hsub, Nat.mul_add_div (by omega : 0 < 16), Nat.mul_add_mod]
    have hdiv0 : (7 + m.1) / 16 = 0 := Nat.div_eq_of_lt (by omega)
    have hmod0 : (7 + m.1) % 16 = 7 + m.1 := Nat.mod_eq_of_lt (by omega)
    rw [hdiv0, add_zero, hmod0, dif_pos hv, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]

private lemma list_flatten_ofFn_length {α : Type*} {n : ℕ} (f : Fin n → List α) :
    (List.ofFn f).flatten.length = ∑ i : Fin n, (f i).length := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.flatten_cons, List.length_append, Fin.sum_univ_succ, ih]

private def sliceOf {α : Type*} {nC : ℕ} (pktsOf : Fin nC → List α) (start len : ℕ) : List α :=
  if h : start + len ≤ nC then (List.ofFn fun r : Fin len => pktsOf ⟨start + r.1, by omega⟩).flatten else []

private lemma sliceOf_zero {α : Type*} {nC : ℕ} (pktsOf : Fin nC → List α) (start : ℕ) :
    sliceOf pktsOf start 0 = [] := by
  unfold sliceOf; split_ifs <;> simp

private lemma sliceOf_succ {α : Type*} {nC : ℕ} (pktsOf : Fin nC → List α)
    (start len : ℕ) (h : start + len + 1 ≤ nC) :
    sliceOf pktsOf start (len + 1) = sliceOf pktsOf start len ++ pktsOf ⟨start + len, by omega⟩ := by
  unfold sliceOf
  rw [dif_pos (by omega), dif_pos (by omega), List.ofFn_succ_last, List.flatten_concat]
  rfl

private lemma prod_split_last {R : Type*} [CommMonoid R] {n : ℕ} (f : Fin n → R)
    (start len : ℕ) (h : start + len + 1 ≤ n) :
    (∏ r : Fin (len + 1), f ⟨start + r.1, by omega⟩) =
      (∏ r : Fin len, f ⟨start + r.1, by omega⟩) * f ⟨start + len, by omega⟩ := by
  rw [Fin.prod_univ_castSucc]; rfl

private lemma batchMem_append {w ℓ N_pkt j nC SBase batchBufBase : ℕ} (hw : 1 ≤ w)
    (hSBaseLe : SBase + 32 ≤ batchBufBase)
    (hNpktMul : N_pkt * (10 * w) ≤ ℓ)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w))
    (hPkts9 : ∀ c pkt, pkt ∈ pktsOf c → pkt ⟨9, by omega⟩ = 0)
    (c : Fin nC) (slot curPkts : ℕ) (hslot : slot < j)
    (hFit : curPkts + (pktsOf c).length ≤ N_pkt)
    (slotStart slotLen : Fin j → ℕ)
    (_hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ c.1)
    (hCurStart : slotStart ⟨slot, hslot⟩ + slotLen ⟨slot, hslot⟩ = c.1)
    (hCurLen : (sliceOf pktsOf (slotStart ⟨slot, hslot⟩) (slotLen ⟨slot, hslot⟩)).length = curPkts)
    (m m' : ℕ → BitVec w)
    (hmBatch : ∀ (r : Fin j) (i : Fin ℓ),
      m (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) hw (sliceOf pktsOf (slotStart r) (slotLen r)) i
        then BitVec.ofNat w 1 else 0)
    (hmEq : ∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
      m' a = emitListMem (batchBufBase + slot * ℓ + curPkts * (10 * w)) (pktsOf c) m a) :
    let slotLen' := Function.update slotLen ⟨slot, hslot⟩ (slotLen ⟨slot, hslot⟩ + 1)
    ∀ (r : Fin j) (i : Fin ℓ),
      m' (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) hw (sliceOf pktsOf (slotStart r) (slotLen' r)) i
        then BitVec.ofNat w 1 else 0 := by
  dsimp only
  have hSlice9 : ∀ start len pkt, pkt ∈ sliceOf pktsOf start len → pkt ⟨9, by omega⟩ = 0 := by
    intro start len pkt hpkt
    unfold sliceOf at hpkt
    split_ifs at hpkt with h
    · simp only [List.mem_flatten, List.mem_ofFn] at hpkt
      rcases hpkt with ⟨l, ⟨r, rfl⟩, hm⟩; exact hPkts9 _ _ hm
    · simp at hpkt
  have hFitBits : (curPkts + (pktsOf c).length) * (10 * w) ≤ ℓ :=
    le_trans (Nat.mul_le_mul_right _ hFit) hNpktMul
  intro r i
  have hnt : ¬ isCellTemp SBase (batchBufBase + r.1 * ℓ + i.1) := by simp [isCellTemp]; omega
  rw [hmEq _ (by omega) (by omega) (by omega) hnt]
  by_cases hr : r = ⟨slot, hslot⟩
  · subst hr
    simp only [Function.update_self]
    have hNew := sliceOf_succ pktsOf (slotStart ⟨slot, hslot⟩) (slotLen ⟨slot, hslot⟩) (by have := c.2; omega)
    have hCurEq : (⟨slotStart ⟨slot, hslot⟩ + slotLen ⟨slot, hslot⟩, by have := c.2; omega⟩ : Fin nC) = c := Fin.ext hCurStart
    rw [hCurEq] at hNew
    rw [hNew, ← emitListMem_eq_packList hw _ (by rw [List.length_append, hCurLen]; exact hFit)
      (fun pkt hp => by
        simp only [List.mem_append] at hp
        rcases hp with h1 | h2
        · exact hSlice9 _ _ _ h1
        · exact hPkts9 _ _ h2)
      (fun _ => 0) (fun _ => rfl)]
    rw [← emitListMem_append hw]
    simp only [hCurLen]
    refine emitListMem_congr ?_
    rw [hmBatch ⟨slot, hslot⟩ i, emitListMem_eq_packList (N_pkt := N_pkt) hw _ (by rw [hCurLen]; omega)
      (hSlice9 _ _) (fun _ => 0) (fun _ => rfl)]
  · simp only [Function.update_of_ne hr]
    have hne : r.1 ≠ slot := fun h => hr (Fin.ext h)
    have hout : ¬ (batchBufBase + slot * ℓ + curPkts * (10 * w) ≤ batchBufBase + r.1 * ℓ + i.1 ∧
        batchBufBase + r.1 * ℓ + i.1 < batchBufBase + slot * ℓ + curPkts * (10 * w) + (pktsOf c).length * (10 * w)) := by
      have hi := i.2
      have h2 : curPkts * (10 * w) + (pktsOf c).length * (10 * w) = (curPkts + (pktsOf c).length) * (10 * w) := by ring
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (r.1 + 1) * ℓ ≤ slot * ℓ := Nat.mul_le_mul_right ℓ hlt
        have : (r.1 + 1) * ℓ = r.1 * ℓ + ℓ := by ring
        omega
      · have : (slot + 1) * ℓ ≤ r.1 * ℓ := Nat.mul_le_mul_right ℓ hgt
        have : (slot + 1) * ℓ = slot * ℓ + ℓ := by ring
        omega
    rw [emitListMem_outside hout]
    exact hmBatch r i


/-! ## Section 3: Modular Phase 4 Step Lemmas & Backwards Induction -/

private lemma memPres_update_19 {w : ℕ} {SBase batchBufBase : ℕ} {mem0 m : ℕ → BitVec w}
    (hmP : memPres SBase batchBufBase mem0 m) (v : BitVec w) :
    memPres SBase batchBufBase mem0 (Function.update m (SBase + 19) v) := fun a ha hnot => by
  rw [Function.update_of_ne (by omega)]; exact hmP a ha hnot

private lemma memPres_of_headSize {w : ℕ} {SBase batchBufBase : ℕ} {mem0 m m' : ℕ → BitVec w}
    (hmP : memPres SBase batchBufBase mem0 m)
    (heq : ∀ a, a ≠ SBase + 14 → a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = m a) :
    memPres SBase batchBufBase mem0 m' := fun a ha hnot => by
  rw [heq a (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hmP a ha hnot

private lemma headSize_keep {w : ℕ} {SBase : ℕ} {m m' : ℕ → BitVec w}
    (heq : ∀ a, a ≠ SBase + 14 → a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = m a)
    {a : ℕ} (ha : a ≤ SBase + 13 ∨ SBase + 21 ≤ a) : m' a = m a :=
  heq a (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma emit_keep_below {w : ℕ} {SBase bitPos : ℕ} (batchBufBase : ℕ) {L : List (Fin 10 → BitVec w)}
    {m m' : ℕ → BitVec w}
    (heq : ∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
      m' a = emitListMem bitPos L m a)
    (hbp : batchBufBase ≤ bitPos)
    {a : ℕ} (ha : a < batchBufBase) (hnot : a ≤ SBase + 9 ∨ a = SBase + 11 ∨ SBase + 32 ≤ a) : m' a = m a := by
  have hnt : ¬ isCellTemp SBase a := by simp [isCellTemp]; omega
  rw [heq a (by omega) (by omega) (by omega) hnt, emitListMem_outside (by omega)]

private lemma memPres_of_emit {w : ℕ} {SBase batchBufBase bitPos : ℕ} {L : List (Fin 10 → BitVec w)}
    {mem0 m m' : ℕ → BitVec w}
    (hmP : memPres SBase batchBufBase mem0 m)
    (heq : ∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
      m' a = emitListMem bitPos L m a)
    (hbp : batchBufBase ≤ bitPos) :
    memPres SBase batchBufBase mem0 m' := fun a ha hnot => by
  rw [emit_keep_below batchBufBase heq hbp ha (by omega)]; exact hmP a ha hnot

private lemma memPres_of_four {w : ℕ} {SBase batchBufBase : ℕ} {mem0 m : ℕ → BitVec w}
    (hmP : memPres SBase batchBufBase mem0 m) (v9 v10 v11 v12 : BitVec w) :
    memPres SBase batchBufBase mem0 (fun a =>
      if a = SBase + 9 then v9
      else if a = SBase + 10 then v10
      else if a = SBase + 11 then v11
      else if a = SBase + 12 then v12
      else m a) := fun a ha hnot => by
  dsimp only
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact hmP a ha hnot

private lemma prod_fin_eq {R : Type*} [CommMonoid R] {nC a b : ℕ} (f : Fin nC → R)
    {s₁ s₂ : ℕ} (h1 : s₁ + a ≤ nC) (h2 : s₂ + b ≤ nC) (hs : s₁ = s₂) (hl : a = b) :
    (∏ k : Fin a, f ⟨s₁ + k.1, by omega⟩) = ∏ k : Fin b, f ⟨s₂ + k.1, by omega⟩ := by
  subst hs; subst hl; rfl

private lemma prod_slot_succ {R : Type*} [CommMonoid R] {j nC : ℕ} (valOf : Fin nC → R)
    (slotStart slotLen : Fin j → ℕ) (s : Fin j) (c : Fin nC)
    (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ c.1)
    (hCurStart : slotStart s + slotLen s = c.1) :
    let slotLen' := Function.update slotLen s (slotLen s + 1)
    ∀ (hBndS' : ∀ r : Fin j, slotStart r + slotLen' r ≤ c.1 + 1),
    (∏ r : Fin j, ∏ k : Fin (slotLen' r), valOf ⟨slotStart r + k.1, by have := hBndS' r; have := c.2; omega⟩) =
      (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; have := c.2; omega⟩) * valOf c := by
  intro slotLen' hBndS'
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hRest : (∏ r ∈ Finset.univ.erase s, ∏ k : Fin (slotLen' r), valOf ⟨slotStart r + k.1, by have := hBndS' r; have := c.2; omega⟩) =
      ∏ r ∈ Finset.univ.erase s, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; have := c.2; omega⟩ := by
    refine Finset.prod_congr rfl fun r hr =>
      prod_fin_eq valOf (by have := hBndS' r; have := c.2; omega) (by have := hBndS r; have := c.2; omega)
        rfl (Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _)
  have hSelf : (∏ k : Fin (slotLen' s), valOf ⟨slotStart s + k.1, by have := hBndS' s; have := c.2; omega⟩) =
      (∏ k : Fin (slotLen s), valOf ⟨slotStart s + k.1, by have := hBndS s; have := c.2; omega⟩) * valOf c := by
    have hUp : slotLen' s = slotLen s + 1 := Function.update_self s _ slotLen
    rw [prod_fin_eq (b := slotLen s + 1) valOf (by have := hBndS' s; have := c.2; omega) (by have := c.2; omega) rfl hUp,
        prod_split_last valOf (slotStart s) (slotLen s) (by have := c.2; omega)]
    congr 1; congr 1; exact Fin.ext hCurStart
  rw [hRest, hSelf, mul_right_comm]

private lemma prod_slot_next {R : Type*} [CommMonoid R] {j nC : ℕ} (valOf : Fin nC → R)
    (slotStart slotLen : Fin j → ℕ) (s : Fin j) (c : Fin nC)
    (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ c.1) (hLen0 : slotLen s = 0) :
    let slotStart1 := Function.update slotStart s c.1
    let slotLen' := Function.update slotLen s (slotLen s + 1)
    ∀ (hBndS' : ∀ r : Fin j, slotStart1 r + slotLen' r ≤ c.1 + 1),
    (∏ r : Fin j, ∏ k : Fin (slotLen' r), valOf ⟨slotStart1 r + k.1, by have := hBndS' r; have := c.2; omega⟩) =
      (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; have := c.2; omega⟩) * valOf c := by
  intro slotStart1 slotLen' hBndS'
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s)]
  have hRest : (∏ r ∈ Finset.univ.erase s, ∏ k : Fin (slotLen' r), valOf ⟨slotStart1 r + k.1, by have := hBndS' r; have := c.2; omega⟩) =
      ∏ r ∈ Finset.univ.erase s, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; have := c.2; omega⟩ := by
    refine Finset.prod_congr rfl fun r hr => by
      have hne := (Finset.mem_erase.mp hr).1
      exact prod_fin_eq valOf (by have := hBndS' r; have := c.2; omega) (by have := hBndS r; have := c.2; omega)
        (Function.update_of_ne hne _ _) (Function.update_of_ne hne _ _)
  have hSelfOld : (∏ k : Fin (slotLen s), valOf ⟨slotStart s + k.1, by have := hBndS s; have := c.2; omega⟩) = 1 := by
    rw [prod_fin_eq (b := 0) valOf (by have := hBndS s; have := c.2; omega) (by have := hBndS s; have := c.2; omega) rfl hLen0]; simp
  have hSelfNew : (∏ k : Fin (slotLen' s), valOf ⟨slotStart1 s + k.1, by have := hBndS' s; have := c.2; omega⟩) = valOf c := by
    have hUpS : slotStart1 s = c.1 := Function.update_self s _ slotStart
    have hUpL : slotLen' s = 1 := by simp [slotLen', hLen0]
    rw [prod_fin_eq (b := 1) (s₂ := c.1) valOf (by have := hBndS' s; have := c.2; omega) (by have := c.2; omega) hUpS hUpL]
    simp
  rw [hRest, hSelfOld, hSelfNew, one_mul, mul_comm]

private lemma prod_slot_single {R : Type*} [CommMonoid R] {j nC : ℕ} (hj : 0 < j) (valOf : Fin nC → R) (c : Fin nC) :
    let slotLen' := Function.update (fun _ : Fin j => 0) ⟨0, hj⟩ 1
    ∀ (hBndS' : ∀ r : Fin j, c.1 + slotLen' r ≤ c.1 + 1),
    (∏ r : Fin j, ∏ k : Fin (slotLen' r), valOf ⟨c.1 + k.1, by have := hBndS' r; have := c.2; omega⟩) = valOf c := by
  intro slotLen' hBndS'
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ⟨0, hj⟩)]
  have hRest : (∏ r ∈ Finset.univ.erase ⟨0, hj⟩, ∏ k : Fin (slotLen' r), valOf ⟨c.1 + k.1, by have := hBndS' r; have := c.2; omega⟩) = 1 := by
    refine Finset.prod_eq_one fun r hr => ?_
    rw [prod_fin_eq valOf (by have := hBndS' r; have := c.2; omega) (by have := c.2; omega) rfl
      (Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _)]; simp
  have hSelf : (∏ k : Fin (slotLen' ⟨0, hj⟩), valOf ⟨c.1 + k.1, by have := hBndS' ⟨0, hj⟩; have := c.2; omega⟩) = valOf c := by
    rw [prod_fin_eq valOf (by have := hBndS' ⟨0, hj⟩; have := c.2; omega) (by have := c.2; omega) rfl
      (Function.update_self _ _ _)]; simp
  rw [hRest, hSelf, mul_one]

private lemma phase4_zero_case
    (p : ℕ) [Fact (Nat.Prime p)]
    {w ℓ j N_pkt nC SBase batchBufBase pc4 pc5 pc6 p5Core tailCost : ℕ}
    (hw : 4 ≤ w) (hSBaseLe : SBase + 32 ≤ batchBufBase)
    (hTailMin : 21 + (6 * Nat.clog 2 p + 15) ≤ tailCost)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w)) (valOf : Fin nC → ZMod p)
    (hEmptySliceOne : ∀ (start len : ℕ) (hlen : start + len ≤ nC),
      sliceOf pktsOf start len = [] → (∏ k : Fin len, valOf ⟨start + k.1, by omega⟩) = 1)
    (hHeadEmpty : ∀ (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 13) = BitVec.ofNat w nC → m (SBase + 9) = BitVec.ofNat w 0 → m (SBase + 10) = BitVec.ofNat w 0 →
      ∃ k r', k ≤ 19 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc6, regs := r', mem := m, halted := false, accepted := accFlag })
    (hHeadFlush : ∀ (slot curPkts : ℕ) (hPos : 0 < slot + curPkts) (hSl : slot < j) (hCp : curPkts ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 13) = BitVec.ofNat w nC → m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts →
      ∃ k r', k ≤ 21 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc5, regs := r', mem := Function.update m (SBase + 19) (BitVec.ofNat w 1), halted := false, accepted := accFlag })
    (hP6 : ∀ (acc : ℕ) (_hAcc : acc < p) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m → m (SBase + 8) = BitVec.ofNat w acc →
      ∀ (fuel : ℕ), 6 * Nat.clog 2 p + 15 ≤ fuel →
        haltsWithin Sim fuel { pc := pc6, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
        evalCount p Sim fuel { pc := pc6, regs := regs, mem := m, halted := false, accepted := accFlag } = (acc : ZMod p))
    (hP5Final : ∀ (acc : ℕ) (_hAcc : acc < p) (slotStart slotLen : Fin j → ℕ)
      (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ nC)
      (_hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 8) = BitVec.ofNat w acc → m (SBase + 19) = BitVec.ofNat w 1 →
      (∀ (r : Fin j) (i : Fin ℓ),
        m (batchBufBase + r.1 * ℓ + i.1) =
          if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen r)) i
          then BitVec.ofNat w 1 else 0) →
      ∀ (fuel : ℕ), p5Core + (6 * Nat.clog 2 p + 15) ≤ fuel →
        haltsWithin Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
        evalCount p Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } =
          (acc : ZMod p) * ∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; omega⟩)
    (c slot curPkts acc : ℕ) (hce : c = nC) (hslot : slot < j) (hCurLe : curPkts ≤ N_pkt) (hAcc : acc < p)
    (slotStart slotLen : Fin j → ℕ) (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ c)
    (hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
    (hCurLen : (sliceOf pktsOf (slotStart ⟨slot, hslot⟩) (slotLen ⟨slot, hslot⟩)).length = curPkts)
    (hEmptyAfter : ∀ r : Fin j, slot < r.1 → slotLen r = 0)
    (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w)
    (hr7 : regs 7 = BitVec.ofNat w SBase) (hmP : memPres SBase batchBufBase mem0 m)
    (hm8 : m (SBase + 8) = BitVec.ofNat w acc) (hm9 : m (SBase + 9) = BitVec.ofNat w slot)
    (hm10 : m (SBase + 10) = BitVec.ofNat w curPkts) (hm13 : m (SBase + 13) = BitVec.ofNat w c)
    (hmBatch : ∀ (r : Fin j) (i : Fin ℓ),
      m (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen r)) i
        then BitVec.ofNat w 1 else 0)
    (fuel : ℕ) (hfuel : (p5Core + 16) + tailCost ≤ fuel) :
    let st4 : RAMState w := { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
    haltsWithin Sim fuel st4 ∧
    evalCount p Sim fuel st4 =
      (acc : ZMod p) * (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; omega⟩) := by
  dsimp only
  by_cases hEmp : slot + curPkts = 0
  · have hs0 : slot = 0 := by omega
    have hp0 : curPkts = 0 := by omega
    obtain ⟨kH, r1, hkH, hr1_7, dHead⟩ := hHeadEmpty regs m hr7 hmP (by rw [hm13, hce]) (by rw [hm9, hs0]) (by rw [hm10, hp0])
    have hP6' := hP6 acc hAcc r1 m hr1_7 hmP hm8 (fuel - kH) (by omega)
    have hProd1 : (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; omega⟩) = 1 := by
      refine Finset.prod_eq_one fun r _ => ?_
      by_cases hr0 : r.1 = 0
      · have hrEq : r = ⟨slot, hslot⟩ := Fin.ext (by dsimp; omega)
        rw [hrEq]
        exact hEmptySliceOne _ _ (by have := hBndS ⟨slot, hslot⟩; omega)
          (List.eq_nil_of_length_eq_zero (by rw [hCurLen, hp0]))
      · have h0 := hEmptyAfter r (by omega)
        rw [prod_fin_eq valOf (by have := hBndS r; omega) (by have := hBndS r; omega) rfl h0]; simp
    refine ⟨detExec_haltsWithin dHead (by omega) hP6'.1, ?_⟩
    rw [detExec_evalCount_eq p dHead (by omega), hP6'.2, hProd1, mul_one]
  · obtain ⟨kH, r1, hkH, hr1_7, dHead⟩ := hHeadFlush slot curPkts (by omega) hslot hCurLe regs m hr7 hmP (by rw [hm13, hce]) hm9 hm10
    have hP5 := hP5Final acc hAcc slotStart slotLen (fun r => by have := hBndS r; omega) hLenS r1
      (Function.update m (SBase + 19) (BitVec.ofNat w 1))
      hr1_7 (memPres_update_19 hmP _) (by rw [Function.update_of_ne (by omega)]; exact hm8) (by simp)
      (fun r i => by rw [Function.update_of_ne (by omega)]; exact hmBatch r i)
      (fuel - kH) (by omega)
    refine ⟨detExec_haltsWithin dHead (by omega) hP5.1, ?_⟩
    rw [detExec_evalCount_eq p dHead (by omega), hP5.2]

private lemma phase4_succ_fit
    (p : ℕ) [Fact (Nat.Prime p)]
    {w ℓ j N_pkt nC SBase batchBufBase pc4 : ℕ}
    (hw : 4 ≤ w) (hSBaseLe : SBase + 32 ≤ batchBufBase) (hNpktMul : N_pkt * (10 * w) ≤ ℓ)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w)) (nTOf : Fin nC → ℕ) (valOf : Fin nC → ZMod p)
    (hPkts9 : ∀ c pkt, pkt ∈ pktsOf c → pkt ⟨9, by omega⟩ = 0)
    (hBinFit : ∀ (curPkts sz_c : ℕ) (hFit : curPkts + sz_c ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 10) = BitVec.ofNat w curPkts → m (SBase + 15) = BitVec.ofNat w sz_c →
      ∃ k r', k ≤ 15 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4 + 272, regs := r', mem := m, halted := false, accepted := accFlag })
    (hEmit : ∀ (c : Fin nC) (slot curPkts : ℕ) (_hslot : slot < j)
      (_hFit : curPkts + (pktsOf c).length ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 10) = BitVec.ofNat w curPkts →
      m (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)) →
      m (SBase + 13) = BitVec.ofNat w c.1 →
      m (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat →
      ∃ k r' m',
        k ≤ (150 * w + 85) * (pktsOf c).length + 80 * nTOf c + 150 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 10) = BitVec.ofNat w (curPkts + (pktsOf c).length) ∧
        m' (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + (curPkts + (pktsOf c).length) * (10 * w)) ∧
        m' (SBase + 13) = BitVec.ofNat w (c.1 + 1) ∧
        (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
          m' a = emitListMem (batchBufBase + slot * ℓ + curPkts * (10 * w)) (pktsOf c) m a) ∧
        DetExec Sim k { pc := pc4 + 272, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4, regs := r', mem := m', halted := false, accepted := accFlag })
    (cf : Fin nC) (slot curPkts acc kHS fuel : ℕ) (hslot : slot < j)
    (hFit : curPkts + (pktsOf cf).length ≤ N_pkt)
    (slotStart slotLen : Fin j → ℕ)
    (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ cf.1)
    (hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
    (hCurStart : slotStart ⟨slot, hslot⟩ + slotLen ⟨slot, hslot⟩ = cf.1)
    (hCurLen : (sliceOf pktsOf (slotStart ⟨slot, hslot⟩) (slotLen ⟨slot, hslot⟩)).length = curPkts)
    (hEmptyAfter : ∀ r : Fin j, slot < r.1 → slotLen r = 0)
    (regs r2 : Fin 8 → BitVec w) (m m2 : ℕ → BitVec w)
    (hr2_7 : r2 7 = BitVec.ofNat w SBase) (hm2P : memPres SBase batchBufBase mem0 m2)
    (hm2_8 : m2 (SBase + 8) = BitVec.ofNat w acc) (hm2_9 : m2 (SBase + 9) = BitVec.ofNat w slot)
    (hm2_10 : m2 (SBase + 10) = BitVec.ofNat w curPkts)
    (hm2_11 : m2 (SBase + 11) = BitVec.ofNat w (batchBufBase + slot * ℓ))
    (hm2_12 : m2 (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)))
    (hm2_13 : m2 (SBase + 13) = BitVec.ofNat w cf.1)
    (hm2_14 : m2 (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + cf.1)).toNat)
    (hm2_15 : m2 (SBase + 15) = BitVec.ofNat w (pktsOf cf).length)
    (hm2Batch : ∀ (r : Fin j) (i : Fin ℓ),
      m2 (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen r)) i
        then BitVec.ofNat w 1 else 0)
    (dHS : DetExec Sim kHS { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
      { pc := pc4 + 200, regs := r2, mem := m2, halted := false, accepted := accFlag })
    (hkHS : kHS ≤ 60 * (pktsOf cf).length + 60 * nTOf cf + 85)
    (tailProd : ZMod p) (remNeed : ℕ)
    (hFuel : (150 * w + 145) * (pktsOf cf).length + 140 * nTOf cf + 330 + remNeed ≤ fuel)
    (hCont : ∀ (slotLen' : Fin j → ℕ) (hBndS' : ∀ r : Fin j, slotStart r + slotLen' r ≤ cf.1 + 1),
      slotLen' = Function.update slotLen ⟨slot, hslot⟩ (slotLen ⟨slot, hslot⟩ + 1) →
      (∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen' r)).length ≤ N_pkt) →
      slotStart ⟨slot, hslot⟩ + slotLen' ⟨slot, hslot⟩ = cf.1 + 1 →
      (sliceOf pktsOf (slotStart ⟨slot, hslot⟩) (slotLen' ⟨slot, hslot⟩)).length = curPkts + (pktsOf cf).length →
      (∀ r : Fin j, slot < r.1 → slotLen' r = 0) →
      ∀ (r4 : Fin 8 → BitVec w) (m4 : ℕ → BitVec w),
        r4 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m4 →
        m4 (SBase + 8) = BitVec.ofNat w acc → m4 (SBase + 9) = BitVec.ofNat w slot →
        m4 (SBase + 10) = BitVec.ofNat w (curPkts + (pktsOf cf).length) →
        m4 (SBase + 11) = BitVec.ofNat w (batchBufBase + slot * ℓ) →
        m4 (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + (curPkts + (pktsOf cf).length) * (10 * w)) →
        m4 (SBase + 13) = BitVec.ofNat w (cf.1 + 1) →
        (∀ (r : Fin j) (i : Fin ℓ),
          m4 (batchBufBase + r.1 * ℓ + i.1) =
            if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen' r)) i
            then BitVec.ofNat w 1 else 0) →
        ∀ (f' : ℕ), remNeed ≤ f' →
          haltsWithin Sim f' { pc := pc4, regs := r4, mem := m4, halted := false, accepted := accFlag } ∧
          evalCount p Sim f' { pc := pc4, regs := r4, mem := m4, halted := false, accepted := accFlag } =
            (acc : ZMod p) *
            (∏ r : Fin j, ∏ k : Fin (slotLen' r), valOf ⟨slotStart r + k.1, by have := hBndS' r; have := cf.2; omega⟩) *
            tailProd) :
    haltsWithin Sim fuel { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
    evalCount p Sim fuel { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } =
      (acc : ZMod p) *
      (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; have := cf.2; omega⟩) *
      (valOf cf * tailProd) := by
  obtain ⟨kB, r3, hkB, hr3_7, dBin⟩ := hBinFit curPkts (pktsOf cf).length hFit r2 m2 hr2_7 hm2P hm2_10 hm2_15
  obtain ⟨kEm, r4, m4, hkEm, hr4_7, hm4_10, hm4_12, hm4_13, hm4_eq, dEm⟩ :=
    hEmit cf slot curPkts hslot hFit r3 m2 hr3_7 hm2P hm2_10 hm2_12 hm2_13 hm2_14
  let slotLen' := Function.update slotLen ⟨slot, hslot⟩ (slotLen ⟨slot, hslot⟩ + 1)
  have hBndS' : ∀ r : Fin j, slotStart r + slotLen' r ≤ cf.1 + 1 := fun r => by
    by_cases hr : r = ⟨slot, hslot⟩
    · subst hr; simp [slotLen']; omega
    · simp [slotLen', hr]; have := hBndS r; omega
  have hMulStep : (150 * w + 145) * (pktsOf cf).length = (150 * w + 85) * (pktsOf cf).length + 60 * (pktsOf cf).length := by ring
  have hStepLe : kHS + kB + kEm ≤ (150 * w + 145) * (pktsOf cf).length + 140 * nTOf cf + 330 := by omega
  have hIH := hCont slotLen' hBndS' rfl
    (fun r => by
      by_cases hr : r = ⟨slot, hslot⟩
      · subst hr; simp only [slotLen', Function.update_self]
        rw [sliceOf_succ pktsOf _ _ (by have := cf.2; omega), List.length_append, hCurLen]
        have hEqC : (⟨slotStart ⟨slot, hslot⟩ + slotLen ⟨slot, hslot⟩, by have := cf.2; omega⟩ : Fin nC) = cf := Fin.ext hCurStart
        rw [hEqC]; exact hFit
      · simp only [slotLen', Function.update_of_ne hr]; exact hLenS r)
    (by simp [slotLen']; omega)
    (by simp only [slotLen', Function.update_self]
        rw [sliceOf_succ pktsOf _ _ (by have := cf.2; omega), List.length_append, hCurLen]
        have hEqC : (⟨slotStart ⟨slot, hslot⟩ + slotLen ⟨slot, hslot⟩, by have := cf.2; omega⟩ : Fin nC) = cf := Fin.ext hCurStart
        rw [hEqC])
    (fun r hgt => by simp [slotLen', show r ≠ ⟨slot, hslot⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega, hEmptyAfter r hgt])
    r4 m4 hr4_7 (memPres_of_emit hm2P hm4_eq (by omega))
    (by rw [emit_keep_below batchBufBase hm4_eq (by omega) (by omega) (Or.inl (by omega))]; exact hm2_8)
    (by rw [emit_keep_below batchBufBase hm4_eq (by omega) (by omega) (Or.inl (by omega))]; exact hm2_9)
    hm4_10
    (by rw [emit_keep_below batchBufBase hm4_eq (by omega) (by omega) (Or.inr (Or.inl rfl))]; exact hm2_11)
    hm4_12 hm4_13
    (batchMem_append (by omega) hSBaseLe hNpktMul pktsOf hPkts9 cf slot curPkts hslot hFit slotStart slotLen hBndS hCurStart hCurLen m2 m4 hm2Batch hm4_eq)
    (fuel - (kHS + kB + kEm)) (by omega)
  have dAll := (dHS.trans dBin).trans dEm
  refine ⟨detExec_haltsWithin dAll (by omega) hIH.1, ?_⟩
  rw [detExec_evalCount_eq p dAll (by omega), hIH.2, prod_slot_succ valOf slotStart slotLen ⟨slot, hslot⟩ cf hBndS hCurStart hBndS']
  ring

private lemma phase4_succ_next
    (p : ℕ) [Fact (Nat.Prime p)]
    {w ℓ j N_pkt nC SBase batchBufBase pc4 : ℕ}
    (hw : 4 ≤ w) (hSBaseLe : SBase + 32 ≤ batchBufBase) (hNpktMul : N_pkt * (10 * w) ≤ ℓ)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w)) (nTOf : Fin nC → ℕ) (valOf : Fin nC → ZMod p)
    (hPkts9 : ∀ c pkt, pkt ∈ pktsOf c → pkt ⟨9, by omega⟩ = 0)
    (hBinNext : ∀ (curPkts sz_c slot chunkBase : ℕ) (hGt : N_pkt < curPkts + sz_c) (hCur : curPkts ≤ N_pkt)
      (hSz : sz_c ≤ N_pkt) (hNext : slot + 1 < j) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts →
      m (SBase + 11) = BitVec.ofNat w chunkBase → m (SBase + 15) = BitVec.ofNat w sz_c →
      ∃ k r', k ≤ 46 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4 + 272, regs := r', halted := false, accepted := accFlag,
            mem := fun a =>
              if a = SBase + 9 then BitVec.ofNat w (slot + 1)
              else if a = SBase + 10 then BitVec.ofNat w 0
              else if a = SBase + 11 then BitVec.ofNat w (chunkBase + ℓ)
              else if a = SBase + 12 then BitVec.ofNat w (chunkBase + ℓ)
              else m a })
    (hEmit : ∀ (c : Fin nC) (slot curPkts : ℕ) (_hslot : slot < j)
      (_hFit : curPkts + (pktsOf c).length ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 10) = BitVec.ofNat w curPkts →
      m (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)) →
      m (SBase + 13) = BitVec.ofNat w c.1 →
      m (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat →
      ∃ k r' m',
        k ≤ (150 * w + 85) * (pktsOf c).length + 80 * nTOf c + 150 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 10) = BitVec.ofNat w (curPkts + (pktsOf c).length) ∧
        m' (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + (curPkts + (pktsOf c).length) * (10 * w)) ∧
        m' (SBase + 13) = BitVec.ofNat w (c.1 + 1) ∧
        (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
          m' a = emitListMem (batchBufBase + slot * ℓ + curPkts * (10 * w)) (pktsOf c) m a) ∧
        DetExec Sim k { pc := pc4 + 272, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4, regs := r', mem := m', halted := false, accepted := accFlag })
    (cf : Fin nC) (slot curPkts acc kHS fuel : ℕ) (hCurLe : curPkts ≤ N_pkt)
    (hSzLeN : (pktsOf cf).length ≤ N_pkt) (hGt : N_pkt < curPkts + (pktsOf cf).length) (hNext : slot + 1 < j)
    (slotStart slotLen : Fin j → ℕ)
    (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ cf.1)
    (hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
    (hEmptyAfter : ∀ r : Fin j, slot < r.1 → slotLen r = 0)
    (regs r2 : Fin 8 → BitVec w) (m m2 : ℕ → BitVec w)
    (hr2_7 : r2 7 = BitVec.ofNat w SBase) (hm2P : memPres SBase batchBufBase mem0 m2)
    (hm2_8 : m2 (SBase + 8) = BitVec.ofNat w acc) (hm2_9 : m2 (SBase + 9) = BitVec.ofNat w slot)
    (hm2_10 : m2 (SBase + 10) = BitVec.ofNat w curPkts)
    (hm2_11 : m2 (SBase + 11) = BitVec.ofNat w (batchBufBase + slot * ℓ))
    (hm2_13 : m2 (SBase + 13) = BitVec.ofNat w cf.1)
    (hm2_14 : m2 (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + cf.1)).toNat)
    (hm2_15 : m2 (SBase + 15) = BitVec.ofNat w (pktsOf cf).length)
    (hm2Batch : ∀ (r : Fin j) (i : Fin ℓ),
      m2 (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen r)) i
        then BitVec.ofNat w 1 else 0)
    (dHS : DetExec Sim kHS { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
      { pc := pc4 + 200, regs := r2, mem := m2, halted := false, accepted := accFlag })
    (hkHS : kHS ≤ 60 * (pktsOf cf).length + 60 * nTOf cf + 85)
    (tailProd : ZMod p) (remNeed : ℕ)
    (hFuel : (150 * w + 145) * (pktsOf cf).length + 140 * nTOf cf + 330 + remNeed ≤ fuel)
    (hCont : ∀ (slotStart1 slotLen' : Fin j → ℕ) (hBndS' : ∀ r : Fin j, slotStart1 r + slotLen' r ≤ cf.1 + 1),
      slotStart1 = Function.update slotStart ⟨slot + 1, hNext⟩ cf.1 →
      slotLen' = Function.update slotLen ⟨slot + 1, hNext⟩ (slotLen ⟨slot + 1, hNext⟩ + 1) →
      (∀ r : Fin j, (sliceOf pktsOf (slotStart1 r) (slotLen' r)).length ≤ N_pkt) →
      slotStart1 ⟨slot + 1, hNext⟩ + slotLen' ⟨slot + 1, hNext⟩ = cf.1 + 1 →
      (sliceOf pktsOf (slotStart1 ⟨slot + 1, hNext⟩) (slotLen' ⟨slot + 1, hNext⟩)).length = (pktsOf cf).length →
      (∀ r : Fin j, slot + 1 < r.1 → slotLen' r = 0) →
      ∀ (r4 : Fin 8 → BitVec w) (m4 : ℕ → BitVec w),
        r4 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m4 →
        m4 (SBase + 8) = BitVec.ofNat w acc → m4 (SBase + 9) = BitVec.ofNat w (slot + 1) →
        m4 (SBase + 10) = BitVec.ofNat w (pktsOf cf).length →
        m4 (SBase + 11) = BitVec.ofNat w (batchBufBase + (slot + 1) * ℓ) →
        m4 (SBase + 12) = BitVec.ofNat w (batchBufBase + (slot + 1) * ℓ + (pktsOf cf).length * (10 * w)) →
        m4 (SBase + 13) = BitVec.ofNat w (cf.1 + 1) →
        (∀ (r : Fin j) (i : Fin ℓ),
          m4 (batchBufBase + r.1 * ℓ + i.1) =
            if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart1 r) (slotLen' r)) i
            then BitVec.ofNat w 1 else 0) →
        ∀ (f' : ℕ), remNeed ≤ f' →
          haltsWithin Sim f' { pc := pc4, regs := r4, mem := m4, halted := false, accepted := accFlag } ∧
          evalCount p Sim f' { pc := pc4, regs := r4, mem := m4, halted := false, accepted := accFlag } =
            (acc : ZMod p) *
            (∏ r : Fin j, ∏ k : Fin (slotLen' r), valOf ⟨slotStart1 r + k.1, by have := hBndS' r; have := cf.2; omega⟩) *
            tailProd) :
    haltsWithin Sim fuel { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
    evalCount p Sim fuel { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } =
      (acc : ZMod p) *
      (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; have := cf.2; omega⟩) *
      (valOf cf * tailProd) := by
  obtain ⟨kB, r3, hkB, hr3_7, dBin⟩ := hBinNext curPkts (pktsOf cf).length slot (batchBufBase + slot * ℓ) hGt hCurLe hSzLeN hNext r2 m2
    hr2_7 hm2P hm2_9 hm2_10 hm2_11 hm2_15
  let m3 : ℕ → BitVec w := fun a =>
    if a = SBase + 9 then BitVec.ofNat w (slot + 1)
    else if a = SBase + 10 then BitVec.ofNat w 0
    else if a = SBase + 11 then BitVec.ofNat w (batchBufBase + slot * ℓ + ℓ)
    else if a = SBase + 12 then BitVec.ofNat w (batchBufBase + slot * ℓ + ℓ)
    else m2 a
  have hm3P : memPres SBase batchBufBase mem0 m3 := memPres_of_four hm2P _ _ _ _
  let slotStart1 := Function.update slotStart ⟨slot + 1, hNext⟩ cf.1
  have hLenNext0 : slotLen ⟨slot + 1, hNext⟩ = 0 := hEmptyAfter ⟨slot + 1, hNext⟩ (by dsimp; omega)
  have hS1Same : ∀ r : Fin j, sliceOf pktsOf (slotStart1 r) (slotLen r) = sliceOf pktsOf (slotStart r) (slotLen r) := fun r => by
    by_cases hr : r = ⟨slot + 1, hNext⟩
    · subst hr; rw [hLenNext0, sliceOf_zero, sliceOf_zero]
    · simp [slotStart1, hr]
  have hSlotAddr : batchBufBase + slot * ℓ + ℓ = batchBufBase + (slot + 1) * ℓ := by ring
  have hBndS1 : ∀ r : Fin j, slotStart1 r + slotLen r ≤ cf.1 := fun r => by
    by_cases hr : r = ⟨slot + 1, hNext⟩
    · subst hr; simp [slotStart1, hLenNext0]
    · simp [slotStart1, hr]; exact hBndS r
  obtain ⟨kEm, r4, m4, hkEm, hr4_7, hm4_10, hm4_12, hm4_13, hm4_eq, dEm⟩ :=
    hEmit cf (slot + 1) 0 hNext (by simpa using hSzLeN) r3 m3 hr3_7 hm3P
      (by simp [m3]) (by simp [m3, hSlotAddr]) (by simp [m3, hm2_13]) (by simp [m3, hm2_14])
  let slotLen' := Function.update slotLen ⟨slot + 1, hNext⟩ (slotLen ⟨slot + 1, hNext⟩ + 1)
  have hBndS' : ∀ r : Fin j, slotStart1 r + slotLen' r ≤ cf.1 + 1 := fun r => by
    by_cases hr : r = ⟨slot + 1, hNext⟩
    · subst hr; simp [slotStart1, slotLen', hLenNext0]
    · simp [slotStart1, slotLen', hr]; have := hBndS r; omega
  have hMulStep : (150 * w + 145) * (pktsOf cf).length = (150 * w + 85) * (pktsOf cf).length + 60 * (pktsOf cf).length := by ring
  have hStepLe : kHS + kB + kEm ≤ (150 * w + 145) * (pktsOf cf).length + 140 * nTOf cf + 330 := by omega
  have hIH := hCont slotStart1 slotLen' hBndS' rfl rfl
    (fun r => by
      by_cases hr : r = ⟨slot + 1, hNext⟩
      · subst hr; simp only [slotStart1, slotLen', Function.update_self, hLenNext0]
        rw [sliceOf_succ pktsOf cf.1 0 (by have := cf.2; omega), sliceOf_zero, List.nil_append]; exact hSzLeN
      · simp only [slotLen', Function.update_of_ne hr]; rw [hS1Same r]; exact hLenS r)
    (by simp [slotStart1, slotLen', hLenNext0])
    (by simp only [slotStart1, slotLen', Function.update_self, hLenNext0]
        rw [sliceOf_succ pktsOf cf.1 0 (by have := cf.2; omega), sliceOf_zero, List.nil_append]; rfl)
    (fun r hgt => by simp [slotLen', show r ≠ ⟨slot + 1, hNext⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega, hEmptyAfter r (by omega)])
    r4 m4 hr4_7 (memPres_of_emit hm3P hm4_eq (by omega))
    (by rw [emit_keep_below batchBufBase hm4_eq (by omega) (by omega) (Or.inl (by omega))]; simp [m3, hm2_8])
    (by rw [emit_keep_below batchBufBase hm4_eq (by omega) (by omega) (Or.inl (by omega))]; simp [m3])
    (by simpa using hm4_10)
    (by rw [emit_keep_below batchBufBase hm4_eq (by omega) (by omega) (Or.inr (Or.inl rfl))]; simp [m3, hSlotAddr])
    (by simpa using hm4_12) hm4_13
    (batchMem_append (by omega) hSBaseLe hNpktMul pktsOf hPkts9 cf (slot + 1) 0 hNext (by simpa using hSzLeN) slotStart1 slotLen
      hBndS1 (by simp [slotStart1, hLenNext0]) (by rw [hLenNext0, sliceOf_zero]; rfl) m3 m4
      (fun r i => by
        rw [hS1Same r]
        dsimp only [m3]
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hm2Batch r i)
      hm4_eq)
    (fuel - (kHS + kB + kEm)) (by omega)
  have dAll := (dHS.trans dBin).trans dEm
  refine ⟨detExec_haltsWithin dAll (by omega) hIH.1, ?_⟩
  rw [detExec_evalCount_eq p dAll (by omega), hIH.2, prod_slot_next valOf slotStart slotLen ⟨slot + 1, hNext⟩ cf hBndS hLenNext0 hBndS']
  ring

private lemma phase4_succ_flush
    (p : ℕ) [Fact (Nat.Prime p)]
    {w ℓ j N_pkt nC SBase batchBufBase pc4 pc5 p5Core : ℕ}
    (hw : 4 ≤ w) (hj : 1 ≤ j) (hSBaseLe : SBase + 32 ≤ batchBufBase) (hNpktMul : N_pkt * (10 * w) ≤ ℓ)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w)) (nTOf : Fin nC → ℕ) (valOf : Fin nC → ZMod p)
    (hPkts9 : ∀ c pkt, pkt ∈ pktsOf c → pkt ⟨9, by omega⟩ = 0)
    (hP5Mid : ∀ (acc : ℕ) (_hAcc : acc < p) (slotStart slotLen : Fin j → ℕ)
      (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ nC)
      (_hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 8) = BitVec.ofNat w acc → m (SBase + 19) = BitVec.ofNat w 0 →
      (∀ (r : Fin j) (i : Fin ℓ),
        m (batchBufBase + r.1 * ℓ + i.1) =
          if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen r)) i
          then BitVec.ofNat w 1 else 0) →
      ∀ (remF : ℕ) (factor : ZMod p),
        (∀ (acc' : ℕ) (_hacc' : acc' < p) (r' : Fin 8 → BitVec w) (m' : ℕ → BitVec w),
          r' 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m' →
          m' (SBase + 8) = BitVec.ofNat w acc' →
          m' (SBase + 13) = m (SBase + 13) → m' (SBase + 14) = m (SBase + 14) →
          (∀ (r : Fin j) (i : Fin ℓ), m' (batchBufBase + r.1 * ℓ + i.1) = 0) →
          haltsWithin Sim remF { pc := pc4 + 256, regs := r', mem := m', halted := false, accepted := accFlag } ∧
          evalCount p Sim remF { pc := pc4 + 256, regs := r', mem := m', halted := false, accepted := accFlag } =
            (acc' : ZMod p) * factor) →
        ∀ (fuel : ℕ), p5Core + remF ≤ fuel →
          haltsWithin Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
          evalCount p Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } =
            (acc : ZMod p) * (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; omega⟩) * factor)
    (hBinFlush : ∀ (curPkts sz_c slot : ℕ) (hGt : N_pkt < curPkts + sz_c) (hCur : curPkts ≤ N_pkt)
      (hSz : sz_c ≤ N_pkt) (hLast : slot + 1 = j) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts → m (SBase + 15) = BitVec.ofNat w sz_c →
      ∃ k r', k ≤ 29 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc5, regs := r', mem := Function.update m (SBase + 19) (BitVec.ofNat w 0), halted := false, accepted := accFlag })
    (hBinAfter : ∀ (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      ∃ k r', k ≤ 16 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 256, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4 + 272, regs := r', halted := false, accepted := accFlag,
            mem := fun a =>
              if a = SBase + 9 then BitVec.ofNat w 0
              else if a = SBase + 10 then BitVec.ofNat w 0
              else if a = SBase + 11 then BitVec.ofNat w batchBufBase
              else if a = SBase + 12 then BitVec.ofNat w batchBufBase
              else m a })
    (hEmit : ∀ (c : Fin nC) (slot curPkts : ℕ) (_hslot : slot < j)
      (_hFit : curPkts + (pktsOf c).length ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 10) = BitVec.ofNat w curPkts →
      m (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)) →
      m (SBase + 13) = BitVec.ofNat w c.1 →
      m (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat →
      ∃ k r' m',
        k ≤ (150 * w + 85) * (pktsOf c).length + 80 * nTOf c + 150 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 10) = BitVec.ofNat w (curPkts + (pktsOf c).length) ∧
        m' (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + (curPkts + (pktsOf c).length) * (10 * w)) ∧
        m' (SBase + 13) = BitVec.ofNat w (c.1 + 1) ∧
        (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
          m' a = emitListMem (batchBufBase + slot * ℓ + curPkts * (10 * w)) (pktsOf c) m a) ∧
        DetExec Sim k { pc := pc4 + 272, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4, regs := r', mem := m', halted := false, accepted := accFlag })
    (cf : Fin nC) (slot curPkts acc kHS fuel : ℕ) (hCurLe : curPkts ≤ N_pkt) (hAcc : acc < p)
    (hSzLeN : (pktsOf cf).length ≤ N_pkt) (hGt : N_pkt < curPkts + (pktsOf cf).length) (hLast : slot + 1 = j)
    (slotStart slotLen : Fin j → ℕ)
    (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ cf.1)
    (hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
    (regs r2 : Fin 8 → BitVec w) (m m2 : ℕ → BitVec w)
    (hr2_7 : r2 7 = BitVec.ofNat w SBase) (hm2P : memPres SBase batchBufBase mem0 m2)
    (hm2_8 : m2 (SBase + 8) = BitVec.ofNat w acc) (hm2_9 : m2 (SBase + 9) = BitVec.ofNat w slot)
    (hm2_10 : m2 (SBase + 10) = BitVec.ofNat w curPkts)
    (hm2_13 : m2 (SBase + 13) = BitVec.ofNat w cf.1)
    (hm2_14 : m2 (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + cf.1)).toNat)
    (hm2_15 : m2 (SBase + 15) = BitVec.ofNat w (pktsOf cf).length)
    (hm2Batch : ∀ (r : Fin j) (i : Fin ℓ),
      m2 (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen r)) i
        then BitVec.ofNat w 1 else 0)
    (dHS : DetExec Sim kHS { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
      { pc := pc4 + 200, regs := r2, mem := m2, halted := false, accepted := accFlag })
    (hkHS : kHS ≤ 60 * (pktsOf cf).length + 60 * nTOf cf + 85)
    (tailProd : ZMod p) (remNeed : ℕ)
    (hFuel : (150 * w + 145) * (pktsOf cf).length + 140 * nTOf cf + 330 + (p5Core + 16) + remNeed ≤ fuel)
    (hCont : ∀ (acc' : ℕ) (_hacc' : acc' < p) (slotLen' : Fin j → ℕ)
      (hBndS' : ∀ r : Fin j, cf.1 + slotLen' r ≤ cf.1 + 1),
      slotLen' = Function.update (fun _ : Fin j => 0) ⟨0, by omega⟩ 1 →
      (∀ r : Fin j, (sliceOf pktsOf cf.1 (slotLen' r)).length ≤ N_pkt) →
      cf.1 + slotLen' ⟨0, by omega⟩ = cf.1 + 1 →
      (sliceOf pktsOf cf.1 (slotLen' ⟨0, by omega⟩)).length = (pktsOf cf).length →
      (∀ r : Fin j, 0 < r.1 → slotLen' r = 0) →
      ∀ (r6 : Fin 8 → BitVec w) (m6 : ℕ → BitVec w),
        r6 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m6 →
        m6 (SBase + 8) = BitVec.ofNat w acc' → m6 (SBase + 9) = BitVec.ofNat w 0 →
        m6 (SBase + 10) = BitVec.ofNat w (pktsOf cf).length →
        m6 (SBase + 11) = BitVec.ofNat w (batchBufBase + 0 * ℓ) →
        m6 (SBase + 12) = BitVec.ofNat w (batchBufBase + 0 * ℓ + (pktsOf cf).length * (10 * w)) →
        m6 (SBase + 13) = BitVec.ofNat w (cf.1 + 1) →
        (∀ (r : Fin j) (i : Fin ℓ),
          m6 (batchBufBase + r.1 * ℓ + i.1) =
            if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf cf.1 (slotLen' r)) i
            then BitVec.ofNat w 1 else 0) →
        ∀ (f' : ℕ), remNeed ≤ f' →
          haltsWithin Sim f' { pc := pc4, regs := r6, mem := m6, halted := false, accepted := accFlag } ∧
          evalCount p Sim f' { pc := pc4, regs := r6, mem := m6, halted := false, accepted := accFlag } =
            (acc' : ZMod p) *
            (∏ r : Fin j, ∏ k : Fin (slotLen' r), valOf ⟨cf.1 + k.1, by have := hBndS' r; have := cf.2; omega⟩) *
            tailProd) :
    haltsWithin Sim fuel { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
    evalCount p Sim fuel { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } =
      (acc : ZMod p) *
      (∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; have := cf.2; omega⟩) *
      (valOf cf * tailProd) := by
  obtain ⟨kB, r3, hkB, hr3_7, dBin⟩ := hBinFlush curPkts (pktsOf cf).length slot hGt hCurLe hSzLeN hLast r2 m2
    hr2_7 hm2P hm2_9 hm2_10 hm2_15
  have hMulStep : (150 * w + 145) * (pktsOf cf).length = (150 * w + 85) * (pktsOf cf).length + 60 * (pktsOf cf).length := by ring
  let m3 := Function.update m2 (SBase + 19) (BitVec.ofNat w 0)
  have hm3P : memPres SBase batchBufBase mem0 m3 := memPres_update_19 hm2P _
  have hP5 := hP5Mid acc hAcc slotStart slotLen (fun r => by have := hBndS r; have := cf.2; omega) hLenS r3 m3
    hr3_7 hm3P (by dsimp only [m3]; rw [Function.update_of_ne (by omega)]; exact hm2_8) (by simp [m3])
    (fun r i => by dsimp only [m3]; rw [Function.update_of_ne (by omega)]; exact hm2Batch r i)
    (fuel - (kHS + kB) - p5Core) (valOf cf * tailProd)
    (fun acc' hacc' r4 m4 hr4_7 hm4P hm4_8 hm4_13 hm4_14 hm4_zero => by
      obtain ⟨kA, r5, hkA, hr5_7, dAfter⟩ := hBinAfter r4 m4 hr4_7 hm4P
      let m5 : ℕ → BitVec w := fun a =>
        if a = SBase + 9 then BitVec.ofNat w 0
        else if a = SBase + 10 then BitVec.ofNat w 0
        else if a = SBase + 11 then BitVec.ofNat w batchBufBase
        else if a = SBase + 12 then BitVec.ofNat w batchBufBase
        else m4 a
      have hm5P : memPres SBase batchBufBase mem0 m5 := memPres_of_four hm4P _ _ _ _
      obtain ⟨kEm, r6, m6, hkEm, hr6_7, hm6_10, hm6_12, hm6_13, hm6_eq, dEm⟩ :=
        hEmit cf 0 0 (by omega) (by simpa using hSzLeN) r5 m5 hr5_7 hm5P
          (by simp [m5]) (by simp [m5])
          (by dsimp only [m5]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hm4_13]; dsimp only [m3]; rw [Function.update_of_ne (by omega)]; exact hm2_13)
          (by dsimp only [m5]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), hm4_14]; dsimp only [m3]; rw [Function.update_of_ne (by omega)]; exact hm2_14)
      let slotLen' := Function.update (fun _ : Fin j => 0) ⟨0, by omega⟩ 1
      have hBndS' : ∀ r : Fin j, cf.1 + slotLen' r ≤ cf.1 + 1 := fun r => by
        by_cases hr : r = ⟨0, by omega⟩
        · subst hr; simp [slotLen']
        · simp [slotLen', hr]
      have hIH := hCont acc' hacc' slotLen' hBndS' rfl
        (fun r => by
          by_cases hr : r = ⟨0, by omega⟩
          · subst hr; simp only [slotLen', Function.update_self]
            rw [sliceOf_succ pktsOf cf.1 0 (by have := cf.2; omega), sliceOf_zero, List.nil_append]; exact hSzLeN
          · simp [slotLen', hr, sliceOf_zero])
        (by simp [slotLen'])
        (by simp only [slotLen', Function.update_self]
            rw [sliceOf_succ pktsOf cf.1 0 (by have := cf.2; omega), sliceOf_zero, List.nil_append]; rfl)
        (fun r hgt => by simp [slotLen', show r ≠ ⟨0, by omega⟩ from fun h => by have := congrArg Fin.val h; dsimp at this; omega])
        r6 m6 hr6_7 (memPres_of_emit hm5P hm6_eq (by omega))
        (by rw [emit_keep_below batchBufBase hm6_eq (by omega) (by omega) (Or.inl (by omega))]; simp [m5, hm4_8])
        (by rw [emit_keep_below batchBufBase hm6_eq (by omega) (by omega) (Or.inl (by omega))]; simp [m5])
        (by simpa using hm6_10)
        (by rw [emit_keep_below batchBufBase hm6_eq (by omega) (by omega) (Or.inr (Or.inl rfl))]; simp [m5])
        (by simpa using hm6_12) hm6_13
        (batchMem_append (by omega) hSBaseLe hNpktMul pktsOf hPkts9 cf 0 0 (by omega) (by simpa using hSzLeN)
          (fun _ => cf.1) (fun _ => 0) (fun _ => by omega) (by simp) (by rw [sliceOf_zero]; rfl) m5 m6
          (fun r i => by
            rw [sliceOf_zero, packList_nil, if_neg Bool.false_ne_true]
            dsimp only [m5]
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact hm4_zero r i)
          hm6_eq)
        (fuel - (kHS + kB) - p5Core - (kA + kEm)) (by omega)
      have dAE := dAfter.trans dEm
      refine ⟨detExec_haltsWithin dAE (by omega) hIH.1, ?_⟩
      rw [detExec_evalCount_eq p dAE (by omega), hIH.2, prod_slot_single (by omega) valOf cf hBndS']
      ring)
    (fuel - (kHS + kB)) (by omega)
  have dPre3 := dHS.trans dBin
  refine ⟨detExec_haltsWithin dPre3 (by omega) hP5.1, ?_⟩
  rw [detExec_evalCount_eq p dPre3 (by omega), hP5.2]

private structure Phase4FlushHooks
    (p : ℕ) [Fact (Nat.Prime p)]
    {w ℓ j N_pkt nC SBase batchBufBase pc4 pc5 pc6 p5Core : ℕ}
    (hw : 4 ≤ w) (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w)) (valOf : Fin nC → ZMod p) : Prop where
  hHeadEmpty : ∀ (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 13) = BitVec.ofNat w nC → m (SBase + 9) = BitVec.ofNat w 0 → m (SBase + 10) = BitVec.ofNat w 0 →
    ∃ k r', k ≤ 19 ∧ r' 7 = BitVec.ofNat w SBase ∧
      DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc6, regs := r', mem := m, halted := false, accepted := accFlag }
  hHeadFlush : ∀ (slot curPkts : ℕ) (_hPos : 0 < slot + curPkts) (_hSl : slot < j) (_hCp : curPkts ≤ N_pkt)
    (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 13) = BitVec.ofNat w nC → m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts →
    ∃ k r', k ≤ 21 ∧ r' 7 = BitVec.ofNat w SBase ∧
      DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc5, regs := r', mem := Function.update m (SBase + 19) (BitVec.ofNat w 1), halted := false, accepted := accFlag }
  hP6 : ∀ (acc : ℕ) (_hAcc : acc < p) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m → m (SBase + 8) = BitVec.ofNat w acc →
    ∀ (fuel : ℕ), 6 * Nat.clog 2 p + 15 ≤ fuel →
      haltsWithin Sim fuel { pc := pc6, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
      evalCount p Sim fuel { pc := pc6, regs := regs, mem := m, halted := false, accepted := accFlag } = (acc : ZMod p)
  hP5Final : ∀ (acc : ℕ) (_hAcc : acc < p) (slotStart slotLen : Fin j → ℕ)
    (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ nC)
    (_hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
    (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 8) = BitVec.ofNat w acc → m (SBase + 19) = BitVec.ofNat w 1 →
    (∀ (r : Fin j) (i : Fin ℓ),
      m (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) (Nat.le_trans (by decide : 1 ≤ 4) hw) (sliceOf pktsOf (slotStart r) (slotLen r)) i
        then BitVec.ofNat w 1 else 0) →
    ∀ (fuel : ℕ), p5Core + (6 * Nat.clog 2 p + 15) ≤ fuel →
      haltsWithin Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
      evalCount p Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } =
        (acc : ZMod p) * ∏ r : Fin j, ∏ k : Fin (slotLen r),
          valOf ⟨slotStart r + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 _) (hBndS r)⟩
  hP5Mid : ∀ (acc : ℕ) (_hAcc : acc < p) (slotStart slotLen : Fin j → ℕ)
    (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ nC)
    (_hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
    (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 8) = BitVec.ofNat w acc → m (SBase + 19) = BitVec.ofNat w 0 →
    (∀ (r : Fin j) (i : Fin ℓ),
      m (batchBufBase + r.1 * ℓ + i.1) =
        if packList (N_pkt := N_pkt) (Nat.le_trans (by decide : 1 ≤ 4) hw) (sliceOf pktsOf (slotStart r) (slotLen r)) i
        then BitVec.ofNat w 1 else 0) →
    ∀ (remF : ℕ) (factor : ZMod p),
      (∀ (acc' : ℕ) (_hacc' : acc' < p) (r' : Fin 8 → BitVec w) (m' : ℕ → BitVec w),
        r' 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m' →
        m' (SBase + 8) = BitVec.ofNat w acc' →
        m' (SBase + 13) = m (SBase + 13) → m' (SBase + 14) = m (SBase + 14) →
        (∀ (r : Fin j) (i : Fin ℓ), m' (batchBufBase + r.1 * ℓ + i.1) = 0) →
        haltsWithin Sim remF { pc := pc4 + 256, regs := r', mem := m', halted := false, accepted := accFlag } ∧
        evalCount p Sim remF { pc := pc4 + 256, regs := r', mem := m', halted := false, accepted := accFlag } =
          (acc' : ZMod p) * factor) →
      ∀ (fuel : ℕ), p5Core + remF ≤ fuel →
        haltsWithin Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } ∧
        evalCount p Sim fuel { pc := pc5, regs := regs, mem := m, halted := false, accepted := accFlag } =
          (acc : ZMod p) * (∏ r : Fin j, ∏ k : Fin (slotLen r),
            valOf ⟨slotStart r + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 _) (hBndS r)⟩) * factor

private structure Phase4StepHooks
    {w ℓ j N_pkt nC SBase batchBufBase pc4 pc5 : ℕ}
    (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w)) (nTOf : Fin nC → ℕ) : Prop where
  hHeadSize : ∀ (c : Fin nC) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 13) = BitVec.ofNat w c.1 →
    ∃ k r' m' cp,
      k ≤ 60 * (pktsOf c).length + 60 * nTOf c + 85 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      (∀ a, a ≠ SBase + 14 → a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = m a) ∧
      m' (SBase + 14) = BitVec.ofNat w cp ∧
      m' (SBase + 15) = BitVec.ofNat w (pktsOf c).length ∧
      cp = (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat ∧
      DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc4 + 200, regs := r', mem := m', halted := false, accepted := accFlag }
  hBinFit : ∀ (curPkts sz_c : ℕ) (_hFit : curPkts + sz_c ≤ N_pkt)
    (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 10) = BitVec.ofNat w curPkts → m (SBase + 15) = BitVec.ofNat w sz_c →
    ∃ k r', k ≤ 15 ∧ r' 7 = BitVec.ofNat w SBase ∧
      DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc4 + 272, regs := r', mem := m, halted := false, accepted := accFlag }
  hBinNext : ∀ (curPkts sz_c slot chunkBase : ℕ) (_hGt : N_pkt < curPkts + sz_c) (_hCur : curPkts ≤ N_pkt)
    (_hSz : sz_c ≤ N_pkt) (_hNext : slot + 1 < j) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts →
    m (SBase + 11) = BitVec.ofNat w chunkBase → m (SBase + 15) = BitVec.ofNat w sz_c →
    ∃ k r', k ≤ 46 ∧ r' 7 = BitVec.ofNat w SBase ∧
      DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc4 + 272, regs := r', halted := false, accepted := accFlag,
          mem := fun a =>
            if a = SBase + 9 then BitVec.ofNat w (slot + 1)
            else if a = SBase + 10 then BitVec.ofNat w 0
            else if a = SBase + 11 then BitVec.ofNat w (chunkBase + ℓ)
            else if a = SBase + 12 then BitVec.ofNat w (chunkBase + ℓ)
            else m a }
  hBinFlush : ∀ (curPkts sz_c slot : ℕ) (_hGt : N_pkt < curPkts + sz_c) (_hCur : curPkts ≤ N_pkt)
    (_hSz : sz_c ≤ N_pkt) (_hLast : slot + 1 = j) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts → m (SBase + 15) = BitVec.ofNat w sz_c →
    ∃ k r', k ≤ 29 ∧ r' 7 = BitVec.ofNat w SBase ∧
      DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc5, regs := r', mem := Function.update m (SBase + 19) (BitVec.ofNat w 0), halted := false, accepted := accFlag }
  hBinAfter : ∀ (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    ∃ k r', k ≤ 16 ∧ r' 7 = BitVec.ofNat w SBase ∧
      DetExec Sim k { pc := pc4 + 256, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc4 + 272, regs := r', halted := false, accepted := accFlag,
          mem := fun a =>
            if a = SBase + 9 then BitVec.ofNat w 0
            else if a = SBase + 10 then BitVec.ofNat w 0
            else if a = SBase + 11 then BitVec.ofNat w batchBufBase
            else if a = SBase + 12 then BitVec.ofNat w batchBufBase
            else m a }
  hEmit : ∀ (c : Fin nC) (slot curPkts : ℕ) (_hslot : slot < j)
    (_hFit : curPkts + (pktsOf c).length ≤ N_pkt)
    (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
    regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
    m (SBase + 10) = BitVec.ofNat w curPkts →
    m (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)) →
    m (SBase + 13) = BitVec.ofNat w c.1 →
    m (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat →
    ∃ k r' m',
      k ≤ (150 * w + 85) * (pktsOf c).length + 80 * nTOf c + 150 ∧
      r' 7 = BitVec.ofNat w SBase ∧
      m' (SBase + 10) = BitVec.ofNat w (curPkts + (pktsOf c).length) ∧
      m' (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + (curPkts + (pktsOf c).length) * (10 * w)) ∧
      m' (SBase + 13) = BitVec.ofNat w (c.1 + 1) ∧
      (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
        m' a = emitListMem (batchBufBase + slot * ℓ + curPkts * (10 * w)) (pktsOf c) m a) ∧
      DetExec Sim k { pc := pc4 + 272, regs := regs, mem := m, halted := false, accepted := accFlag }
        { pc := pc4, regs := r', mem := m', halted := false, accepted := accFlag }

private lemma phase4_spec
    (p : ℕ) [Fact (Nat.Prime p)]
    {w ℓ j N_pkt nC SBase batchBufBase pc4 pc5 pc6 p5Core tailCost : ℕ}
    (hw : 4 ≤ w) (hj : 1 ≤ j)
    (hSBaseLe : SBase + 32 ≤ batchBufBase)
    (hNpktMul : N_pkt * (10 * w) ≤ ℓ)
    (hTailMin : 21 + (6 * Nat.clog 2 p + 15) ≤ tailCost)
    (Sim : RAMProgram) (accFlag : Bool)
    (mem0 : ℕ → BitVec w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w))
    (nTOf : Fin nC → ℕ)
    (valOf : Fin nC → ZMod p)
    (hPkts9 : ∀ c pkt, pkt ∈ pktsOf c → pkt ⟨9, Nat.lt_succ_self 9⟩ = 0)
    (hPktsLeN : ∀ c : Fin nC, (pktsOf c).length ≤ N_pkt)
    (hEmptySliceOne : ∀ (start len : ℕ) (hlen : start + len ≤ nC),
      sliceOf pktsOf start len = [] →
      (∏ k : Fin len, valOf ⟨start + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 start) hlen⟩) = 1)
    (H1 : Phase4FlushHooks (w := w) (ℓ := ℓ) (j := j) (N_pkt := N_pkt) (SBase := SBase)
      (batchBufBase := batchBufBase) (pc4 := pc4) (pc5 := pc5) (pc6 := pc6) (p5Core := p5Core)
      p hw Sim accFlag mem0 pktsOf valOf)
    (H2 : Phase4StepHooks (w := w) (ℓ := ℓ) (j := j) (N_pkt := N_pkt) (SBase := SBase)
      (batchBufBase := batchBufBase) (pc4 := pc4) (pc5 := pc5)
      Sim accFlag mem0 pktsOf nTOf) :
    let sz : ℕ → ℕ := fun c => if hc : c < nC then (pktsOf ⟨c, hc⟩).length else 0
    let nTf : ℕ → ℕ := fun c => if hc : c < nC then nTOf ⟨c, hc⟩ else 0
    let flushCost : ℕ := p5Core + 16
    ∀ (rem c slot curPkts acc : ℕ) (hc : c + rem = nC) (hslot : slot < j)
      (_hCurLe : curPkts ≤ N_pkt) (_hAcc : acc < p)
      (slotStart slotLen : Fin j → ℕ)
      (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ c)
      (_hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt)
      (_hCurStart : slotStart ⟨slot, hslot⟩ + slotLen ⟨slot, hslot⟩ = c)
      (_hCurLen : (sliceOf pktsOf (slotStart ⟨slot, hslot⟩) (slotLen ⟨slot, hslot⟩)).length = curPkts)
      (_hEmptyAfter : ∀ r : Fin j, slot < r.1 → slotLen r = 0)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase →
      memPres SBase batchBufBase mem0 m →
      m (SBase + 8) = BitVec.ofNat w acc →
      m (SBase + 9) = BitVec.ofNat w slot →
      m (SBase + 10) = BitVec.ofNat w curPkts →
      m (SBase + 11) = BitVec.ofNat w (batchBufBase + slot * ℓ) →
      m (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)) →
      m (SBase + 13) = BitVec.ofNat w c →
      (∀ (r : Fin j) (i : Fin ℓ),
        m (batchBufBase + r.1 * ℓ + i.1) =
          if packList (N_pkt := N_pkt) (Nat.le_trans (by decide : 1 ≤ 4) hw) (sliceOf pktsOf (slotStart r) (slotLen r)) i
          then BitVec.ofNat w 1 else 0) →
      ∀ (fuel : ℕ),
        (150 * w + 145) * (∑ k : Fin rem, sz (c + k.1)) +
        140 * (∑ k : Fin rem, nTf (c + k.1)) +
        330 * rem +
        (remFlushes j N_pkt sz rem c slot curPkts + 1) * flushCost +
        tailCost ≤ fuel →
        let st4 : RAMState w := { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
        haltsWithin Sim fuel st4 ∧
        evalCount p Sim fuel st4 =
          (acc : ZMod p) *
          (∏ r : Fin j, ∏ k : Fin (slotLen r),
            valOf ⟨slotStart r + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 _)
              (Nat.le_trans (hBndS r) (Nat.le_trans (Nat.le_add_right c rem) (Nat.le_of_eq hc)))⟩) *
          (∏ k : Fin rem, valOf ⟨c + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 c) (Nat.le_of_eq hc)⟩) := by
  intro sz nTf flushCost rem
  induction rem with
  | zero =>
    intro c slot curPkts acc hc hslot hCurLe hAcc slotStart slotLen hBndS hLenS _ hCurLen hEmptyAfter
      regs m hr7 hmP hm8 hm9 hm10 _ _ hm13 hmBatch fuel hfuel
    dsimp only
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact phase4_zero_case p hw hSBaseLe hTailMin Sim accFlag mem0 pktsOf valOf hEmptySliceOne
      H1.hHeadEmpty H1.hHeadFlush H1.hP6 H1.hP5Final c slot curPkts acc (by omega) hslot hCurLe hAcc
      slotStart slotLen hBndS hLenS hCurLen hEmptyAfter regs m hr7 hmP hm8 hm9 hm10 hm13 hmBatch fuel
      (by simp [remFlushes, flushCost] at hfuel; exact hfuel)
  | succ rem ih =>
    intro c slot curPkts acc hc hslot hCurLe hAcc slotStart slotLen hBndS hLenS hCurStart hCurLen hEmptyAfter
      regs m hr7 hmP hm8 hm9 hm10 hm11 hm12 hm13 hmBatch fuel hfuel
    dsimp only
    let cf : Fin nC := ⟨c, by omega⟩
    let sz_c := (pktsOf cf).length
    let nT_c := nTOf cf
    have hszEq : sz c = sz_c := by dsimp only [sz, sz_c]; rw [dif_pos cf.2]
    have hnTEq : nTf c = nT_c := by dsimp only [nTf, nT_c]; rw [dif_pos cf.2]
    have hSumSz : (∑ k : Fin (rem + 1), sz (c + k.1)) = sz_c + ∑ k : Fin rem, sz (c + 1 + k.1) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, add_zero, hszEq, Fin.val_succ]
      congr 1; refine Finset.sum_congr rfl fun k _ => by congr 1; omega
    have hSumNT : (∑ k : Fin (rem + 1), nTf (c + k.1)) = nT_c + ∑ k : Fin rem, nTf (c + 1 + k.1) := by
      rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, add_zero, hnTEq, Fin.val_succ]
      congr 1; refine Finset.sum_congr rfl fun k _ => by congr 1; omega
    have hProdRem : (∏ k : Fin (rem + 1), valOf ⟨c + k.1, lt_of_lt_of_le (Nat.add_lt_add_left k.2 c) (Nat.le_of_eq hc)⟩) =
        valOf cf * ∏ k : Fin rem, valOf ⟨c + 1 + k.1, by omega⟩ := by
      rw [Fin.prod_univ_succ]; simp only [Fin.val_zero, add_zero, cf, Fin.val_succ]
      congr 1; refine Finset.prod_congr rfl fun k _ => by congr 1; ext; dsimp; omega
    rw [hProdRem]
    have hDist1 : (150 * w + 145) * (sz_c + ∑ k : Fin rem, sz (c + 1 + k.1)) =
        (150 * w + 145) * sz_c + (150 * w + 145) * (∑ k : Fin rem, sz (c + 1 + k.1)) := by ring
    have hDist2 : 140 * (nT_c + ∑ k : Fin rem, nTf (c + 1 + k.1)) =
        140 * nT_c + 140 * (∑ k : Fin rem, nTf (c + 1 + k.1)) := by ring
    obtain ⟨kHS, r2, m2, cp, hkHS, hr2_7, hm2_eq, hm2_14, hm2_15, hcpEq, dHS⟩ := H2.hHeadSize cf regs m hr7 hmP hm13
    have hm2P : memPres SBase batchBufBase mem0 m2 := memPres_of_headSize hmP hm2_eq
    have hm2Batch : ∀ (r : Fin j) (i : Fin ℓ),
        m2 (batchBufBase + r.1 * ℓ + i.1) =
          if packList (N_pkt := N_pkt) (Nat.le_trans (by decide : 1 ≤ 4) hw) (sliceOf pktsOf (slotStart r) (slotLen r)) i
          then BitVec.ofNat w 1 else 0 := fun r i => by
      rw [headSize_keep hm2_eq (Or.inr (by omega))]; exact hmBatch r i
    have hm2_8 : m2 (SBase + 8) = BitVec.ofNat w acc := by rw [headSize_keep hm2_eq (Or.inl (by omega))]; exact hm8
    have hm2_9 : m2 (SBase + 9) = BitVec.ofNat w slot := by rw [headSize_keep hm2_eq (Or.inl (by omega))]; exact hm9
    have hm2_10 : m2 (SBase + 10) = BitVec.ofNat w curPkts := by rw [headSize_keep hm2_eq (Or.inl (by omega))]; exact hm10
    have hm2_11 : m2 (SBase + 11) = BitVec.ofNat w (batchBufBase + slot * ℓ) := by rw [headSize_keep hm2_eq (Or.inl (by omega))]; exact hm11
    have hm2_12 : m2 (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)) := by rw [headSize_keep hm2_eq (Or.inl (by omega))]; exact hm12
    have hm2_13 : m2 (SBase + 13) = BitVec.ofNat w c := by rw [headSize_keep hm2_eq (Or.inl (by omega))]; exact hm13
    by_cases hFit : curPkts + sz_c ≤ N_pkt
    · have hrf : remFlushes j N_pkt sz (rem + 1) c slot curPkts = remFlushes j N_pkt sz rem (c + 1) slot (curPkts + sz_c) := by
        simp [remFlushes, hszEq, hFit]
      let remNeed := (150 * w + 145) * (∑ k : Fin rem, sz (c + 1 + k.1)) +
        140 * (∑ k : Fin rem, nTf (c + 1 + k.1)) + 330 * rem +
        (remFlushes j N_pkt sz rem (c + 1) slot (curPkts + sz_c) + 1) * flushCost + tailCost
      exact phase4_succ_fit p hw hSBaseLe hNpktMul Sim accFlag mem0 pktsOf nTOf valOf hPkts9 H2.hBinFit H2.hEmit
        cf slot curPkts acc kHS fuel hslot hFit slotStart slotLen hBndS hLenS hCurStart hCurLen hEmptyAfter
        regs r2 m m2 hr2_7 hm2P hm2_8 hm2_9 hm2_10 hm2_11 hm2_12 hm2_13 (by rw [hm2_14, hcpEq]) hm2_15 hm2Batch
        dHS hkHS (∏ k : Fin rem, valOf ⟨c + 1 + k.1, by omega⟩) remNeed
        (by rw [hSumSz, hSumNT, hrf, hDist1, hDist2] at hfuel; dsimp only [remNeed, sz_c, nT_c] at hfuel ⊢; omega)
        (fun sL' hBS' _ hLS' hCS' hCL' hEA' r4 m4 hr4 hm4P h8 h9 h10 h11 h12 h13 hB f' hf' =>
          ih (c + 1) slot (curPkts + sz_c) acc (by omega) hslot hFit hAcc slotStart sL' hBS' hLS' hCS' hCL' hEA'
            r4 m4 hr4 hm4P h8 h9 h10 h11 h12 h13 hB f' hf')
    · by_cases hNextSlot : slot + 1 < j
      · have hrf : remFlushes j N_pkt sz (rem + 1) c slot curPkts = remFlushes j N_pkt sz rem (c + 1) (slot + 1) sz_c := by
          simp [remFlushes, hszEq, hFit, hNextSlot]
        let remNeed := (150 * w + 145) * (∑ k : Fin rem, sz (c + 1 + k.1)) +
          140 * (∑ k : Fin rem, nTf (c + 1 + k.1)) + 330 * rem +
          (remFlushes j N_pkt sz rem (c + 1) (slot + 1) sz_c + 1) * flushCost + tailCost
        exact phase4_succ_next p hw hSBaseLe hNpktMul Sim accFlag mem0 pktsOf nTOf valOf hPkts9 H2.hBinNext H2.hEmit
          cf slot curPkts acc kHS fuel hCurLe (hPktsLeN cf) (by omega) hNextSlot slotStart slotLen hBndS hLenS hEmptyAfter
          regs r2 m m2 hr2_7 hm2P hm2_8 hm2_9 hm2_10 hm2_11 hm2_13 (by rw [hm2_14, hcpEq]) hm2_15 hm2Batch
          dHS hkHS (∏ k : Fin rem, valOf ⟨c + 1 + k.1, by omega⟩) remNeed
          (by rw [hSumSz, hSumNT, hrf, hDist1, hDist2] at hfuel; dsimp only [remNeed, sz_c, nT_c] at hfuel ⊢; omega)
          (fun sS1 sL' hBS' _ _ hLS' hCS' hCL' hEA' r4 m4 hr4 hm4P h8 h9 h10 h11 h12 h13 hB f' hf' =>
            ih (c + 1) (slot + 1) sz_c acc (by omega) hNextSlot (hPktsLeN cf) hAcc sS1 sL' hBS' hLS' hCS' hCL' hEA'
              r4 m4 hr4 hm4P h8 h9 h10 h11 h12 h13 hB f' hf')
      · have hrf : remFlushes j N_pkt sz (rem + 1) c slot curPkts = remFlushes j N_pkt sz rem (c + 1) 0 sz_c + 1 := by
          simp [remFlushes, hszEq, hFit, hNextSlot]
        have hFlushAdd : (remFlushes j N_pkt sz rem (c + 1) 0 sz_c + 1 + 1) * flushCost =
            (remFlushes j N_pkt sz rem (c + 1) 0 sz_c + 1) * flushCost + flushCost := by ring
        let remNeed := (150 * w + 145) * (∑ k : Fin rem, sz (c + 1 + k.1)) +
          140 * (∑ k : Fin rem, nTf (c + 1 + k.1)) + 330 * rem +
          (remFlushes j N_pkt sz rem (c + 1) 0 sz_c + 1) * flushCost + tailCost
        exact phase4_succ_flush p hw hj hSBaseLe hNpktMul Sim accFlag mem0 pktsOf nTOf valOf hPkts9 H1.hP5Mid H2.hBinFlush H2.hBinAfter H2.hEmit
          cf slot curPkts acc kHS fuel hCurLe hAcc (hPktsLeN cf) (by omega) (by omega) slotStart slotLen hBndS hLenS
          regs r2 m m2 hr2_7 hm2P hm2_8 hm2_9 hm2_10 hm2_13 (by rw [hm2_14, hcpEq]) hm2_15 hm2Batch
          dHS hkHS (∏ k : Fin rem, valOf ⟨c + 1 + k.1, by omega⟩) remNeed
          (by rw [hSumSz, hSumNT, hrf, hDist1, hDist2, hFlushAdd] at hfuel
              dsimp only [remNeed, flushCost, sz_c, nT_c] at hfuel ⊢
              exact le_trans (le_of_eq (by ring)) hfuel)
          (fun acc' hacc' sL' hBS' _ hLS' hCS' hCL' hEA' r6 m6 hr6 hm6P h8 h9 h10 h11 h12 h13 hB f' hf' =>
            ih (c + 1) 0 sz_c acc' (by omega) (by omega) (hPktsLeN cf) hacc' (fun _ => c) sL' hBS' hLS' hCS' hCL' hEA'
              r6 m6 hr6 hm6P h8 h9 h10 h11 h12 h13 hB f' hf')

private noncomputable def gMkDiag : RAMProgram → RAMProgram :=
  Classical.choose SimpleOmega94.speedup_ram_shell
private noncomputable def gWrapSim : RAMProgram → (ℕ → ℕ → ℕ → RAMProgram) → ℕ → ℕ → RAMProgram :=
  Classical.choose (Classical.choose_spec SimpleOmega94.speedup_ram_shell)
private noncomputable def gFindAnchor : ℕ → RAMProgram :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_shell))
private noncomputable def gZeroLoop : ℕ → RAMProgram :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_shell)))
private noncomputable def gEmitPkt : ℕ → RAMProgram :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_shell))))
private noncomputable def gPhase3 : (ℕ → RAMProgram) → (ℕ → RAMProgram) → ℕ → RAMProgram :=
  Classical.choose SimpleOmega94.speedup_ram_p3
private noncomputable def gPhase4Head : ℕ → ℕ → ℕ → RAMProgram :=
  Classical.choose SimpleOmega94.speedup_ram_p4a
private noncomputable def gPhase4Size : ℕ → RAMProgram :=
  Classical.choose (Classical.choose_spec SimpleOmega94.speedup_ram_p4a)
private noncomputable def gPhase4Bin : ℕ → ℕ → RAMProgram :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_p4a))
private noncomputable def gPhase4Pre : (ℕ → RAMProgram) → ℕ → RAMProgram :=
  Classical.choose SimpleOmega94.speedup_ram_p4b
private noncomputable def gPhase4Att : (ℕ → RAMProgram) → ℕ → ℕ → RAMProgram :=
  Classical.choose SimpleOmega94.speedup_ram_p4c

private lemma gHeadEmptyFlushHooks
    {w j N_pkt nC SBase batchBufBase pc4 pc5 pc6 : ℕ}
    (hw : 4 ≤ w) (hSBaseLt : SBase + 32 < 2 ^ w) (hSBaseLeBB : SBase + 32 ≤ batchBufBase)
    (hNCLt : nC < 2 ^ w) (hjNpktLt : j + N_pkt ≤ 2 ^ w)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (hAtP4H : progAt Sim pc4 (gPhase4Head pc4 pc5 pc6))
    (hm0_1 : mem0 (SBase + 1) = BitVec.ofNat w nC) :
    (∀ (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 13) = BitVec.ofNat w nC → m (SBase + 9) = BitVec.ofNat w 0 → m (SBase + 10) = BitVec.ofNat w 0 →
      ∃ k r', k ≤ 19 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc6, regs := r', mem := m, halted := false, accepted := accFlag }) ∧
    (∀ (slot curPkts : ℕ) (_hPos : 0 < slot + curPkts) (_hSl : slot < j) (_hCp : curPkts ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 13) = BitVec.ofNat w nC → m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts →
      ∃ k r', k ≤ 21 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc5, regs := r', mem := Function.update m (SBase + 19) (BitVec.ofNat w 1), halted := false, accepted := accFlag }) := by
  obtain ⟨_, _, _, _, hP4H_empty, hP4H_flush, _, _, _, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_p4a))
  refine ⟨?_, ?_⟩
  · intro regs m hr7 hmP hm13 hm9 hm10
    obtain ⟨r', hr', d⟩ := hP4H_empty (by omega) (SBase := SBase) (numCells := nC) hAtP4H hSBaseLt hNCLt
      { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
      hr7 hm13 ((hmP (SBase + 1) (by omega) (by omega)).trans hm0_1) hm9 hm10
    obtain ⟨k19, hk19⟩ : ∃ k : ℕ, k = 19 := ⟨19, rfl⟩
    rw [← hk19] at d
    exact ⟨k19, r', by omega, hr', detExec_cast d rfl rfl⟩
  · intro slot curPkts hPos hSl hCp regs m hr7 hmP hm13 hm9 hm10
    obtain ⟨r', hr', d⟩ := hP4H_flush (by omega) (SBase := SBase) (numCells := nC) (slot := slot) (curPkts := curPkts)
      hAtP4H hSBaseLt hNCLt hPos (by omega)
      { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
      hr7 hm13 ((hmP (SBase + 1) (by omega) (by omega)).trans hm0_1) hm9 hm10
    obtain ⟨k21, hk21⟩ : ∃ k : ℕ, k = 21 := ⟨21, rfl⟩
    rw [← hk21] at d
    exact ⟨k21, r', by omega, hr', detExec_cast d rfl rfl⟩

private lemma gMkMidLen (pc3 pc5 pc6 : ℕ) :
    (gPhase3 gFindAnchor gZeroLoop pc3 ++
      (gPhase4Head (pc3 + 186) pc5 pc6 ++
      (gPhase4Size (pc3 + 186 + 32) ++
      (gPhase4Bin (pc3 + 186 + 200) pc5 ++
      (gPhase4Pre gEmitPkt (pc3 + 186 + 272) ++
      gPhase4Att gEmitPkt (pc3 + 186 + 744) (pc3 + 186)))))).length = 1189 := by
  obtain ⟨_, hFALen, _, hZLLen, _, hEPLen, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_shell))))
  obtain ⟨hP3Len, _⟩ := Classical.choose_spec SimpleOmega94.speedup_ram_p3
  obtain ⟨hP4HLen, hP4SLen, hP4BLen, _, _, _, _, _, _, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_p4a))
  obtain ⟨hP4PreLen, _⟩ := Classical.choose_spec SimpleOmega94.speedup_ram_p4b
  obtain ⟨hP4AttLen, _⟩ := Classical.choose_spec SimpleOmega94.speedup_ram_p4c
  dsimp only [gPhase3, gFindAnchor, gZeroLoop, gPhase4Head, gPhase4Size, gPhase4Bin, gPhase4Pre, gPhase4Att, gEmitPkt]
  simp only [List.length_append, hP3Len _ _ hFALen hZLLen, hP4HLen, hP4SLen, hP4BLen,
    hP4PreLen _ hEPLen, hP4AttLen _ hEPLen]

private lemma gHeadSizeHook
    {w nC nOuter H s_exp ν R memBound SBase batchBufBase outerWPtr cellRecPtr pc4 pc5 pc6 : ℕ}
    (hw : 4 ≤ w) (hsν : s_exp < ν) (hνw : ν < w)
    (hSBaseMem : memBound + 19 ≤ SBase)
    (hOuterWPtrLe : outerWPtr + nOuter ≤ memBound)
    (hCellRecPtrLe : cellRecPtr + nC ≤ memBound)
    (hSBaseLt : SBase + 32 < 2 ^ w)
    (hSBaseLeBB : SBase + 32 ≤ batchBufBase)
    (hHw : H < 2 ^ w) (hNCLt : nC < 2 ^ w)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 memH3 : ℕ → BitVec w)
    (outerW : Fin nOuter → ℕ)
    (hOuterWBound : ∀ b : Fin nOuter, outerW b < 2 ^ w)
    (nO nA nI nT : Fin nC → ℕ)
    (origList : ∀ c : Fin nC, Fin (nO c) → Fin H × (Fin (ν - s_exp) → Bool))
    (att : ∀ c : Fin nC, Fin (nT c) → Fin 7 → ℕ)
    (hAtt5 : ∀ c j', att c j' 5 ≤ 1)
    (hAtt6 : ∀ c j', att c j' 5 = 1 → att c j' 6 < nOuter)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w))
    (hPktsLen : ∀ c : Fin nC, (pktsOf c).length =
      (∑ q : Fin (nO c), (1 + if (origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R then 2 ^ s_exp else 0)) +
      nA c + nI c +
      (∑ j' : Fin (nT c), if att c j' 5 = 0 then 1 else
        let b := att c j' 6
        let aw := if hb : b < nOuter then outerW ⟨b, hb⟩ else 0
        (aw + w - 1) / w))
    (hAtP4H : progAt Sim pc4 (gPhase4Head pc4 pc5 pc6))
    (hAtP4S : progAt Sim (pc4 + 32) (gPhase4Size (pc4 + 32)))
    (hm0_0 : mem0 (SBase + 0) = BitVec.ofNat w memBound)
    (hm0_1 : mem0 (SBase + 1) = BitVec.ofNat w nC)
    (hm0_3 : mem0 (SBase + 3) = BitVec.ofNat w outerWPtr)
    (hm0_4 : mem0 (SBase + 4) = BitVec.ofNat w cellRecPtr)
    (hMem0CP : (mem0 (SBase + 4)).toNat = cellRecPtr)
    (hm0_pres : ∀ a < SBase, mem0 a = memH3 a)
    (hTape4 : mem0 (memBound + 4) = BitVec.ofNat w s_exp)
    (hTape5 : mem0 (memBound + 5) = BitVec.ofNat w (2 ^ s_exp))
    (hTape6 : mem0 (memBound + 6) = BitVec.ofNat w (min R (2 ^ ν)))
    (hTape7 : mem0 (memBound + 7) = BitVec.ofNat w w)
    (hOuterWMem : ∀ b : Fin nOuter, memH3 (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (hCellRec : ∀ c : Fin nC,
      let cp := (memH3 (cellRecPtr + c.1)).toNat
      cp + 4 + 2 * nO c + nA c + nI c + 7 * nT c ≤ memBound ∧
      memH3 (cp + 0) = BitVec.ofNat w (nO c) ∧
      memH3 (cp + 1) = BitVec.ofNat w (nA c) ∧
      memH3 (cp + 2) = BitVec.ofNat w (nI c) ∧
      memH3 (cp + 3) = BitVec.ofNat w (nT c) ∧
      (∀ q : Fin (nO c),
        memH3 (cp + 4 + 2 * q.1) = BitVec.ofNat w (origList c q).1.1 ∧
        memH3 (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (bitsToNat (origList c q).2)) ∧
      (∀ j' : Fin (nT c),
        memH3 (cp + 4 + 2 * nO c + nA c + nI c + 7 * j'.1 + 5) = BitVec.ofNat w (att c j' 5) ∧
        memH3 (cp + 4 + 2 * nO c + nA c + nI c + 7 * j'.1 + 6) = BitVec.ofNat w (att c j' 6))) :
    ∀ (c : Fin nC) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 13) = BitVec.ofNat w c.1 →
      ∃ k r' m' cp,
        k ≤ 60 * (pktsOf c).length + 60 * nT c + 85 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        (∀ a, a ≠ SBase + 14 → a ≠ SBase + 15 → a ≠ SBase + 16 → a ≠ SBase + 17 → a ≠ SBase + 20 → m' a = m a) ∧
        m' (SBase + 14) = BitVec.ofNat w cp ∧
        m' (SBase + 15) = BitVec.ofNat w (pktsOf c).length ∧
        cp = (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat ∧
        DetExec Sim k { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4 + 200, regs := r', mem := m', halted := false, accepted := accFlag } := by
  obtain ⟨_, _, _, hP4H_lt, _, _, hP4Size, _, _, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_p4a))
  intro c regs m hr7 hmP hm13
  have hCR := hCellRec c
  let cp := (memH3 (cellRecPtr + c.1)).toNat
  have hCRLe : cp + 4 + 2 * nO c + nA c + nI c + 7 * nT c ≤ memBound := hCR.1
  have hcpEq0 : cp = (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat := by
    rw [hMem0CP, hm0_pres (cellRecPtr + c.1) (by have := c.2; omega)]
  have hmH3 : ∀ {m' : ℕ → BitVec w}, memPres SBase batchBufBase mem0 m' → ∀ a < memBound, m' a = memH3 a :=
    fun hm' a ha => by rw [hm' a (by omega) (by omega), hm0_pres a (by omega)]
  have hmS : ∀ {m' : ℕ → BitVec w}, memPres SBase batchBufBase mem0 m' → ∀ i < 8, m' (SBase + i) = mem0 (SBase + i) :=
    fun hm' i hi => hm' (SBase + i) (by omega) (by omega)
  obtain ⟨r1, hr1_7, dHead⟩ := hP4H_lt (SBase := SBase) (c := c.1) (numCells := nC) (cellRecPtr := cellRecPtr) (cp := cp)
    hAtP4H hSBaseLt c.2 hNCLt (by have := c.2; omega)
    { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
    hr7 hm13 ((hmS hmP 1 (by decide)).trans hm0_1) ((hmS hmP 4 (by decide)).trans hm0_4)
    ((hmH3 hmP (cellRecPtr + c.1) (by have := c.2; omega)).trans (BitVec.eq_of_toNat_eq (by simp [cp])))
  let m1 := Function.update m (SBase + 14) (BitVec.ofNat w cp)
  have hm1P : memPres SBase batchBufBase mem0 m1 := fun a ha hnot => by
    simp [m1, show a ≠ SBase + 14 by omega, hmP a ha hnot]
  obtain ⟨kSz, r2, m2, hkSz, hr2_7, hm2_15, hm2_eq, dSize⟩ :=
    hP4Size hw (SBase := SBase) (memBound := memBound) (s_exp := s_exp) (ν := ν) (R := R)
      (outerWPtr := outerWPtr) (cp := cp) hsν hνw outerW
      (fun q => (origList c q).1.1) (fun q => bitsToNat (origList c q).2)
      (fun q => lt_trans (origList c q).1.2 hHw) (fun q => bitsToNat_lt _)
      (fun j' => att c j' 5) (fun j' => att c j' 6)
      (hAtt5 c) (hAtt6 c) hAtP4S hSBaseMem hOuterWPtrLe hCRLe hSBaseLt hOuterWBound
      { pc := pc4 + 32, regs := r1, mem := m1, halted := false, accepted := accFlag } rfl rfl
      hr1_7 ((hmS hm1P 0 (by decide)).trans hm0_0) ((hmS hm1P 3 (by decide)).trans hm0_3)
      (by dsimp only; simp [m1])
      ((hm1P (memBound + 4) (by omega) (by omega)).trans hTape4)
      ((hm1P (memBound + 5) (by omega) (by omega)).trans hTape5)
      ((hm1P (memBound + 6) (by omega) (by omega)).trans hTape6)
      ((hm1P (memBound + 7) (by omega) (by omega)).trans hTape7)
      ((hmH3 hm1P (cp + 0) (by omega)).trans hCR.2.1)
      ((hmH3 hm1P (cp + 1) (by omega)).trans hCR.2.2.1)
      ((hmH3 hm1P (cp + 2) (by omega)).trans hCR.2.2.2.1)
      ((hmH3 hm1P (cp + 3) (by omega)).trans hCR.2.2.2.2.1)
      (fun q => ⟨(hmH3 hm1P _ (by have := q.2; omega)).trans (hCR.2.2.2.2.2.1 q).1,
                 (hmH3 hm1P _ (by have := q.2; omega)).trans (hCR.2.2.2.2.2.1 q).2⟩)
      (fun j' => ⟨(hmH3 hm1P _ (by have := j'.2; omega)).trans (hCR.2.2.2.2.2.2 j').1,
                  (hmH3 hm1P _ (by have := j'.2; omega)).trans (hCR.2.2.2.2.2.2 j').2⟩)
      (fun b => (hmH3 hm1P _ (by have := b.2; omega)).trans (hOuterWMem b))
  obtain ⟨k15, hk15⟩ : ∃ k : ℕ, k = 15 := ⟨15, rfl⟩
  rw [← hk15] at dHead
  have hDet1 : DetExec Sim k15 { pc := pc4, regs := regs, mem := m, halted := false, accepted := accFlag }
      { pc := pc4 + 32, regs := r1, mem := m1, halted := false, accepted := accFlag } :=
    detExec_cast dHead rfl rfl
  have hDet2 : DetExec Sim kSz { pc := pc4 + 32, regs := r1, mem := m1, halted := false, accepted := accFlag }
      { pc := pc4 + 200, regs := r2, mem := m2, halted := false, accepted := accFlag } :=
    detExec_cast dSize rfl (ramState_pc_eq (by omega))
  exact ⟨k15 + kSz, r2, m2, cp, by rw [hPktsLen c]; omega,
    hr2_7, fun a h14 h15 h16 h17 h20 => by rw [hm2_eq a h15 h16 h17 h20]; simp [m1, h14],
    by rw [hm2_eq (SBase + 14) (by omega) (by omega) (by omega) (by omega)]; simp [m1],
    by rw [hPktsLen c]; exact hm2_15, hcpEq0, hDet1.trans hDet2⟩

private lemma gBinHooks
    {w ℓ j N_pkt memBound SBase batchBufBase pc4 pc5 : ℕ}
    (hw : 4 ≤ w) (hSBaseMem : memBound + 19 ≤ SBase)
    (hSBaseLt : SBase + 32 < 2 ^ w) (hSBaseLeBB : SBase + 32 ≤ batchBufBase)
    (hNpHalf : 2 * N_pkt < 2 ^ w) (hjw : j < 2 ^ w)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 : ℕ → BitVec w)
    (hAtP4B : progAt Sim (pc4 + 200) (gPhase4Bin (pc4 + 200) pc5))
    (hm0_0 : mem0 (SBase + 0) = BitVec.ofNat w memBound)
    (hm0_6 : mem0 (SBase + 6) = BitVec.ofNat w batchBufBase)
    (hTape8 : mem0 (memBound + 8) = BitVec.ofNat w ℓ)
    (hTape9 : mem0 (memBound + 9) = BitVec.ofNat w N_pkt)
    (hTape10 : mem0 (memBound + 10) = BitVec.ofNat w j) :
    (∀ (curPkts sz_c : ℕ) (_hFit : curPkts + sz_c ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 10) = BitVec.ofNat w curPkts → m (SBase + 15) = BitVec.ofNat w sz_c →
      ∃ k r', k ≤ 15 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4 + 272, regs := r', mem := m, halted := false, accepted := accFlag }) ∧
    (∀ (curPkts sz_c slot chunkBase : ℕ) (_hGt : N_pkt < curPkts + sz_c) (_hCur : curPkts ≤ N_pkt)
      (_hSz : sz_c ≤ N_pkt) (_hNext : slot + 1 < j) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts →
      m (SBase + 11) = BitVec.ofNat w chunkBase → m (SBase + 15) = BitVec.ofNat w sz_c →
      ∃ k r', k ≤ 46 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4 + 272, regs := r', halted := false, accepted := accFlag,
            mem := fun a =>
              if a = SBase + 9 then BitVec.ofNat w (slot + 1)
              else if a = SBase + 10 then BitVec.ofNat w 0
              else if a = SBase + 11 then BitVec.ofNat w (chunkBase + ℓ)
              else if a = SBase + 12 then BitVec.ofNat w (chunkBase + ℓ)
              else m a }) ∧
    (∀ (curPkts sz_c slot : ℕ) (_hGt : N_pkt < curPkts + sz_c) (_hCur : curPkts ≤ N_pkt)
      (_hSz : sz_c ≤ N_pkt) (_hLast : slot + 1 = j) (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 9) = BitVec.ofNat w slot → m (SBase + 10) = BitVec.ofNat w curPkts → m (SBase + 15) = BitVec.ofNat w sz_c →
      ∃ k r', k ≤ 29 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc5, regs := r', mem := Function.update m (SBase + 19) (BitVec.ofNat w 0), halted := false, accepted := accFlag }) ∧
    (∀ (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      ∃ k r', k ≤ 16 ∧ r' 7 = BitVec.ofNat w SBase ∧
        DetExec Sim k { pc := pc4 + 256, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4 + 272, regs := r', halted := false, accepted := accFlag,
            mem := fun a =>
              if a = SBase + 9 then BitVec.ofNat w 0
              else if a = SBase + 10 then BitVec.ofNat w 0
              else if a = SBase + 11 then BitVec.ofNat w batchBufBase
              else if a = SBase + 12 then BitVec.ofNat w batchBufBase
              else m a }) := by
  obtain ⟨_, _, _, _, _, _, _, hP4B_fit, hP4B_next, hP4B_flush, hP4B_after⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_p4a))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro curPkts sz_c hFit regs m hr7 hmP hm10 hm15
    obtain ⟨r', hr', d⟩ := hP4B_fit (by omega) (SBase := SBase) (memBound := memBound) (curPkts := curPkts) (sz_c := sz_c) (N_pkt := N_pkt)
      hAtP4B hSBaseMem hSBaseLt hFit (by omega)
      { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
      hr7 ((hmP SBase (by omega) (by omega)).trans hm0_0) hm10 hm15
      ((hmP (memBound + 9) (by omega) (by omega)).trans hTape9)
    obtain ⟨k15, hk15⟩ : ∃ k : ℕ, k = 15 := ⟨15, rfl⟩
    rw [← hk15] at d
    exact ⟨k15, r', by omega, hr', detExec_cast d rfl (ramState_pc_eq (by omega))⟩
  · intro curPkts sz_c slot chunkBase hGt hCur hSz hNext regs m hr7 hmP hm9 hm10 hm11 hm15
    obtain ⟨r', hr', d⟩ := hP4B_next (by omega) (SBase := SBase) (memBound := memBound) (curPkts := curPkts) (sz_c := sz_c) (N_pkt := N_pkt)
      (slot := slot) (j := j) (chunkBase := chunkBase) (ℓ := ℓ)
      hAtP4B hSBaseMem hSBaseLt hGt (by omega) hNext hjw
      { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
      hr7 ((hmP SBase (by omega) (by omega)).trans hm0_0) hm9 hm10 hm11 hm15
      ((hmP (memBound + 8) (by omega) (by omega)).trans hTape8)
      ((hmP (memBound + 9) (by omega) (by omega)).trans hTape9)
      ((hmP (memBound + 10) (by omega) (by omega)).trans hTape10)
    obtain ⟨k46, hk46⟩ : ∃ k : ℕ, k = 46 := ⟨46, rfl⟩
    rw [← hk46] at d
    exact ⟨k46, r', by omega, hr', detExec_cast d rfl (ramState_pc_eq (by omega))⟩
  · intro curPkts sz_c slot hGt hCur hSz hLast regs m hr7 hmP hm9 hm10 hm15
    obtain ⟨r', hr', d⟩ := hP4B_flush (by omega) (SBase := SBase) (memBound := memBound) (curPkts := curPkts) (sz_c := sz_c) (N_pkt := N_pkt)
      (slot := slot) (j := j)
      hAtP4B hSBaseMem hSBaseLt hGt (by omega) hLast hjw
      { pc := pc4 + 200, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
      hr7 ((hmP SBase (by omega) (by omega)).trans hm0_0) hm9 hm10 hm15
      ((hmP (memBound + 9) (by omega) (by omega)).trans hTape9)
      ((hmP (memBound + 10) (by omega) (by omega)).trans hTape10)
    obtain ⟨k29, hk29⟩ : ∃ k : ℕ, k = 29 := ⟨29, rfl⟩
    rw [← hk29] at d
    exact ⟨k29, r', by omega, hr', detExec_cast d rfl rfl⟩
  · intro regs m hr7 hmP
    obtain ⟨r', hr', d⟩ := hP4B_after (SBase := SBase) (batchBufBase := batchBufBase) hAtP4B hSBaseLt
      { pc := pc4 + 256, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
      hr7 ((hmP (SBase + 6) (by omega) (by omega)).trans hm0_6)
    obtain ⟨k16, hk16⟩ : ∃ k : ℕ, k = 16 := ⟨16, rfl⟩
    rw [← hk16] at d
    exact ⟨k16, r', by omega, hr', detExec_cast d rfl (ramState_pc_eq (by omega))⟩

private lemma gEmitHook
    {w ℓ j N_pkt nC nOuter H s_exp ν R R_D memBound SBase batchBufBase ζBufBase outerWPtr cellRecPtr pc4 : ℕ}
    (hw : 4 ≤ w) (hsν : s_exp < ν) (hνw : ν < w) (hRD20 : 20 ≤ R_D) (hRDR : R_D ≤ R)
    (hSBaseMem : memBound + 19 ≤ SBase) (hSBaseRD : memBound + R_D ≤ SBase)
    (hOuterWPtrLe : outerWPtr + nOuter ≤ memBound) (hCellRecPtrLe : cellRecPtr + nC ≤ memBound)
    (_hSBaseLt : SBase + 32 < 2 ^ w) (hSBaseLeBB : SBase + 32 ≤ batchBufBase)
    (outerW : Fin nOuter → ℕ)
    (hζBuf : ζBufBase = SBase + 32 + nOuter)
    (hBB : batchBufBase = ζBufBase + ∑ i : Fin nOuter, if i.1 < nOuter then (outerW i + w - 1) / w else 0)
    (hBatchEnd : batchBufBase + j * ℓ < 2 ^ w)
    (hNpktMul : N_pkt * (10 * w) ≤ ℓ) (hNpktLt : N_pkt < 2 ^ w) (hHw : H < 2 ^ w) (_hNCLt : nC < 2 ^ w)
    (Sim : RAMProgram) (accFlag : Bool) (mem0 memH3 D : ℕ → BitVec w)
    (hDZero : ∀ a, R_D ≤ a → D a = 0)
    (ζ : (b : Fin nOuter) → Fin (outerW b) → Bool)
    (nO nA nI nT : Fin nC → ℕ)
    (origList : ∀ c : Fin nC, Fin (nO c) → Fin H × (Fin (ν - s_exp) → Bool))
    (auxType : ∀ c : Fin nC, Fin (nA c) → ℕ)
    (intW : ∀ c : Fin nC, Fin (nI c) → ℕ)
    (att : ∀ c : Fin nC, Fin (nT c) → Fin 7 → ℕ)
    (hAttBnd : ∀ c j', att c j' 5 ≤ 1 ∧ (att c j' 5 = 0 → att c j' 6 < nI c) ∧
      (att c j' 5 = 1 → att c j' 6 < nOuter) ∧ (∀ f : Fin 7, att c j' f < 2 ^ w) ∧
      att c j' 4 + (if h : att c j' 5 = 1 ∧ att c j' 6 < nOuter then outerW ⟨att c j' 6, h.2⟩ else 0) < 2 ^ w)
    (pktsOf : Fin nC → List (Fin 10 → BitVec w))
    (hPktEq : ∀ c : Fin nC, pktsOf c =
      (((List.ofFn fun q : Fin (nO c) =>
        let hasD : Bool := decide ((origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R)
        mkPkt w 1 c.1 q.1 (origList c q).1.1 (bitsToNat (origList c q).2) (if hasD then 1 else 0) 0 0 0 ::
          if hasD then List.ofFn fun row : Fin (2 ^ s_exp) =>
            mkPkt w 2 0 0 0 0 0 0 0
              (if bitsToNat (origList c q).2 * 2 ^ s_exp + row.1 < R then D (bitsToNat (origList c q).2 * 2 ^ s_exp + row.1) else 0)
          else []).flatten) ++
      (List.ofFn fun a : Fin (nA c) => mkPkt w 3 c.1 a.1 (auxType c a) 0 0 0 0 0) ++
      (List.ofFn fun b : Fin (nI c) => mkPkt w 6 c.1 b.1 (intW c b) 0 0 0 0 0)) ++
      (List.ofFn fun j' : Fin (nT c) =>
        if att c j' 5 = 0 then
          let b := att c j' 6
          let iw := if hb : b < nI c then intW c ⟨b, hb⟩ else 0
          [mkPkt w 4 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4) b (BitVec.ofNat w iw)]
        else
          let b := att c j' 6
          let aw := if hb : b < nOuter then outerW ⟨b, hb⟩ else 0
          let numSub := (aw + w - 1) / w
          List.ofFn fun s : Fin numSub =>
            let subLen := min w (aw - s.1 * w)
            let ζWord : BitVec w := BitVec.ofNat w
              (∑ off : Fin subLen,
                if hb : b < nOuter then
                  if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                    if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                  else 0
                else 0)
            mkPkt w 5 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4 + s.1 * w) subLen ζWord).flatten)
    (hAtP4Pre : progAt Sim (pc4 + 272) (gPhase4Pre gEmitPkt (pc4 + 272)))
    (hAtP4Att : progAt Sim (pc4 + 744) (gPhase4Att gEmitPkt (pc4 + 744) pc4))
    (hm0_0 : mem0 (SBase + 0) = BitVec.ofNat w memBound)
    (hm0_3 : mem0 (SBase + 3) = BitVec.ofNat w outerWPtr)
    (hm0_5 : mem0 (SBase + 5) = BitVec.ofNat w ζBufBase)
    (hMem0CP : (mem0 (SBase + 4)).toNat = cellRecPtr)
    (hm0_pres : ∀ a < SBase, mem0 a = memH3 a)
    (hm0_tape : ∀ a < R_D, mem0 (memBound + a) = D a)
    (hD0 : D 0 = BitVec.ofNat w R_D)
    (hD4 : D 4 = BitVec.ofNat w s_exp)
    (hD5 : D 5 = BitVec.ofNat w (2 ^ s_exp))
    (hD6 : D 6 = BitVec.ofNat w (min R (2 ^ ν)))
    (hD7 : D 7 = BitVec.ofNat w w)
    (hD18 : D 18 = BitVec.ofNat w (w - 1))
    (hOuterWMem : ∀ b : Fin nOuter, memH3 (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (hm0_off : ∀ b : Fin nOuter, mem0 (SBase + 32 + b.1) = BitVec.ofNat w (∑ i : Fin nOuter, if i.1 < b.1 then (outerW i + w - 1) / w else 0))
    (hm0_Z : ∀ (b : Fin nOuter) (s : Fin ((outerW b + w - 1) / w)),
      mem0 (ζBufBase + (∑ i : Fin nOuter, if i.1 < b.1 then (outerW i + w - 1) / w else 0) + s.1) =
        BitVec.ofNat w (∑ off : Fin (min w (outerW b - s.1 * w)),
          if hoff : s.1 * w + off.1 < outerW b then if ζ b ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0 else 0))
    (hCellRec : ∀ c : Fin nC,
      let cp := (memH3 (cellRecPtr + c.1)).toNat
      cp + 4 + 2 * nO c + nA c + nI c + 7 * nT c ≤ memBound ∧
      memH3 (cp + 0) = BitVec.ofNat w (nO c) ∧
      memH3 (cp + 1) = BitVec.ofNat w (nA c) ∧
      memH3 (cp + 2) = BitVec.ofNat w (nI c) ∧
      memH3 (cp + 3) = BitVec.ofNat w (nT c) ∧
      (∀ q : Fin (nO c),
        memH3 (cp + 4 + 2 * q.1) = BitVec.ofNat w (origList c q).1.1 ∧
        memH3 (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (bitsToNat (origList c q).2)) ∧
      (∀ a : Fin (nA c), memH3 (cp + 4 + 2 * nO c + a.1) = BitVec.ofNat w (auxType c a)) ∧
      (∀ b : Fin (nI c), memH3 (cp + 4 + 2 * nO c + nA c + b.1) = BitVec.ofNat w (intW c b)) ∧
      (∀ (j' : Fin (nT c)) (f : Fin 7),
        memH3 (cp + 4 + 2 * nO c + nA c + nI c + 7 * j'.1 + f.1) = BitVec.ofNat w (att c j' f))) :
    ∀ (c : Fin nC) (slot curPkts : ℕ) (_hslot : slot < j)
      (_hFit : curPkts + (pktsOf c).length ≤ N_pkt)
      (regs : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      regs 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 10) = BitVec.ofNat w curPkts →
      m (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + curPkts * (10 * w)) →
      m (SBase + 13) = BitVec.ofNat w c.1 →
      m (SBase + 14) = BitVec.ofNat w (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat →
      ∃ k r' m',
        k ≤ (150 * w + 85) * (pktsOf c).length + 80 * nT c + 150 ∧
        r' 7 = BitVec.ofNat w SBase ∧
        m' (SBase + 10) = BitVec.ofNat w (curPkts + (pktsOf c).length) ∧
        m' (SBase + 12) = BitVec.ofNat w (batchBufBase + slot * ℓ + (curPkts + (pktsOf c).length) * (10 * w)) ∧
        m' (SBase + 13) = BitVec.ofNat w (c.1 + 1) ∧
        (∀ a, a ≠ SBase + 10 → a ≠ SBase + 12 → a ≠ SBase + 13 → ¬ isCellTemp SBase a →
          m' a = emitListMem (batchBufBase + slot * ℓ + curPkts * (10 * w)) (pktsOf c) m a) ∧
        DetExec Sim k { pc := pc4 + 272, regs := regs, mem := m, halted := false, accepted := accFlag }
          { pc := pc4, regs := r', mem := m', halted := false, accepted := accFlag } := by
  obtain ⟨_, _, _, _, _, hEPLen, hEPSpec, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_shell))))
  obtain ⟨_, hP4PreSpec⟩ := Classical.choose_spec SimpleOmega94.speedup_ram_p4b
  obtain ⟨_, hP4AttSpec⟩ := Classical.choose_spec SimpleOmega94.speedup_ram_p4c
  intro c slot curPkts hslot hFit regs m hr7 hmP hm10 hm12 hm13 hm14
  have hCR := hCellRec c
  let cp := (memH3 (cellRecPtr + c.1)).toNat
  let bp := batchBufBase + slot * ℓ + curPkts * (10 * w)
  have hCRLe : cp + 4 + 2 * nO c + nA c + nI c + 7 * nT c ≤ memBound := hCR.1
  have hcpEq0 : (mem0 ((mem0 (SBase + 4)).toNat + c.1)).toNat = cp := by
    rw [hMem0CP, hm0_pres (cellRecPtr + c.1) (by have := c.2; omega)]
  rw [hcpEq0] at hm14
  have hSlotEnd : batchBufBase + slot * ℓ + ℓ ≤ batchBufBase + j * ℓ := by
    have h1 : (slot + 1) * ℓ ≤ j * ℓ := Nat.mul_le_mul_right ℓ (by omega)
    have h2 : (slot + 1) * ℓ = slot * ℓ + ℓ := by ring
    omega
  have hFitBits : (curPkts + (pktsOf c).length) * (10 * w) ≤ ℓ := le_trans (Nat.mul_le_mul_right _ hFit) hNpktMul
  have hmH3 : ∀ {m' : ℕ → BitVec w}, memPres SBase batchBufBase mem0 m' → ∀ a < memBound, m' a = memH3 a :=
    fun hm' a ha => by rw [hm' a (by omega) (by omega), hm0_pres a (by omega)]
  have hmT : ∀ {m' : ℕ → BitVec w}, memPres SBase batchBufBase mem0 m' → ∀ a < R_D, m' (memBound + a) = D a :=
    fun hm' a ha => by rw [hm' (memBound + a) (by omega) (by omega), hm0_tape a ha]
  have hmS : ∀ {m' : ℕ → BitVec w}, memPres SBase batchBufBase mem0 m' → ∀ i < 8, m' (SBase + i) = mem0 (SBase + i) :=
    fun hm' i hi => hm' (SBase + i) (by omega) (by omega)
  let L_pre : List (Fin 10 → BitVec w) :=
    ((List.ofFn fun q : Fin (nO c) =>
      let hasD : Bool := decide ((origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R)
      mkPkt w 1 c.1 q.1 (origList c q).1.1 (bitsToNat (origList c q).2) (if hasD then 1 else 0) 0 0 0 ::
        if hasD then List.ofFn fun row : Fin (2 ^ s_exp) =>
          mkPkt w 2 0 0 0 0 0 0 0
            (if bitsToNat (origList c q).2 * 2 ^ s_exp + row.1 < R then D (bitsToNat (origList c q).2 * 2 ^ s_exp + row.1) else 0)
        else []).flatten) ++
    (List.ofFn fun a : Fin (nA c) => mkPkt w 3 c.1 a.1 (auxType c a) 0 0 0 0 0) ++
    (List.ofFn fun b : Fin (nI c) => mkPkt w 6 c.1 b.1 (intW c b) 0 0 0 0 0)
  let L_att : List (Fin 10 → BitVec w) := (List.ofFn fun j' : Fin (nT c) =>
    if att c j' 5 = 0 then
      let b := att c j' 6
      let iw := if hb : b < nI c then intW c ⟨b, hb⟩ else 0
      [mkPkt w 4 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4) b (BitVec.ofNat w iw)]
    else
      let b := att c j' 6
      let aw := if hb : b < nOuter then outerW ⟨b, hb⟩ else 0
      let numSub := (aw + w - 1) / w
      List.ofFn fun s : Fin numSub =>
        let subLen := min w (aw - s.1 * w)
        let ζWord : BitVec w := BitVec.ofNat w
          (∑ off : Fin subLen,
            if hb : b < nOuter then
              if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
              else 0
            else 0)
        mkPkt w 5 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4 + s.1 * w) subLen ζWord).flatten
  have hPktSplit : pktsOf c = L_pre ++ L_att := hPktEq c
  have hLenSplit : L_pre.length + L_att.length = (pktsOf c).length := by rw [← List.length_append, ← hPktSplit]
  obtain ⟨k1, r1, m1, hk1, hr1_7, hm1_10, hm1_12, hm1_20, hm1_21, hm1_24, hm1_eq, dPre⟩ :=
    hP4PreSpec hw hEPLen (fun hA hD hB hBL hCL s hp hh hr hmb hmw hmwm hmbp hmcu pkt hpkt =>
        hEPSpec hw hA hD hB hBL hCL s hp hh hr hmb hmw hmwm hmbp hmcu pkt hpkt)
      (SBase := SBase) (memBound := memBound) (s_exp := s_exp) (ν := ν) (R := R) (R_D := R_D)
      (cp := cp) (c := c.1) (curPkts := curPkts) (bitPos := bp)
      hsν hνw hRDR D (fun q => (origList c q).1.1) (fun q => bitsToNat (origList c q).2)
      (auxType c) (intW c)
      (fun q => lt_trans (origList c q).1.2 hHw) (fun q => bitsToNat_lt _)
      hAtP4Pre hSBaseMem hSBaseRD (by omega) (by dsimp only [bp]; omega)
      { pc := pc4 + 272, regs := regs, mem := m, halted := false, accepted := accFlag } rfl rfl
      hr7 ((hmS hmP 0 (by decide)).trans hm0_0)
      ((hmT hmP 0 (by omega)).trans hD0) ((hmT hmP 4 (by omega)).trans hD4)
      ((hmT hmP 5 (by omega)).trans hD5) ((hmT hmP 6 (by omega)).trans hD6)
      ((hmT hmP 7 (by omega)).trans hD7) ((hmT hmP 18 (by omega)).trans hD18)
      (fun a ha => hmT hmP a ha) hDZero
      ((hmH3 hmP (cp + 0) (by omega)).trans hCR.2.1)
      ((hmH3 hmP (cp + 1) (by omega)).trans hCR.2.2.1)
      ((hmH3 hmP (cp + 2) (by omega)).trans hCR.2.2.2.1)
      (fun q => ⟨(hmH3 hmP _ (by have := q.2; omega)).trans (hCR.2.2.2.2.2.1 q).1,
                 (hmH3 hmP _ (by have := q.2; omega)).trans (hCR.2.2.2.2.2.1 q).2⟩)
      (fun a => (hmH3 hmP _ (by have := a.2; omega)).trans (hCR.2.2.2.2.2.2.1 a))
      (fun b => (hmH3 hmP _ (by have := b.2; omega)).trans (hCR.2.2.2.2.2.2.2.1 b))
      hm10 hm12 hm13 hm14
      (by change bp + L_pre.length * (10 * w) < 2 ^ w
          have hle1 : (curPkts + L_pre.length) * (10 * w) ≤ ℓ := le_trans (Nat.mul_le_mul_right _ (by omega)) hFitBits
          have hmul : (curPkts + L_pre.length) * (10 * w) = curPkts * (10 * w) + L_pre.length * (10 * w) := by ring
          dsimp only [bp]; omega)
      (by change curPkts + L_pre.length < 2 ^ w; omega)
  have hm1_below : ∀ a, a < batchBufBase → a ≠ SBase + 10 → a ≠ SBase + 12 → ¬ isCellTemp SBase a → m1 a = m a :=
    fun a ha h10 h12 hnt => by
      have h1 : m1 a = emitListMem bp L_pre m a := hm1_eq a h10 h12 hnt
      rw [h1, emitListMem_outside (by dsimp only [bp]; omega)]
  have hm1P : memPres SBase batchBufBase mem0 m1 := fun a ha hnot => by
    rw [hm1_below a ha (by omega) (by omega) (by simp [isCellTemp]; omega)]; exact hmP a ha hnot
  obtain ⟨k2, r2, m2, hk2, hr2_7, hm2_10, hm2_12, hm2_13, hm2_eq, dAtt⟩ :=
    hP4AttSpec hw hEPLen (fun hA hD hB hBL hCL s hp hh hr hmb hmw hmwm hmbp hmcu pkt hpkt =>
        hEPSpec hw hA hD hB hBL hCL s hp hh hr hmb hmw hmwm hmbp hmcu pkt hpkt)
      (SBase := SBase) (memBound := memBound) (outerWPtr := outerWPtr) (ζBufBase := ζBufBase)
      (cp := cp) (intWBase := cp + 4 + 2 * nO c + nA c) (attBase := cp + 4 + 2 * nO c + nA c + nI c)
      (c := c.1) (curPkts := curPkts + L_pre.length) (bitPos := bp + L_pre.length * (10 * w))
      outerW ζ (intW c) (att c) hAtP4Att hSBaseMem
      (by have := c.2; omega) (by omega) (by omega) hOuterWPtrLe (by omega) (by dsimp only [bp]; omega)
      (hAttBnd c)
      { pc := pc4 + 744, regs := r1, mem := m1, halted := false, accepted := accFlag } rfl rfl
      hr1_7 ((hmS hm1P 0 (by decide)).trans hm0_0)
      ((hmT hm1P 7 (by omega)).trans hD7) ((hmT hm1P 18 (by omega)).trans hD18)
      ((hmS hm1P 3 (by decide)).trans hm0_3) ((hmS hm1P 5 (by decide)).trans hm0_5)
      hm1_10 hm1_12
      (by dsimp only; rw [hm1_below (SBase + 13) (by omega) (by omega) (by omega) (by simp [isCellTemp])]; exact hm13)
      (by dsimp only; rw [hm1_below (SBase + 14) (by omega) (by omega) (by omega) (by simp [isCellTemp])]; exact hm14)
      hm1_20 hm1_21 hm1_24
      ((hmH3 hm1P (cp + 3) (by omega)).trans hCR.2.2.2.2.1)
      (fun b => (hmH3 hm1P _ (by have := b.2; omega)).trans (hCR.2.2.2.2.2.2.2.1 b))
      (fun j' f => (hmH3 hm1P _ (by have := j'.2; have := f.2; omega)).trans (hCR.2.2.2.2.2.2.2.2 j' f))
      (fun b => (hmH3 hm1P _ (by have := b.2; omega)).trans (hOuterWMem b))
      (fun b => by dsimp only; rw [hm1P _ (by have := b.2; omega) (by omega)]; exact hm0_off b)
      (fun b s => by
        dsimp only
        have hadd := outerWordOff_add_le w outerW b
        have hs : s.1 < (outerW b + w - 1) / w := s.2
        rw [hm1P _ (by omega) (by omega)]
        exact hm0_Z b s)
      (by change bp + L_pre.length * (10 * w) + L_att.length * (10 * w) < 2 ^ w
          have hmul : (curPkts + (pktsOf c).length) * (10 * w) = curPkts * (10 * w) + L_pre.length * (10 * w) + L_att.length * (10 * w) := by
            rw [← hLenSplit]; ring
          dsimp only [bp]; omega)
      (by change curPkts + L_pre.length + L_att.length < 2 ^ w; omega)
  have hDetPre : DetExec Sim k1 { pc := pc4 + 272, regs := regs, mem := m, halted := false, accepted := accFlag }
      { pc := pc4 + 744, regs := r1, mem := m1, halted := false, accepted := accFlag } :=
    detExec_cast dPre rfl (ramState_pc_eq (by omega))
  have hDetAtt : DetExec Sim k2 { pc := pc4 + 744, regs := r1, mem := m1, halted := false, accepted := accFlag }
      { pc := pc4, regs := r2, mem := m2, halted := false, accepted := accFlag } :=
    detExec_cast dAtt rfl rfl
  have hm2_10' : m2 (SBase + 10) = BitVec.ofNat w (curPkts + L_pre.length + L_att.length) := hm2_10
  have hm2_12' : m2 (SBase + 12) = BitVec.ofNat w (bp + L_pre.length * (10 * w) + L_att.length * (10 * w)) := hm2_12
  refine ⟨k1 + k2, r2, m2, ?_, hr2_7,
    by rw [hm2_10']; congr 1; omega,
    by rw [hm2_12']; congr 1; dsimp only [bp]; rw [← hLenSplit]; ring,
    hm2_13, fun a h10 h12 h13 hnt => ?_, hDetPre.trans hDetAtt⟩
  · change k1 ≤ (150 * w + 85) * L_pre.length + 110 at hk1
    change k2 ≤ (150 * w + 85) * L_att.length + 80 * nT c + 40 at hk2
    have hmul : (150 * w + 85) * (pktsOf c).length = (150 * w + 85) * L_pre.length + (150 * w + 85) * L_att.length := by
      rw [← hLenSplit]; ring
    omega
  · have h2 : m2 a = emitListMem (bp + L_pre.length * (10 * w)) L_att m1 a := hm2_eq a h10 h12 h13 hnt
    have h1 : ∀ a', a' ≠ SBase + 10 → a' ≠ SBase + 12 → ¬ isCellTemp SBase a' → m1 a' = emitListMem bp L_pre m a' := hm1_eq
    rw [h2, hPktSplit, ← emitListMem_append (by omega)]
    exact emitListMem_congr (h1 a h10 h12 hnt)

private lemma gMiddleContract
    (p : ℕ) [Fact (Nat.Prime p)]
    {w ℓ s_exp ν R R_D H j N_pkt nC nOuter memBound SBase pc3 pc5 pc6
     outPtr outerWPtr cellRecPtr C_max O_max W_max P_max remFuel : ℕ}
    (ℬ : TensorNet (ZMod p) (j * ℓ))
    (hw : 4 ≤ w) (hj : 1 ≤ j) (hsν : s_exp < ν) (hνw : ν < w)
    (hRD20 : 20 ≤ R_D) (hRDR : R_D ≤ R)
    (hSBaseEq : SBase = memBound + R_D)
    (hHalf : SBase + 32 + 2 * O_max + W_max + j * ℓ + ℬ.numIntEdges + C_max + 1 < 2 ^ (w - 1))
    (h2pow : 2 ^ w = 2 * 2 ^ (w - 1))
    (hNpktPos : 1 ≤ N_pkt) (hNpktMul : N_pkt * (10 * w) ≤ ℓ)
    (hHw : H < 2 ^ w) (hℓw : ℓ < 2 ^ w) (hjw : j < 2 ^ w)
    (hOutPtrLe : outPtr + 6 ≤ memBound)
    (hOuterWPtrLe : outerWPtr + nOuter ≤ memBound)
    (hCellRecPtrLe : cellRecPtr + nC ≤ memBound)
    (hNCLt : nC ≤ C_max) (hNOuterLt : nOuter ≤ O_max)
    (Sim : RAMProgram) (regs : Fin 8 → BitVec w) (accFlag : Bool)
    (memH3 D : ℕ → BitVec w)
    (hDZero : ∀ a, R_D ≤ a → D a = 0)
    (hD0 : D 0 = BitVec.ofNat w R_D) (hD4 : D 4 = BitVec.ofNat w s_exp)
    (hD5 : D 5 = BitVec.ofNat w (2 ^ s_exp)) (hD6 : D 6 = BitVec.ofNat w (min R (2 ^ ν)))
    (hD7 : D 7 = BitVec.ofNat w w) (hD8 : D 8 = BitVec.ofNat w ℓ)
    (hD9 : D 9 = BitVec.ofNat w N_pkt) (hD10 : D 10 = BitVec.ofNat w j)
    (hD12 : D 12 = BitVec.ofNat w (Nat.clog 2 p)) (hD16 : D 16 = BitVec.ofNat w SBase)
    (hD17 : D 17 = BitVec.ofNat w (j * ℓ)) (hD18 : D 18 = BitVec.ofNat w (w - 1))
    (hMemD : ∀ a < R_D, memH3 (memBound + a) = D a)
    (hMemAnchor : memH3 (2 ^ (w - 1)) = BitVec.ofNat w memBound)
    (hOutPtrEq : outPtr = (memH3 0).toNat)
    (hOuterWPtrEq : outerWPtr = (memH3 (outPtr + 4)).toNat)
    (hCellRecPtrEq : cellRecPtr = (memH3 (outPtr + 5)).toNat)
    (hOut0 : memH3 (outPtr + 0) = BitVec.ofNat w nC)
    (hOut1 : memH3 (outPtr + 1) = BitVec.ofNat w nOuter)
    (outerW : Fin nOuter → ℕ)
    (hSumOuterWLe : (∑ b : Fin nOuter, outerW b) ≤ W_max)
    (hOuterWMem : ∀ b : Fin nOuter, memH3 (outerWPtr + b.1) = BitVec.ofNat w (outerW b))
    (nO nA nI nT : Fin nC → ℕ)
    (origList : ∀ c : Fin nC, Fin (nO c) → Fin H × (Fin (ν - s_exp) → Bool))
    (auxType : ∀ c : Fin nC, Fin (nA c) → ℕ)
    (intW : ∀ c : Fin nC, Fin (nI c) → ℕ)
    (att : ∀ c : Fin nC, Fin (nT c) → Fin 7 → ℕ)
    (cellPktLen : Fin nC → ℕ)
    (hPktLenDef : ∀ c : Fin nC, cellPktLen c =
      (∑ q : Fin (nO c), (1 + if (origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R then 2 ^ s_exp else 0)) +
      nA c + nI c +
      (∑ j' : Fin (nT c), if att c j' 5 = 0 then 1 else
        let b := att c j' 6
        let aw := if hb : b < nOuter then outerW ⟨b, hb⟩ else 0
        (aw + w - 1) / w))
    (hSumPktLe : (∑ c : Fin nC, cellPktLen c) ≤ P_max)
    (hSumAttLe : (∑ c : Fin nC, nT c) ≤ P_max + 2 * O_max)
    (hCellBnd : ∀ c : Fin nC, cellPktLen c ≤ N_pkt ∧
      ∀ j' : Fin (nT c), att c j' 5 ≤ 1 ∧ (att c j' 5 = 0 → att c j' 6 < nI c) ∧
        (att c j' 5 = 1 → att c j' 6 < nOuter) ∧ (∀ f : Fin 7, att c j' f < 2 ^ w) ∧
        att c j' 4 + (if h : att c j' 5 = 1 ∧ att c j' 6 < nOuter then outerW ⟨att c j' 6, h.2⟩ else 0) < 2 ^ w)
    (hCellRec : ∀ c : Fin nC,
      let cp := (memH3 (cellRecPtr + c.1)).toNat
      cp + 4 + 2 * nO c + nA c + nI c + 7 * nT c ≤ memBound ∧
      memH3 (cp + 0) = BitVec.ofNat w (nO c) ∧ memH3 (cp + 1) = BitVec.ofNat w (nA c) ∧
      memH3 (cp + 2) = BitVec.ofNat w (nI c) ∧ memH3 (cp + 3) = BitVec.ofNat w (nT c) ∧
      (∀ q : Fin (nO c),
        memH3 (cp + 4 + 2 * q.1) = BitVec.ofNat w (origList c q).1.1 ∧
        memH3 (cp + 4 + 2 * q.1 + 1) = BitVec.ofNat w (bitsToNat (origList c q).2)) ∧
      (∀ a : Fin (nA c), memH3 (cp + 4 + 2 * nO c + a.1) = BitVec.ofNat w (auxType c a)) ∧
      (∀ b : Fin (nI c), memH3 (cp + 4 + 2 * nO c + nA c + b.1) = BitVec.ofNat w (intW c b)) ∧
      (∀ (j' : Fin (nT c)) (f : Fin 7),
        memH3 (cp + 4 + 2 * nO c + nA c + nI c + 7 * j'.1 + f.1) = BitVec.ofNat w (att c j' f)))
    (cellVal : ((b : Fin nOuter) → Fin (outerW b) → Bool) → Fin nC → ZMod p)
    (U : (Fin ℓ → Bool) → ZMod p)
    (hU0 : U (fun _ => false) = 1)
    (hUslice : ∀ (ζ : (b : Fin nOuter) → Fin (outerW b) → Bool) (start len : ℕ) (hlen : start + len ≤ nC),
      let pktsOf : Fin nC → List (Fin 10 → BitVec w) := fun c =>
        (((List.ofFn fun q : Fin (nO c) =>
          let hasD : Bool := decide ((origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R)
          mkPkt w 1 c.1 q.1 (origList c q).1.1 (bitsToNat (origList c q).2) (if hasD then 1 else 0) 0 0 0 ::
            if hasD then List.ofFn fun row : Fin (2 ^ s_exp) =>
              mkPkt w 2 0 0 0 0 0 0 0
                (if bitsToNat (origList c q).2 * 2 ^ s_exp + row.1 < R then D (bitsToNat (origList c q).2 * 2 ^ s_exp + row.1) else 0)
            else []).flatten) ++
        (List.ofFn fun a : Fin (nA c) => mkPkt w 3 c.1 a.1 (auxType c a) 0 0 0 0 0) ++
        (List.ofFn fun b : Fin (nI c) => mkPkt w 6 c.1 b.1 (intW c b) 0 0 0 0 0)) ++
        (List.ofFn fun j' : Fin (nT c) =>
          if att c j' 5 = 0 then
            let b := att c j' 6
            let iw := if hb : b < nI c then intW c ⟨b, hb⟩ else 0
            [mkPkt w 4 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4) b (BitVec.ofNat w iw)]
          else
            let b := att c j' 6
            let aw := if hb : b < nOuter then outerW ⟨b, hb⟩ else 0
            let numSub := (aw + w - 1) / w
            List.ofFn fun s : Fin numSub =>
              let subLen := min w (aw - s.1 * w)
              let ζWord : BitVec w := BitVec.ofNat w
                (∑ off : Fin subLen,
                  if hb : b < nOuter then
                    if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                      if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                    else 0
                  else 0)
              mkPkt w 5 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4 + s.1 * w) subLen ζWord).flatten
      let slicePkts := (List.ofFn fun r : Fin len => pktsOf ⟨start + r.1, by omega⟩).flatten
      slicePkts.length ≤ N_pkt →
      U (packList (N_pkt := N_pkt) (by omega) slicePkts) = ∏ r : Fin len, cellVal ζ ⟨start + r.1, by omega⟩)
    (hℬEval : ℬ.eval = tensorPowFun j U)
    (hAtMid : progAt Sim pc3
      (gPhase3 gFindAnchor gZeroLoop pc3 ++
      (gPhase4Head (pc3 + 186) pc5 pc6 ++
      (gPhase4Size (pc3 + 186 + 32) ++
      (gPhase4Bin (pc3 + 186 + 200) pc5 ++
      (gPhase4Pre gEmitPkt (pc3 + 186 + 272) ++
      gPhase4Att gEmitPkt (pc3 + 186 + 744) (pc3 + 186)))))))
    (hP5Sim : ∀ {batchBufBase edgeBufBase acc isFinal : ℕ},
      acc < p → isFinal ≤ 1 → SBase + 32 ≤ batchBufBase →
      batchBufBase + j * ℓ ≤ edgeBufBase → edgeBufBase + ℬ.numIntEdges < 2 ^ w →
      ∀ (batchA : Fin (j * ℓ) → Bool) (regs' : Fin 8 → BitVec w) (m : ℕ → BitVec w),
        regs' 7 = BitVec.ofNat w SBase →
        m SBase = BitVec.ofNat w memBound →
        m (SBase + 6) = BitVec.ofNat w batchBufBase →
        m (SBase + 7) = BitVec.ofNat w edgeBufBase →
        m (SBase + 8) = BitVec.ofNat w acc →
        m (SBase + 19) = BitVec.ofNat w isFinal →
        (∀ a < R_D, m (memBound + a) = D a) →
        (∀ x : Fin (j * ℓ), m (batchBufBase + x.1) = if batchA x then BitVec.ofNat w 1 else 0) →
        ∀ (remF : ℕ) (factor : ZMod p),
          (∀ (acc' : ℕ) (_hacc' : acc' < p) (r' : Fin 8 → BitVec w) (m' : ℕ → BitVec w),
            r' 7 = BitVec.ofNat w SBase → m' (SBase + 8) = BitVec.ofNat w acc' →
            (∀ x : Fin (j * ℓ), m' (batchBufBase + x.1) = 0) →
            (∀ a, a ≠ SBase + 8 → a ≠ SBase + 16 → a ≠ SBase + 18 →
              ¬ (batchBufBase ≤ a ∧ a < batchBufBase + j * ℓ) →
              ¬ (edgeBufBase ≤ a ∧ a < edgeBufBase + ℬ.numIntEdges) → m' a = m a) →
            let stC : RAMState w := { pc := if isFinal = 0 then pc3 + 442 else pc6, regs := r', mem := m', halted := false, accepted := accFlag }
            haltsWithin Sim remF stC ∧ evalCount p Sim remF stC = (acc' : ZMod p) * factor) →
          ∀ (fuel : ℕ), 6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * (j * ℓ) + 65 + remF ≤ fuel →
            let st5 : RAMState w := { pc := pc5, regs := regs', mem := m, halted := false, accepted := accFlag }
            haltsWithin Sim fuel st5 ∧ evalCount p Sim fuel st5 = (acc : ZMod p) * ℬ.eval batchA * factor)
    (hPhase6 : ∀ {acc : ℕ}, acc < p → SBase + 32 < 2 ^ w → memBound + 19 < 2 ^ w →
      ∀ (r' : Fin 8 → BitVec w) (m : ℕ → BitVec w),
        r' 7 = BitVec.ofNat w SBase → m SBase = BitVec.ofNat w memBound →
        m (SBase + 8) = BitVec.ofNat w acc → m (memBound + 12) = BitVec.ofNat w (Nat.clog 2 p) →
        ∀ (fuel : ℕ), 6 * Nat.clog 2 p + 15 ≤ fuel →
          let st6 : RAMState w := { pc := pc6, regs := r', mem := m, halted := false, accepted := accFlag }
          haltsWithin Sim fuel st6 ∧ evalCount p Sim fuel st6 = (acc : ZMod p))
    (hRemFuelGe :
      (4 * w + 40 * O_max + 50 * W_max + 5 * (j * ℓ) + 110) +
      ((150 * w + 145) * P_max + 140 * (P_max + 2 * O_max) + 330 * C_max) +
      (2 * (P_max / (j * N_pkt) + 1) * ((6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * (j * ℓ) + 65) + 16)) +
      (6 * Nat.clog 2 p + 40) ≤ remFuel) :
    let st3 : RAMState w := { pc := pc3, regs := regs, mem := memH3, halted := false, accepted := accFlag }
    haltsWithin Sim remFuel st3 ∧
    evalCount p Sim remFuel st3 =
      ∑ ζ : (b : Fin nOuter) → Fin (outerW b) → Bool, ∏ c : Fin nC, cellVal ζ c := by
  obtain ⟨_, hFALen, hFASpec, hZLLen, hZLSpec, hEPLen, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_shell))))
  obtain ⟨hP3Len, hP3Spec⟩ := Classical.choose_spec SimpleOmega94.speedup_ram_p3
  obtain ⟨hP4HLen, hP4SLen, hP4BLen, _, _, _, _, _, _, _, _⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_p4a))
  obtain ⟨hP4PreLen, _⟩ := Classical.choose_spec SimpleOmega94.speedup_ram_p4b
  have hPpos : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hFull : SBase + 32 + 2 * O_max + W_max + j * ℓ + ℬ.numIntEdges + C_max + 1 < 2 ^ w := by omega
  have hSBaseMem : memBound + 19 ≤ SBase := by omega
  have hSBaseLt : SBase + 32 < 2 ^ w := by omega
  have hNpLe : N_pkt ≤ ℓ := Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) hNpktMul
  have hℓHalf : ℓ < 2 ^ (w - 1) := by have : ℓ ≤ j * ℓ := Nat.le_mul_of_pos_left ℓ hj; omega
  have hjHalf : j < 2 ^ (w - 1) := by have : j ≤ j * ℓ := Nat.le_mul_of_pos_right j (by omega); omega
  let p5Core : ℕ := 6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * (j * ℓ) + 65
  let flushCost : ℕ := p5Core + 16
  let p3Cost : ℕ := 4 * w + 40 * O_max + 50 * W_max + 5 * (j * ℓ) + 110
  let p4CellCost : ℕ := (150 * w + 145) * P_max + 140 * (P_max + 2 * O_max) + 330 * C_max
  let p4FlushCost : ℕ := 2 * (P_max / (j * N_pkt) + 1) * flushCost
  let tailCost : ℕ := 6 * Nat.clog 2 p + 40
  obtain ⟨hAtP3, h⟩ := progAt_peel (len := 186) hAtMid (by dsimp only [gPhase3, gFindAnchor, gZeroLoop]; exact hP3Len _ _ hFALen hZLLen pc3)
  obtain ⟨hAtP4H, h⟩ := progAt_peel (len := 32) h (by dsimp only [gPhase4Head]; exact hP4HLen _ _ _)
  obtain ⟨hAtP4S, h⟩ := progAt_peel (len := 168) h (by dsimp only [gPhase4Size]; exact hP4SLen _)
  rw [show pc3 + 186 + 32 + 168 = pc3 + 186 + 200 by omega] at h
  obtain ⟨hAtP4B, h⟩ := progAt_peel (len := 72) h (by dsimp only [gPhase4Bin]; exact hP4BLen _ _)
  rw [show pc3 + 186 + 200 + 72 = pc3 + 186 + 272 by omega] at h
  obtain ⟨hAtP4Pre, hAtP4Att⟩ := progAt_peel (len := 472) h (by dsimp only [gPhase4Pre, gEmitPkt]; exact hP4PreLen _ hEPLen _)
  rw [show pc3 + 186 + 272 + 472 = pc3 + 186 + 744 by omega] at hAtP4Att
  obtain ⟨p4Fuel, hP4FuelEq⟩ : ∃ x : ℕ, x = p4CellCost + p4FlushCost + tailCost := ⟨_, rfl⟩
  let st3 : RAMState w := { pc := pc3, regs := regs, mem := memH3, halted := false, accepted := accFlag }
  refine hP3Spec p hw hFALen (fun hA st hp hh => hFASpec (by omega) hA st hp hh)
    hZLLen (fun hA hlt st hp hh hr0 hr1 => hZLSpec (by omega) hA hlt st hp hh hr0 hr1)
    (memBound := memBound) (SBase := SBase) (outPtr := outPtr) (numCells := nC)
    (outerWPtr := outerWPtr) (cellRecPtr := cellRecPtr) (nExt := j * ℓ)
    outerW hAtP3 hOutPtrLe hOuterWPtrLe hSBaseMem (by omega)
    st3 rfl rfl hMemAnchor
    (by dsimp only [st3]; rw [hMemD 16 (by omega)]; exact hD16)
    (by dsimp only [st3]; rw [hMemD 7 (by omega)]; exact hD7)
    (by dsimp only [st3]; rw [hMemD 17 (by omega)]; exact hD17)
    (by dsimp only [st3]; rw [hOutPtrEq]; exact BitVec.eq_of_toNat_eq (by simp))
    hOut0 hOut1
    (by dsimp only [st3]; rw [hOuterWPtrEq]; exact BitVec.eq_of_toNat_eq (by simp))
    (by dsimp only [st3]; rw [hCellRecPtrEq]; exact BitVec.eq_of_toNat_eq (by simp))
    hOuterWMem p4Fuel (fun ζ => ∏ c : Fin nC, cellVal ζ c) ?_
    remFuel (by rw [hP4FuelEq]; dsimp only [p3Cost, p4CellCost, p4FlushCost, flushCost, p5Core, tailCost] at hRemFuelGe ⊢; omega)
  intro ζ regs0 mem0
  dsimp only
  intro hr0_7 hm0_0 hm0_1 hm0_2 hm0_3 hm0_4 hm0_5 hm0_6 hm0_7 hm0_8 hm0_9 hm0_10 hm0_11 hm0_12 hm0_13
    hm0_off hm0_Z hm0_batch hm0_pres
  let ζBufBase : ℕ := SBase + 32 + nOuter
  let outerWordOff_n : ℕ := ∑ i : Fin nOuter, if i.1 < nOuter then (outerW i + w - 1) / w else 0
  let batchBufBase : ℕ := ζBufBase + outerWordOff_n
  let edgeBufBase : ℕ := batchBufBase + j * ℓ
  have hOWOffLe : outerWordOff_n ≤ W_max := le_trans (outerWordOff_le_sum w outerW) hSumOuterWLe
  have hEdgeEnd : edgeBufBase + ℬ.numIntEdges < 2 ^ w := by dsimp only [edgeBufBase, batchBufBase, ζBufBase]; omega
  have hSBaseLeBB : SBase + 32 ≤ batchBufBase := by dsimp only [batchBufBase, ζBufBase]; omega
  have hMem0Tape : ∀ a < R_D, mem0 (memBound + a) = D a := fun a ha => by
    rw [hm0_pres (memBound + a) (by omega)]; exact hMemD a ha
  have hMem0CP : (mem0 (SBase + 4)).toNat = cellRecPtr := by
    rw [hm0_4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let pktsOf : Fin nC → List (Fin 10 → BitVec w) := fun c =>
    (((List.ofFn fun q : Fin (nO c) =>
      let hasD : Bool := decide ((origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R)
      mkPkt w 1 c.1 q.1 (origList c q).1.1 (bitsToNat (origList c q).2) (if hasD then 1 else 0) 0 0 0 ::
        if hasD then List.ofFn fun row : Fin (2 ^ s_exp) =>
          mkPkt w 2 0 0 0 0 0 0 0
            (if bitsToNat (origList c q).2 * 2 ^ s_exp + row.1 < R then D (bitsToNat (origList c q).2 * 2 ^ s_exp + row.1) else 0)
        else []).flatten) ++
    (List.ofFn fun a : Fin (nA c) => mkPkt w 3 c.1 a.1 (auxType c a) 0 0 0 0 0) ++
    (List.ofFn fun b : Fin (nI c) => mkPkt w 6 c.1 b.1 (intW c b) 0 0 0 0 0)) ++
    (List.ofFn fun j' : Fin (nT c) =>
      if att c j' 5 = 0 then
        let b := att c j' 6
        let iw := if hb : b < nI c then intW c ⟨b, hb⟩ else 0
        [mkPkt w 4 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4) b (BitVec.ofNat w iw)]
      else
        let b := att c j' 6
        let aw := if hb : b < nOuter then outerW ⟨b, hb⟩ else 0
        let numSub := (aw + w - 1) / w
        List.ofFn fun s : Fin numSub =>
          let subLen := min w (aw - s.1 * w)
          let ζWord : BitVec w := BitVec.ofNat w
            (∑ off : Fin subLen,
              if hb : b < nOuter then
                if hoff : s.1 * w + off.1 < outerW ⟨b, hb⟩ then
                  if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                else 0
              else 0)
          mkPkt w 5 c.1 (att c j' 0) (att c j' 1) (att c j' 2) (att c j' 3) (att c j' 4 + s.1 * w) subLen ζWord).flatten
  let valOf : Fin nC → ZMod p := cellVal ζ
  have hPktsLen : ∀ c : Fin nC, (pktsOf c).length = cellPktLen c := fun c => by
    rw [hPktLenDef c]; dsimp only [pktsOf]
    simp only [List.length_append, List.length_ofFn, list_flatten_ofFn_length]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun q _ => ?_
        simp only [List.length_cons]
        by_cases h : (origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R
        · simp [h]; omega
        · simp [h]
    · refine Finset.sum_congr rfl fun j' _ => ?_
      by_cases h : att c j' 5 = 0 <;> simp [h]
  have hPkts9 : ∀ c pkt, pkt ∈ pktsOf c → pkt ⟨9, Nat.lt_succ_self 9⟩ = 0 := by
    intro c pkt hpkt
    dsimp only [pktsOf] at hpkt
    simp only [List.mem_append, List.mem_flatten, List.mem_ofFn] at hpkt
    rcases hpkt with (((⟨l, ⟨q, rfl⟩, hmem⟩ | ⟨a, rfl⟩) | ⟨b, rfl⟩) | ⟨l, ⟨j', rfl⟩, hmem⟩)
    · simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem
      · rfl
      · by_cases hD : decide ((origList c q).1.1 = 0 ∧ bitsToNat (origList c q).2 * 2 ^ s_exp < R) = true
        · rw [if_pos hD] at hmem; simp only [List.mem_ofFn] at hmem; rcases hmem with ⟨row, rfl⟩; rfl
        · rw [if_neg hD] at hmem; simp at hmem
    · rfl
    · rfl
    · by_cases h5 : att c j' 5 = 0
      · rw [if_pos h5] at hmem; simp only [List.mem_singleton] at hmem; subst hmem; rfl
      · rw [if_neg h5] at hmem; simp only [List.mem_ofFn] at hmem; rcases hmem with ⟨s, rfl⟩; rfl
  have hBatchEval : ∀ (slotStart slotLen : Fin j → ℕ)
      (hBndS : ∀ r : Fin j, slotStart r + slotLen r ≤ nC)
      (hLenS : ∀ r : Fin j, (sliceOf pktsOf (slotStart r) (slotLen r)).length ≤ N_pkt),
      ℬ.eval (fun x : Fin (j * ℓ) =>
        packList (N_pkt := N_pkt) (by omega)
          (sliceOf pktsOf (slotStart ⟨x.1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr x.2⟩)
            (slotLen ⟨x.1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr x.2⟩))
          ⟨x.1 % ℓ, Nat.mod_lt x.1 (by omega)⟩) =
        ∏ r : Fin j, ∏ k : Fin (slotLen r), valOf ⟨slotStart r + k.1, by have := hBndS r; omega⟩ := by
    intro slotStart slotLen hBndS hLenS
    rw [hℬEval, tensorPowFun]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hFun : (fun i : Fin ℓ =>
          packList (N_pkt := N_pkt) (by omega)
            (sliceOf pktsOf
              (slotStart ⟨(finProdFinEquiv (r, i)).1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr (finProdFinEquiv (r, i)).2⟩)
              (slotLen ⟨(finProdFinEquiv (r, i)).1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr (finProdFinEquiv (r, i)).2⟩))
            ⟨(finProdFinEquiv (r, i)).1 % ℓ, Nat.mod_lt (finProdFinEquiv (r, i)).1 (by omega)⟩) =
        packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (slotStart r) (slotLen r)) := by
      funext i
      have hx : (finProdFinEquiv (r, i)).1 = i.1 + ℓ * r.1 := by simp [finProdFinEquiv]
      have hdiv : (finProdFinEquiv (r, i)).1 / ℓ = r.1 := by
        rw [hx, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt i.2, zero_add]
      have hmod : (finProdFinEquiv (r, i)).1 % ℓ = i.1 := by
        rw [hx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.2]
      have hrEq : (⟨(finProdFinEquiv (r, i)).1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr (finProdFinEquiv (r, i)).2⟩ : Fin j) = r := Fin.ext hdiv
      have hiEq : (⟨(finProdFinEquiv (r, i)).1 % ℓ, Nat.mod_lt (finProdFinEquiv (r, i)).1 (by omega)⟩ : Fin ℓ) = i := Fin.ext hmod
      rw [hrEq, hiEq]
    rw [hFun]
    have hSp : sliceOf pktsOf (slotStart r) (slotLen r) =
        (List.ofFn fun k : Fin (slotLen r) => pktsOf ⟨slotStart r + k.1, by have := hBndS r; omega⟩).flatten := by
      unfold sliceOf; rw [dif_pos (hBndS r)]
    rw [hSp]
    exact hUslice ζ (slotStart r) (slotLen r) (hBndS r) (by rw [← hSp]; exact hLenS r)
  have hm_tape : ∀ {m : ℕ → BitVec w}, memPres SBase batchBufBase mem0 m → ∀ a < R_D, m (memBound + a) = D a :=
    fun hmP a ha => by rw [hmP (memBound + a) (by omega) (by omega)]; exact hMem0Tape a ha
  have hm_S : ∀ {m : ℕ → BitVec w}, memPres SBase batchBufBase mem0 m → ∀ i < 8, m (SBase + i) = mem0 (SBase + i) :=
    fun hmP i hi => hmP (SBase + i) (by omega) (by omega)
  have hP5Call : ∀ (isFinal : ℕ) (_hisF : isFinal ≤ 1) (acc' : ℕ) (_hAcc' : acc' < p)
      (sS sL : Fin j → ℕ) (hBS : ∀ r : Fin j, sS r + sL r ≤ nC)
      (hLS : ∀ r : Fin j, (sliceOf pktsOf (sS r) (sL r)).length ≤ N_pkt)
      (r5 : Fin 8 → BitVec w) (m : ℕ → BitVec w),
      r5 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m →
      m (SBase + 8) = BitVec.ofNat w acc' → m (SBase + 19) = BitVec.ofNat w isFinal →
      (∀ (r : Fin j) (i : Fin ℓ),
        m (batchBufBase + r.1 * ℓ + i.1) =
          if packList (N_pkt := N_pkt) (by omega) (sliceOf pktsOf (sS r) (sL r)) i
          then BitVec.ofNat w 1 else 0) →
      ∀ (remF : ℕ) (factor : ZMod p),
        (∀ (acc'' : ℕ) (_hacc'' : acc'' < p) (r' : Fin 8 → BitVec w) (m' : ℕ → BitVec w),
          r' 7 = BitVec.ofNat w SBase → memPres SBase batchBufBase mem0 m' →
          m' (SBase + 8) = BitVec.ofNat w acc'' →
          m' (SBase + 13) = m (SBase + 13) → m' (SBase + 14) = m (SBase + 14) →
          (∀ x : Fin (j * ℓ), m' (batchBufBase + x.1) = 0) →
          let stC : RAMState w := { pc := if isFinal = 0 then pc3 + 442 else pc6, regs := r', mem := m', halted := false, accepted := accFlag }
          haltsWithin Sim remF stC ∧ evalCount p Sim remF stC = (acc'' : ZMod p) * factor) →
        ∀ (fuel : ℕ), p5Core + remF ≤ fuel →
          haltsWithin Sim fuel { pc := pc5, regs := r5, mem := m, halted := false, accepted := accFlag } ∧
          evalCount p Sim fuel { pc := pc5, regs := r5, mem := m, halted := false, accepted := accFlag } =
            (acc' : ZMod p) * (∏ r : Fin j, ∏ k : Fin (sL r), valOf ⟨sS r + k.1, by have := hBS r; omega⟩) * factor := by
    intro isFinal hisF acc' hAcc' sS sL hBS hLS r5 m hr7 hmP hm8 hm19 hmB remF factor hCont fuel hf
    have h5 := hP5Sim (batchBufBase := batchBufBase) (edgeBufBase := edgeBufBase) hAcc' hisF hSBaseLeBB
      (le_refl _) hEdgeEnd
      (fun x : Fin (j * ℓ) => packList (N_pkt := N_pkt) (by omega)
        (sliceOf pktsOf (sS ⟨x.1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr x.2⟩)
          (sL ⟨x.1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr x.2⟩))
        ⟨x.1 % ℓ, Nat.mod_lt x.1 (by omega)⟩)
      r5 m hr7 ((hm_S hmP 0 (by decide)).trans hm0_0) ((hm_S hmP 6 (by decide)).trans hm0_6)
      ((hm_S hmP 7 (by decide)).trans hm0_7) hm8 hm19 (fun a ha => hm_tape hmP a ha)
      (fun x => by
        have hx : batchBufBase + x.1 = batchBufBase + (x.1 / ℓ) * ℓ + x.1 % ℓ := by
          have hdm := Nat.div_add_mod x.1 ℓ; have : ℓ * (x.1 / ℓ) = (x.1 / ℓ) * ℓ := mul_comm _ _; omega
        rw [hx]; exact hmB ⟨x.1 / ℓ, (Nat.div_lt_iff_lt_mul (by omega)).mpr x.2⟩ ⟨x.1 % ℓ, Nat.mod_lt x.1 (by omega)⟩)
      remF factor
      (fun acc'' hacc'' r' m' hr'7 hm'8 hm'zero hm'pres =>
        have hm'P : memPres SBase batchBufBase mem0 m' := fun a ha hnot => by
          rw [hm'pres a (by omega) (by omega) (by omega) (by omega) (by dsimp only [edgeBufBase]; omega)]; exact hmP a ha hnot
        hCont acc'' hacc'' r' m' hr'7 hm'P hm'8
          (hm'pres (SBase + 13) (by omega) (by omega) (by omega) (by omega) (by dsimp only [edgeBufBase]; omega))
          (hm'pres (SBase + 14) (by omega) (by omega) (by omega) (by omega) (by dsimp only [edgeBufBase]; omega))
          hm'zero)
      fuel hf
    exact ⟨h5.1, h5.2.trans (by rw [hBatchEval sS sL hBS hLS])⟩
  have hNCLtW : nC < 2 ^ w := by omega
  have hNpLtW : N_pkt < 2 ^ w := lt_of_le_of_lt hNpLe hℓw
  have hBatchEndW : batchBufBase + j * ℓ < 2 ^ w := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hEdgeEnd
  obtain ⟨hHEmpty, hHFlush⟩ := gHeadEmptyFlushHooks (j := j) (N_pkt := N_pkt) hw hSBaseLt hSBaseLeBB hNCLtW (by omega)
    Sim accFlag mem0 hAtP4H hm0_1
  have hFlushHooks : Phase4FlushHooks (w := w) (ℓ := ℓ) (j := j) (N_pkt := N_pkt)
      (SBase := SBase) (batchBufBase := batchBufBase) (pc4 := pc3 + 186) (pc5 := pc5) (pc6 := pc6)
      (p5Core := p5Core) p hw Sim accFlag mem0 pktsOf valOf :=
    ⟨hHEmpty, hHFlush,
     fun acc' hAcc' r6 m hr7 hmP hm8 fuel hf =>
      hPhase6 hAcc' hSBaseLt (by omega) r6 m hr7 ((hm_S hmP 0 (by decide)).trans hm0_0) hm8
        ((hm_tape hmP 12 (by omega)).trans hD12) fuel hf,
     fun acc' hAcc' sS sL hBS hLS r5 m hr7 hmP hm8 hm19 hmB fuel hf => by
      obtain ⟨p6Fuel, hP6F⟩ : ∃ x : ℕ, x = 6 * Nat.clog 2 p + 15 := ⟨_, rfl⟩
      have h5 := hP5Call 1 (le_refl _) acc' hAcc' sS sL hBS hLS r5 m hr7 hmP hm8 hm19 hmB p6Fuel 1
        (fun acc'' hacc'' r' m' hr'7 hm'P hm'8 _ _ _ => by
          dsimp only; simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one]
          exact hPhase6 hacc'' hSBaseLt (by omega) r' m' hr'7 ((hm_S hm'P 0 (by decide)).trans hm0_0) hm'8
            ((hm_tape hm'P 12 (by omega)).trans hD12) p6Fuel (by omega))
        fuel (by rw [hP6F]; exact hf)
      exact ⟨h5.1, h5.2.trans (mul_one _)⟩,
     fun acc' hAcc' sS sL hBS hLS r5 m hr7 hmP hm8 hm19 hmB remF factor hCont fuel hf =>
      hP5Call 0 (by decide) acc' hAcc' sS sL hBS hLS r5 m hr7 hmP hm8 hm19 hmB remF factor
        (fun acc'' hacc'' r' m' hr'7 hm'P hm'8 hm'13 hm'14 hm'zero => by
          have hRes := hCont acc'' hacc'' r' m' hr'7 hm'P hm'8 hm'13 hm'14 (fun r i => by
            have hxlt : r.1 * ℓ + i.1 < j * ℓ := by
              have h1 : (r.1 + 1) * ℓ ≤ j * ℓ := Nat.mul_le_mul_right ℓ r.2
              have h2 : (r.1 + 1) * ℓ = r.1 * ℓ + ℓ := by ring
              have := i.2; omega
            have hEqAddr : batchBufBase + r.1 * ℓ + i.1 = batchBufBase + (r.1 * ℓ + i.1) := by omega
            rw [hEqAddr]; exact hm'zero ⟨r.1 * ℓ + i.1, hxlt⟩)
          have hStEq : ({ pc := (if (0 : ℕ) = 0 then pc3 + 442 else pc6), regs := r', mem := m', halted := false, accepted := accFlag } : RAMState w) =
              { pc := pc3 + 186 + 256, regs := r', mem := m', halted := false, accepted := accFlag } :=
            ramState_pc_eq (by simp only [↓reduceIte])
          dsimp only; rw [hStEq]; exact hRes)
        fuel hf⟩
  obtain ⟨hBFit, hBNext, hBFlush, hBAfter⟩ :=
    gBinHooks hw hSBaseMem hSBaseLt hSBaseLeBB (by omega) hjw Sim accFlag mem0 hAtP4B hm0_0 hm0_6
      ((hMem0Tape 8 (by omega)).trans hD8) ((hMem0Tape 9 (by omega)).trans hD9) ((hMem0Tape 10 (by omega)).trans hD10)
  have hStepHooks : Phase4StepHooks (w := w) (ℓ := ℓ) (j := j) (N_pkt := N_pkt)
      (SBase := SBase) (batchBufBase := batchBufBase) (pc4 := pc3 + 186) (pc5 := pc5)
      Sim accFlag mem0 pktsOf nT :=
    ⟨gHeadSizeHook (nC := nC) (SBase := SBase) (batchBufBase := batchBufBase) (pc4 := pc3 + 186)
        (pc5 := pc5) (pc6 := pc6) hw hsν hνw hSBaseMem hOuterWPtrLe hCellRecPtrLe hSBaseLt hSBaseLeBB hHw hNCLtW
        Sim accFlag mem0 memH3 outerW
        (fun b => by have hle : outerW b ≤ ∑ i : Fin nOuter, outerW i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b); omega)
        nO nA nI nT origList att
        (fun c j' => ((hCellBnd c).2 j').1)
        (fun c j' => ((hCellBnd c).2 j').2.2.1)
        pktsOf (fun c => by rw [hPktsLen c, hPktLenDef c]) hAtP4H hAtP4S hm0_0 hm0_1 hm0_3 hm0_4 hMem0CP hm0_pres
        ((hMem0Tape 4 (by omega)).trans hD4) ((hMem0Tape 5 (by omega)).trans hD5)
        ((hMem0Tape 6 (by omega)).trans hD6) ((hMem0Tape 7 (by omega)).trans hD7)
        hOuterWMem
        (fun c => let hCR := hCellRec c;
          ⟨hCR.1, hCR.2.1, hCR.2.2.1, hCR.2.2.2.1, hCR.2.2.2.2.1, hCR.2.2.2.2.2.1,
           fun j' => ⟨hCR.2.2.2.2.2.2.2.2 j' 5, hCR.2.2.2.2.2.2.2.2 j' 6⟩⟩),
     hBFit, hBNext, hBFlush, hBAfter,
     gEmitHook (ℓ := ℓ) (j := j) (N_pkt := N_pkt) (nC := nC) (R_D := R_D) (SBase := SBase)
       (batchBufBase := batchBufBase) (ζBufBase := ζBufBase) (pc4 := pc3 + 186)
       hw hsν hνw hRD20 hRDR hSBaseMem (le_of_eq hSBaseEq.symm) hOuterWPtrLe hCellRecPtrLe
       hSBaseLt hSBaseLeBB outerW rfl rfl hBatchEndW hNpktMul hNpLtW hHw hNCLtW
       Sim accFlag mem0 memH3 D hDZero ζ nO nA nI nT origList auxType intW att
       (fun c j' => (hCellBnd c).2 j') pktsOf (fun _ => rfl) hAtP4Pre hAtP4Att
       hm0_0 hm0_3 hm0_5 hMem0CP hm0_pres hMem0Tape hD0 hD4 hD5 hD6 hD7 hD18
       hOuterWMem hm0_off hm0_Z hCellRec⟩
  have hMain := phase4_spec (tailCost := tailCost) p hw hj hSBaseLeBB hNpktMul (by dsimp only [tailCost]; omega)
    Sim accFlag mem0 pktsOf nT valOf hPkts9
    (fun c => by rw [hPktsLen c]; exact (hCellBnd c).1)
    (fun start len hlen hNil => by
      have hSp : sliceOf pktsOf start len =
          (List.ofFn fun k : Fin len => pktsOf ⟨start + k.1, by omega⟩).flatten := by
        unfold sliceOf; rw [dif_pos hlen]
      have hU := hUslice ζ start len hlen (by rw [← hSp, hNil]; simp)
      rw [← hSp, hNil] at hU
      have hP0 : packList (w := w) (ℓ := ℓ) (N_pkt := N_pkt) (by omega) [] = fun _ => false :=
        funext fun i => packList_nil (w := w) (ℓ := ℓ) (N_pkt := N_pkt) (by omega) i
      rw [hP0, hU0] at hU; exact hU.symm)
    hFlushHooks hStepHooks
  let sz : ℕ → ℕ := fun c => if hc : c < nC then (pktsOf ⟨c, hc⟩).length else 0
  let nTf : ℕ → ℕ := fun c => if hc : c < nC then nT ⟨c, hc⟩ else 0
  have hSumSzAll : (∑ k : Fin nC, sz (0 + k.1)) ≤ P_max := by
    have hEq : (∑ k : Fin nC, sz (0 + k.1)) = ∑ c : Fin nC, cellPktLen c :=
      Finset.sum_congr rfl fun k _ => by simp [sz, k.2, hPktsLen]
    rw [hEq]; exact hSumPktLe
  have hSumNTAll : (∑ k : Fin nC, nTf (0 + k.1)) ≤ P_max + 2 * O_max := by
    have hEq : (∑ k : Fin nC, nTf (0 + k.1)) = ∑ c : Fin nC, nT c :=
      Finset.sum_congr rfl fun k _ => by simp [nTf, k.2]
    rw [hEq]; exact hSumAttLe
  have hFlushesAll : remFlushes j N_pkt sz nC 0 0 0 + 1 ≤ 2 * (P_max / (j * N_pkt) + 1) := by
    have h1 := remFlushes_bound hj hNpktPos sz nC
    have h2 : (∑ i : Fin nC, sz i.1) ≤ P_max := by simpa using hSumSzAll
    have h3 : (∑ i : Fin nC, sz i.1) / (j * N_pkt) ≤ P_max / (j * N_pkt) := Nat.div_le_div_right h2
    omega
  have hInit := hMain nC 0 0 0 1 (Nat.zero_add nC) hj (Nat.zero_le _) hPpos
    (fun _ => 0) (fun _ => 0) (fun _ => le_refl 0) (fun _ => by rw [sliceOf_zero]; exact Nat.zero_le _)
    rfl (by rw [sliceOf_zero]; rfl) (fun _ _ => rfl)
    regs0 mem0 hr0_7 (fun _ _ _ => rfl) hm0_8 hm0_9 hm0_10
    (by simp only [zero_mul, add_zero]; exact hm0_11)
    (by simp only [zero_mul, add_zero]; exact hm0_12) hm0_13
    (fun r i => by
      rw [sliceOf_zero, packList_nil, if_neg Bool.false_ne_true]
      have hxlt : r.1 * ℓ + i.1 < j * ℓ := by
        have h1 : (r.1 + 1) * ℓ ≤ j * ℓ := Nat.mul_le_mul_right ℓ r.2
        have h2 : (r.1 + 1) * ℓ = r.1 * ℓ + ℓ := by ring
        have := i.2; omega
      have hEqAddr : batchBufBase + r.1 * ℓ + i.1 = batchBufBase + (r.1 * ℓ + i.1) := by omega
      rw [hEqAddr]; exact hm0_batch ⟨r.1 * ℓ + i.1, hxlt⟩)
    p4Fuel (by
      have h1 : (150 * w + 145) * (∑ k : Fin nC, sz (0 + k.1)) ≤ (150 * w + 145) * P_max := Nat.mul_le_mul_left _ hSumSzAll
      have h2 : 140 * (∑ k : Fin nC, nTf (0 + k.1)) ≤ 140 * (P_max + 2 * O_max) := Nat.mul_le_mul_left _ hSumNTAll
      have h4 : (remFlushes j N_pkt sz nC 0 0 0 + 1) * flushCost ≤ p4FlushCost := Nat.mul_le_mul_right _ hFlushesAll
      rw [hP4FuelEq]; dsimp only [p4CellCost, p4FlushCost, tailCost]; dsimp only [sz, nTf, flushCost] at h1 h2 h4; omega)
  refine ⟨hInit.1, hInit.2.trans ?_⟩
  simp only [Nat.cast_one, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one, one_mul]
  refine Finset.prod_congr rfl fun k _ => by congr 1; ext; simp

end SimpleOmega94.SpeedupRAM

open SimpleOmega94 in
theorem solution :
    ∃ C_sim : ℕ, 1 ≤ C_sim ∧
      ∀ (progH3 : RAMProgram),
        ∃ (Sim diagProg : RAMProgram),
          -- (1) Unconditional diagonalization identity
          (∀ (p : ℕ) [Fact (Nat.Prime p)] (w T : ℕ) (D : ℕ → BitVec w),
            1 ≤ w → 6 ≤ T →
            ramAcceptCount p diagProg T D = 1 + ramAcceptCount p Sim (T - 6) D) ∧
          -- (2) Universal single-clock simulator
          ∀ (p : ℕ) [Fact (Nat.Prime p)]
            (w ℓ s_exp ν R T_H3 : ℕ)
            (hw : 4 ≤ w) (hℓ : 10 * w ≤ ℓ) (hsν : s_exp < ν)
            (hR1 : 1 ≤ R) (hRw : R ≤ 2 ^ w),
            let S : ℕ := 2 ^ s_exp
            let μ : ℕ := ν - s_exp
            let N_b : ℕ := 2 ^ μ
            let N_pkt : ℕ := ℓ / (10 * w)
            ν < w → 2 * p < 2 ^ w → 1 ≤ T_H3 →
            ∀ (H numEdges B u t ϱ : ℕ)
              (src dst : Fin numEdges → Fin H)
              (shift : Fin numEdges → (Fin μ → Bool))
              (width : Fin numEdges → ℕ)
              (numIdx : ℕ) (_hIdx : 0 < numIdx)
              (numCells : Fin numIdx → ℕ)
              (numOuterBundles : Fin numIdx → ℕ)
              (outerBundleWidth : (ι : Fin numIdx) → Fin (numOuterBundles ι) → ℕ)
              (cellOfOrig : (ι : Fin numIdx) → Fin H → (Fin μ → Bool) → Fin (numCells ι))
              (cellNumOrigs : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellOrigList : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumOrigs ι c) → Fin H × (Fin μ → Bool))
              (cellNumAux : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellAuxType : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumAux ι c) → ℕ)
              (cellNumIntBundles : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellIntBundleWidth : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumIntBundles ι c) → ℕ)
              (cellNumAtt : (ι : Fin numIdx) → Fin (numCells ι) → ℕ)
              (cellAtt : (ι : Fin numIdx) → (c : Fin (numCells ι)) →
                Fin (cellNumAtt ι c) → Fin 7 → ℕ),
              let memBound : ℕ := T_H3 + 7 + 4 * numEdges + 16
              -- `(H3)` specification of `progH3` on any tape agreeing with the host graph on `0 .. 6 + 4*numEdges`
              (∀ (D_in : ℕ → BitVec w),
                D_in 0 = BitVec.ofNat w μ →
                D_in 1 = BitVec.ofNat w H →
                D_in 2 = BitVec.ofNat w numEdges →
                D_in 3 = BitVec.ofNat w B →
                D_in 4 = BitVec.ofNat w u →
                D_in 5 = BitVec.ofNat w t →
                D_in 6 = BitVec.ofNat w ϱ →
                (∀ e : Fin numEdges,
                  D_in (7 + 4 * e.1 + 0) = BitVec.ofNat w (src e).1 ∧
                  D_in (7 + 4 * e.1 + 1) = BitVec.ofNat w (dst e).1 ∧
                  D_in (7 + 4 * e.1 + 2) = BitVec.ofNat w (bitsToNat (shift e)) ∧
                  D_in (7 + 4 * e.1 + 3) = BitVec.ofNat w (width e)) →
                (∀ coins : Fin T_H3 → Bool,
                  (ramRun progH3 D_in T_H3 coins).1.halted = true ∧
                  ∀ a : ℕ, memBound ≤ a →
                    (ramRun progH3 D_in T_H3 coins).1.mem a = D_in a) ∧
                ∃ eAcc :
                  { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true } ≃
                    Fin numIdx,
                  ∀ (acc : { coins : Fin T_H3 → Bool //
                      ramAccepts progH3 T_H3 D_in coins = true }),
                    let ι := eAcc acc
                    let mem := (ramRun progH3 D_in T_H3 acc.1).1.mem
                    let outPtr := (mem 0).toNat
                    outPtr + 6 ≤ memBound ∧
                    mem (outPtr + 0) = BitVec.ofNat w (numCells ι) ∧
                    mem (outPtr + 1) = BitVec.ofNat w (numOuterBundles ι) ∧
                    mem (outPtr + 2) = BitVec.ofNat w
                      (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) ∧
                    (let cellOfOrigPtr := (mem (outPtr + 3)).toNat
                     cellOfOrigPtr + H * N_b ≤ memBound ∧
                     ∀ (v : Fin H) (x : Fin μ → Bool),
                       mem (cellOfOrigPtr + v.1 * N_b + bitsToNat x) =
                         BitVec.ofNat w (cellOfOrig ι v x).1) ∧
                    (let outerWPtr := (mem (outPtr + 4)).toNat
                     outerWPtr + numOuterBundles ι ≤ memBound ∧
                     ∀ b : Fin (numOuterBundles ι),
                       mem (outerWPtr + b.1) = BitVec.ofNat w (outerBundleWidth ι b)) ∧
                    (let cellRecPtr := (mem (outPtr + 5)).toNat
                     cellRecPtr + numCells ι ≤ memBound ∧
                     ∀ c : Fin (numCells ι),
                       let cp := (mem (cellRecPtr + c.1)).toNat
                       let nO := cellNumOrigs ι c
                       let nA := cellNumAux ι c
                       let nI := cellNumIntBundles ι c
                       let nT := cellNumAtt ι c
                       cp + 4 + 2 * nO + nA + nI + 7 * nT ≤ memBound ∧
                       mem (cp + 0) = BitVec.ofNat w nO ∧
                       mem (cp + 1) = BitVec.ofNat w nA ∧
                       mem (cp + 2) = BitVec.ofNat w nI ∧
                       mem (cp + 3) = BitVec.ofNat w nT ∧
                       (∀ q : Fin nO,
                         mem (cp + 4 + 2 * q.1) =
                           BitVec.ofNat w (cellOrigList ι c q).1.1 ∧
                         mem (cp + 4 + 2 * q.1 + 1) =
                           BitVec.ofNat w (bitsToNat (cellOrigList ι c q).2)) ∧
                       (∀ a : Fin nA,
                         mem (cp + 4 + 2 * nO + a.1) =
                           BitVec.ofNat w (cellAuxType ι c a)) ∧
                       (∀ b : Fin nI,
                         mem (cp + 4 + 2 * nO + nA + b.1) =
                           BitVec.ofNat w (cellIntBundleWidth ι c b)) ∧
                       (∀ (j' : Fin nT) (f : Fin 7),
                         mem (cp + 4 + 2 * nO + nA + nI + 7 * j'.1 + f.1) =
                           BitVec.ofNat w (cellAtt ι c j' f)))) →
              -- Chunk packet encoding (matching `speedup_cell_eval` word-for-word)
              let packPkts : (Fin N_pkt → Fin 10 → BitVec w) → (Fin ℓ → Bool) := fun pkts idx =>
                if h : idx.1 < N_pkt * (10 * w) then
                  let k := idx.1 / (10 * w)
                  let rem := idx.1 % (10 * w)
                  have hk : k < N_pkt := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)
                  have hf : rem / w < 10 := Nat.div_lt_of_lt_mul (by
                    have hmod : rem < 10 * w := Nat.mod_lt idx.1 (by omega)
                    rw [mul_comm]; exact hmod)
                  (pkts ⟨k, hk⟩ ⟨rem / w, hf⟩).getLsbD (rem % w)
                else false
              let packList : List (Fin 10 → BitVec w) → (Fin ℓ → Bool) := fun L =>
                packPkts (fun k => L.getD k.1 (fun _ => 0))
              let mkPkt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → BitVec w → (Fin 10 → BitVec w) :=
                fun a0 a1 a2 a3 a4 a5 a6 a7 w8 f =>
                  match f.1 with
                  | 0 => BitVec.ofNat w a0
                  | 1 => BitVec.ofNat w a1
                  | 2 => BitVec.ofNat w a2
                  | 3 => BitVec.ofNat w a3
                  | 4 => BitVec.ofNat w a4
                  | 5 => BitVec.ofNat w a5
                  | 6 => BitVec.ofNat w a6
                  | 7 => BitVec.ofNat w a7
                  | 8 => w8
                  | _ => 0
              let cellPktsOf : (ℕ → BitVec w) → (ι : Fin numIdx) →
                  ((b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool) →
                  Fin (numCells ι) → List (Fin 10 → BitVec w) := fun D ι ζ c =>
                let nO := cellNumOrigs ι c
                let nA := cellNumAux ι c
                let nI := cellNumIntBundles ι c
                let nT := cellNumAtt ι c
                ((List.ofFn fun q : Fin nO =>
                  let vx := cellOrigList ι c q
                  let hasD : Bool := decide (vx.1.1 = 0 ∧ bitsToNat vx.2 * S < R)
                  mkPkt 1 c.1 q.1 vx.1.1 (bitsToNat vx.2) (if hasD then 1 else 0) 0 0 0 ::
                    if hasD then
                      List.ofFn fun row : Fin S =>
                        mkPkt 2 0 0 0 0 0 0 0
                          (if bitsToNat vx.2 * S + row.1 < R
                           then D (bitsToNat vx.2 * S + row.1) else 0)
                    else []).flatten) ++
                (List.ofFn fun a : Fin nA =>
                  mkPkt 3 c.1 a.1 (cellAuxType ι c a) 0 0 0 0 0) ++
                (List.ofFn fun b : Fin nI =>
                  mkPkt 6 c.1 b.1 (cellIntBundleWidth ι c b) 0 0 0 0 0) ++
                ((List.ofFn fun j' : Fin nT =>
                  if cellAtt ι c j' 5 = 0 then
                    let b := cellAtt ι c j' 6
                    let iw := if hb : b < nI then cellIntBundleWidth ι c ⟨b, hb⟩ else 0
                    [mkPkt 4 c.1 (cellAtt ι c j' 0) (cellAtt ι c j' 1) (cellAtt ι c j' 2)
                      (cellAtt ι c j' 3) (cellAtt ι c j' 4) b (BitVec.ofNat w iw)]
                  else
                    let b := cellAtt ι c j' 6
                    let aw := if hb : b < numOuterBundles ι then outerBundleWidth ι ⟨b, hb⟩ else 0
                    let numSub := (aw + w - 1) / w
                    List.ofFn fun s : Fin numSub =>
                      let subLen := min w (aw - s.1 * w)
                      let ζWord : BitVec w := BitVec.ofNat w
                        (∑ off : Fin subLen,
                          if hb : b < numOuterBundles ι then
                            if hoff : s.1 * w + off.1 < outerBundleWidth ι ⟨b, hb⟩ then
                              if ζ ⟨b, hb⟩ ⟨s.1 * w + off.1, hoff⟩ then 2 ^ off.1 else 0
                            else 0
                          else 0)
                      mkPkt 5 c.1 (cellAtt ι c j' 0) (cellAtt ι c j' 1) (cellAtt ι c j' 2)
                        (cellAtt ι c j' 3) (cellAtt ι c j' 4 + s.1 * w) subLen ζWord).flatten)
              let cellPktLen : (ι : Fin numIdx) → Fin (numCells ι) → ℕ := fun ι c =>
                (∑ q : Fin (cellNumOrigs ι c),
                  let vx := cellOrigList ι c q
                  1 + if vx.1.1 = 0 ∧ bitsToNat vx.2 * S < R then S else 0) +
                cellNumAux ι c +
                cellNumIntBundles ι c +
                (∑ j' : Fin (cellNumAtt ι c),
                  if cellAtt ι c j' 5 = 0 then 1
                  else
                    let b := cellAtt ι c j' 6
                    let aw := if hb : b < numOuterBundles ι then outerBundleWidth ι ⟨b, hb⟩ else 0
                    (aw + w - 1) / w)
              ∀ (cellVal : (ℕ → BitVec w) → (ι : Fin numIdx) → Fin (numCells ι) →
                  ((b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool) → ZMod p)
                (U : (Fin ℓ → Bool) → ZMod p)
                (j : ℕ) (hj : 1 ≤ j)
                (ℬ : TensorNet (ZMod p) (j * ℓ))
                (C_max O_max W_max P_max T_Sim : ℕ),
                -- Chunk evaluator `U` and compressed network `ℬ`
                U (fun _ => false) = 1 →
                (∀ (D : ℕ → BitVec w) (ι : Fin numIdx)
                   (ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool)
                   (start len : ℕ) (hlen : start + len ≤ numCells ι),
                  let slicePkts : List (Fin 10 → BitVec w) :=
                    (List.ofFn fun r : Fin len =>
                      cellPktsOf D ι ζ ⟨start + r.1, by omega⟩).flatten
                  slicePkts.length ≤ N_pkt →
                  U (packList slicePkts) =
                    ∏ r : Fin len, cellVal D ι ⟨start + r.1, by omega⟩ ζ) →
                ℬ.isTrivalent →
                ℬ.eval = tensorPowFun j U →
                -- Word-size, tape-size, per-cell capacity, and runtime bounds
                let R_D : ℕ := 20 + (7 + 4 * numEdges) + 16 * ℬ.numVerts
                R_D ≤ R →
                H < 2 ^ w → numEdges < 2 ^ w → B < 2 ^ w → u < 2 ^ w → t < 2 ^ w → ϱ < 2 ^ w →
                (∀ e : Fin numEdges, width e < 2 ^ w) →
                ℓ < 2 ^ w → j < 2 ^ w →
                (∀ ι : Fin numIdx,
                  numCells ι ≤ C_max ∧
                  numOuterBundles ι ≤ O_max ∧
                  (∑ b : Fin (numOuterBundles ι), outerBundleWidth ι b) ≤ W_max ∧
                  (∑ c : Fin (numCells ι), cellPktLen ι c) ≤ P_max ∧
                  (∑ c : Fin (numCells ι), cellNumAtt ι c) ≤ P_max + 2 * O_max ∧
                  (∀ c : Fin (numCells ι),
                    cellPktLen ι c ≤ N_pkt ∧
                    (∀ a : Fin (cellNumAux ι c), cellAuxType ι c a < 2 ^ w) ∧
                    (∀ b : Fin (cellNumIntBundles ι c), cellIntBundleWidth ι c b < 2 ^ w) ∧
                    (∀ j' : Fin (cellNumAtt ι c),
                      cellAtt ι c j' 0 ≤ 1 ∧
                      cellAtt ι c j' 5 ≤ 1 ∧
                      (cellAtt ι c j' 5 = 0 → cellAtt ι c j' 6 < cellNumIntBundles ι c) ∧
                      (cellAtt ι c j' 5 = 1 → cellAtt ι c j' 6 < numOuterBundles ι) ∧
                      (∀ f : Fin 7, cellAtt ι c j' f < 2 ^ w) ∧
                      cellAtt ι c j' 4 +
                        (if h : cellAtt ι c j' 5 = 1 ∧ cellAtt ι c j' 6 < numOuterBundles ι
                         then outerBundleWidth ι ⟨cellAtt ι c j' 6, h.2⟩ else 0) < 2 ^ w))) →
                2 * (memBound + R_D + 32 + 2 * O_max + W_max + j * ℓ + ℬ.numIntEdges +
                     C_max + 1) < 2 ^ w →
                C_sim * (T_H3 + R_D + C_max + O_max + W_max + P_max * w +
                  (P_max / (j * N_pkt) + 1) *
                    (j * ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1) +
                  w + p + 1) ≤ T_Sim →
                ∃ D : ℕ → BitVec w,
                  (∀ a : ℕ, R ≤ a → D a = 0) ∧
                  (∀ coins : Fin T_Sim → Bool,
                    (ramRun Sim D T_Sim coins).1.halted = true) ∧
                  ramAcceptCount p Sim T_Sim D =
                    ∑ ι : Fin numIdx,
                      ∑ ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool,
                        ∏ c : Fin (numCells ι), cellVal D ι c ζ := by
  obtain ⟨hDiag, _, _, _, _, _, _, hWrapSim⟩ :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec SimpleOmega94.speedup_ram_shell))))
  let mkMid : ℕ → ℕ → ℕ → RAMProgram := fun pc3 pc5 pc6 =>
    SpeedupRAM.gPhase3 SpeedupRAM.gFindAnchor SpeedupRAM.gZeroLoop pc3 ++
    (SpeedupRAM.gPhase4Head (pc3 + 186) pc5 pc6 ++
    (SpeedupRAM.gPhase4Size (pc3 + 186 + 32) ++
    (SpeedupRAM.gPhase4Bin (pc3 + 186 + 200) pc5 ++
    (SpeedupRAM.gPhase4Pre SpeedupRAM.gEmitPkt (pc3 + 186 + 272) ++
    SpeedupRAM.gPhase4Att SpeedupRAM.gEmitPkt (pc3 + 186 + 744) (pc3 + 186)))))
  have hMidLen : ∀ pc3 pc5 pc6, (mkMid pc3 pc5 pc6).length = 1189 := SpeedupRAM.gMkMidLen
  refine ⟨1000, by omega, fun progH3 => ?_⟩
  let Sim := SpeedupRAM.gWrapSim progH3 mkMid 1189 442
  let diagProg := SpeedupRAM.gMkDiag Sim
  refine ⟨Sim, diagProg, fun p _ w T D hw hT => hDiag Sim p w T D hw hT, ?_⟩
  intro p _ w ℓ s_exp ν R T_H3 hw hℓ hsν hR1 hRw S μ N_b N_pkt
    hνw hp2 hTH3 H numEdges B u t ϱ src dst shift width numIdx _hIdx
    numCells numOuterBundles outerBundleWidth cellOfOrig cellNumOrigs cellOrigList
    cellNumAux cellAuxType cellNumIntBundles cellIntBundleWidth cellNumAtt cellAtt
    memBound hH3 packPkts packList mkPkt cellPktsOf cellPktLen
    cellVal U j hj ℬ C_max O_max W_max P_max T_Sim hU0 hUslice hℬTri hℬEval
    R_D hRDR hHw hNEw hBw huw htw hϱw hWw hℓw hjw hIdxBounds hMemSpace hTSim
  let hostLen : ℕ := 7 + 4 * numEdges
  let SBase : ℕ := memBound + R_D
  let pc3 : ℕ := 54 + 3 * progH3.length + 1
  let pc5 : ℕ := pc3 + 1189
  let pc6 : ℕ := pc5 + 147
  have h2pow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have : w = (w - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hHalf : SBase + 32 + 2 * O_max + W_max + j * ℓ + ℬ.numIntEdges + C_max + 1 < 2 ^ (w - 1) := by
    dsimp only [SBase]; omega
  have hNpktPos : 1 ≤ N_pkt := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hNpktMul : N_pkt * (10 * w) ≤ ℓ := Nat.div_mul_le_self ℓ (10 * w)
  have hSBaseMem : memBound + 19 ≤ SBase := by dsimp only [SBase, R_D]; omega
  let D : ℕ → BitVec w := SpeedupRAM.mkTapeD (w := w) (s_exp := s_exp) (ν := ν) (R := R)
    (B := B) (u := u) (t := t) (ϱ := ϱ) src dst shift width ℬ memBound
  let D_in : ℕ → BitVec w := fun a =>
    if a < hostLen then D (20 + a)
    else if memBound ≤ a ∧ a < memBound + R_D then D (a - memBound)
    else if a = 2 ^ (w - 1) then BitVec.ofNat w memBound
    else D a
  have hD_hdr := SpeedupRAM.mkTapeD_hdr (w := w) (s_exp := s_exp) (ν := ν) (R := R)
    (B := B) (u := u) (t := t) (ϱ := ϱ) src dst shift width ℬ memBound
  have hHost := SpeedupRAM.mkTapeD_host (w := w) (s_exp := s_exp) (ν := ν) (R := R)
    (B := B) (u := u) (t := t) (ϱ := ϱ) src dst shift width ℬ memBound
  have hDinHost : D_in 0 = BitVec.ofNat w μ ∧ D_in 1 = BitVec.ofNat w H ∧
      D_in 2 = BitVec.ofNat w numEdges ∧ D_in 3 = BitVec.ofNat w B ∧
      D_in 4 = BitVec.ofNat w u ∧ D_in 5 = BitVec.ofNat w t ∧ D_in 6 = BitVec.ofNat w ϱ ∧
      (∀ e : Fin numEdges,
        D_in (7 + 4 * e.1 + 0) = BitVec.ofNat w (src e).1 ∧
        D_in (7 + 4 * e.1 + 1) = BitVec.ofNat w (dst e).1 ∧
        D_in (7 + 4 * e.1 + 2) = BitVec.ofNat w (bitsToNat (shift e)) ∧
        D_in (7 + 4 * e.1 + 3) = BitVec.ofNat w (width e)) := by
    refine ⟨by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hHost.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hHost.2.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hHost.2.2.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hHost.2.2.2.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hHost.2.2.2.2.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hHost.2.2.2.2.2.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hHost.2.2.2.2.2.2.1,
      fun e => ?_⟩
    have he := e.2
    have hE := hHost.2.2.2.2.2.2.2 e
    exact ⟨by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hE.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hE.2.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hE.2.2.1,
      by dsimp only [D_in]; rw [if_pos (by dsimp only [hostLen]; omega)]; exact hE.2.2.2⟩
  obtain ⟨hH3HaltPres, eAcc, hH3Out⟩ :=
    hH3 D_in hDinHost.1 hDinHost.2.1 hDinHost.2.2.1 hDinHost.2.2.2.1 hDinHost.2.2.2.2.1
      hDinHost.2.2.2.2.2.1 hDinHost.2.2.2.2.2.2.1 hDinHost.2.2.2.2.2.2.2
  let p5Core : ℕ := 6 * ℬ.numIntEdges + ℬ.numVerts * (6 * p + 150) + 5 * (j * ℓ) + 65
  let flushCost : ℕ := p5Core + 16
  let p3Cost : ℕ := 4 * w + 40 * O_max + 50 * W_max + 5 * (j * ℓ) + 110
  let p4CellCost : ℕ := (150 * w + 145) * P_max + 140 * (P_max + 2 * O_max) + 330 * C_max
  let p4FlushCost : ℕ := 2 * (P_max / (j * N_pkt) + 1) * flushCost
  let tailCost : ℕ := 6 * Nat.clog 2 p + 40
  obtain ⟨remFuel, hRemFuelEq⟩ : ∃ x : ℕ, x = p3Cost + p4CellCost + p4FlushCost + tailCost := ⟨_, rfl⟩
  have hFuelLe : 4 * w + 7 * R_D + 7 * hostLen + 36 + 3 * T_H3 + remFuel ≤ T_Sim := by
    have hclog : Nat.clog 2 p ≤ p := Nat.clog_le_of_le_pow (le_of_lt (Nat.lt_two_pow_self (n := p)))
    have hFlushLe : flushCost ≤ 150 * (j * ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1) := by
      dsimp only [flushCost, p5Core]
      have : ℬ.numVerts * (6 * p + 150) ≤ 150 * (ℬ.numVerts * (p + 1)) := by
        calc ℬ.numVerts * (6 * p + 150) ≤ ℬ.numVerts * (150 * (p + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = 150 * (ℬ.numVerts * (p + 1)) := by ring
      omega
    have hp4F : p4FlushCost ≤ 300 * ((P_max / (j * N_pkt) + 1) * (j * ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1)) := by
      dsimp only [p4FlushCost]
      calc 2 * (P_max / (j * N_pkt) + 1) * flushCost
          ≤ 2 * (P_max / (j * N_pkt) + 1) * (150 * (j * ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1)) :=
            Nat.mul_le_mul_left _ hFlushLe
        _ = 300 * ((P_max / (j * N_pkt) + 1) * (j * ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1)) := by ring
    have hjlLe : j * ℓ ≤ (P_max / (j * N_pkt) + 1) * (j * ℓ + ℬ.numIntEdges + ℬ.numVerts * (p + 1) + 1) :=
      le_trans (by omega) (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
    have hPmaxLe : P_max ≤ P_max * w := Nat.le_mul_of_pos_right _ (by omega)
    have hPmax4 : (150 * w + 145) * P_max ≤ 300 * (P_max * w) := by
      have : (150 * w + 145) * P_max = 150 * (P_max * w) + 145 * P_max := by ring
      omega
    have hHostLe : hostLen ≤ R_D := by dsimp only [hostLen, R_D]; omega
    rw [hRemFuelEq]; dsimp only [p3Cost, p4CellCost, tailCost]; omega
  let targetVal : { coins : Fin T_H3 → Bool // ramAccepts progH3 T_H3 D_in coins = true } → ZMod p :=
    fun acc =>
      let ι := eAcc acc
      ∑ ζ : (b : Fin (numOuterBundles ι)) → Fin (outerBundleWidth ι b) → Bool,
        ∏ c : Fin (numCells ι), cellVal D ι c ζ
  have hShell := hWrapSim progH3 mkMid 1189 442 (hMidLen pc3 pc5 pc6) p w hw hp2 D R_D memBound hostLen T_H3
    hD_hdr.1 hD_hdr.2.1 hD_hdr.2.2.1 hD_hdr.2.2.2.1
    (by dsimp only [hostLen, memBound]; omega)
    (by dsimp only [hostLen, R_D]; omega)
    (by omega)
    (fun coins => (hH3HaltPres coins).1) remFuel T_Sim hFuelLe targetVal ?_
  · refine ⟨D, fun a ha => SpeedupRAM.mkTapeD_zero src dst shift width ℬ memBound a (by omega), hShell.1, ?_⟩
    dsimp only [Sim, SpeedupRAM.gWrapSim]
    rw [hShell.2]
    exact Fintype.sum_equiv eAcc targetVal (fun ι => ∑ ζ, ∏ c, cellVal D ι c ζ) (fun _ => rfl)
  -- Middle-program contract: Phases 3 + 4 via `gMiddleContract` (with opaque `Sim`)
  intro hAtMid hPhase5 hPhase6 acc regs accFlag
  dsimp only
  let ι := eAcc acc
  let memH3 := (ramRun progH3 D_in T_H3 acc.1).1.mem
  have hPresH3 : ∀ a, memBound ≤ a → memH3 a = D_in a := (hH3HaltPres acc.1).2
  have hMemD : ∀ a < R_D, memH3 (memBound + a) = D a := fun a ha => by
    rw [hPresH3 (memBound + a) (by omega)]
    simp [D_in, show ¬ memBound + a < hostLen by dsimp only [hostLen, memBound]; omega,
      show memBound + a < memBound + R_D by omega]
  have hMemAnchor : memH3 (2 ^ (w - 1)) = BitVec.ofNat w memBound := by
    rw [hPresH3 (2 ^ (w - 1)) (by dsimp only [SBase] at hHalf; omega)]
    simp [D_in, show ¬ 2 ^ (w - 1) < hostLen by dsimp only [hostLen, memBound, SBase] at hHalf ⊢; omega,
      show ¬ 2 ^ (w - 1) < memBound + R_D by dsimp only [SBase] at hHalf; omega]
  have hOut := hH3Out acc
  have hBnd := hIdxBounds ι
  have hRD20 : 20 ≤ R_D := by dsimp only [R_D]; omega
  exact SpeedupRAM.gMiddleContract p
    (R_D := R_D) (N_pkt := N_pkt) (SBase := SBase) (pc3 := pc3) (pc5 := pc5) (pc6 := pc6)
    (outPtr := (memH3 0).toNat) (outerWPtr := (memH3 ((memH3 0).toNat + 4)).toNat)
    (cellRecPtr := (memH3 ((memH3 0).toNat + 5)).toNat)
    (C_max := C_max) (O_max := O_max) (W_max := W_max) (P_max := P_max) (remFuel := remFuel)
    ℬ hw hj hsν hνw hRD20 hRDR rfl hHalf h2pow hNpktPos hNpktMul hHw hℓw hjw
    hOut.1 hOut.2.2.2.2.2.1.1 hOut.2.2.2.2.2.2.1 hBnd.1 hBnd.2.1
    _ regs accFlag memH3 D
    (fun a ha => SpeedupRAM.mkTapeD_zero src dst shift width ℬ memBound a ha)
    hD_hdr.1 hD_hdr.2.2.2.2.1 hD_hdr.2.2.2.2.2.1 hD_hdr.2.2.2.2.2.2.1 hD_hdr.2.2.2.2.2.2.2.1
    hD_hdr.2.2.2.2.2.2.2.2.1 hD_hdr.2.2.2.2.2.2.2.2.2.1 hD_hdr.2.2.2.2.2.2.2.2.2.2.1
    hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.1 hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    hMemD hMemAnchor rfl rfl rfl hOut.2.1 hOut.2.2.1
    (outerBundleWidth ι) hBnd.2.2.1 hOut.2.2.2.2.2.1.2
    (cellNumOrigs ι) (cellNumAux ι) (cellNumIntBundles ι) (cellNumAtt ι)
    (cellOrigList ι) (cellAuxType ι) (cellIntBundleWidth ι) (cellAtt ι)
    (cellPktLen ι) (fun _ => rfl) hBnd.2.2.2.1 hBnd.2.2.2.2.1
    (fun c => ⟨(hBnd.2.2.2.2.2 c).1, fun j' => let hA := (hBnd.2.2.2.2.2 c).2.2.2 j'; ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2.1, hA.2.2.2.2.2⟩⟩)
    hOut.2.2.2.2.2.2.2 (fun ζ c => cellVal D ι c ζ) U hU0 (fun ζ => hUslice D ι ζ) hℬEval hAtMid
    (fun {batchBufBase edgeBufBase acc' isFinal} hAcc' hisF hSLeBB hBBLe hEnd batchA regs' m hr7 hm0 hm6 hm7 hm8 hm19 hmTape hmB remF factor hCont fuel hf =>
      hPhase5 (SBase' := SBase) (B_ptr := 20 + (7 + 4 * numEdges)) (batchBufBase := batchBufBase)
        (edgeBufBase := edgeBufBase) (acc := acc') (isFinal := isFinal) ℬ hℬTri hAcc' hisF hSBaseMem
        (by dsimp only [SBase, R_D]; omega) hSLeBB hBBLe hEnd batchA
        { pc := pc5, regs := regs', mem := m, halted := false, accepted := accFlag } rfl rfl
        hr7 hm0 hm6 hm7 hm8 hm19
        ((hmTape 11 (by omega)).trans hD_hdr.2.2.2.2.2.2.2.2.2.2.2.1)
        ((hmTape 13 (by omega)).trans hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        ((hmTape 14 (by omega)).trans hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        ((hmTape 15 (by omega)).trans hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        ((hmTape 17 (by omega)).trans hD_hdr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
        (fun v => by
          have hNE := SpeedupRAM.mkTapeD_netEncoded (s_exp := s_exp) (ν := ν) (R := R) (B := B) (u := u) (t := t) (ϱ := ϱ)
            src dst shift width ℬ hℬTri memBound m hmTape
          rcases hNE v with ⟨h1, h2, h3⟩
          refine ⟨h1, fun r => ?_, h3⟩
          have h2r := h2 r; cases hwr : ℬ.wire v r <;> simpa [hwr] using h2r)
        hmB remF factor hCont fuel hf)
    (fun {acc'} hAcc' hSLe hMLt r' m hr7 hm0 hm8 hm12 fuel hf =>
      hPhase6 (SBase' := SBase) (acc := acc') hAcc' hSLe hMLt
        { pc := pc6, regs := r', mem := m, halted := false, accepted := accFlag } rfl rfl
        hr7 hm0 hm8 hm12 fuel hf)
    (le_of_eq hRemFuelEq.symm)
