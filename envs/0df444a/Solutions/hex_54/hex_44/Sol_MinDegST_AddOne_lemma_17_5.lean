-- Prove2me | solution 1 for MinDegST.AddOne.lemma_17_5
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T12:00:09.932148+00:00
-- url     : https://prove2.me/submissions/adb9aaf7-38ec-41e8-ba4f-db1c26351d5f

import Mathlib.Tactic
import Definitions.hex_57.hex_1c.Def_MinDegST_RAMStmt
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_70.hex_f7.Def_MinDegST_AddOne_Machine
import Definitions.hex_74.hex_d9.Def_MinDegST_GreedyProgram
import Mathlib
import Definitions.hex_0f.hex_30.Def_MinDegST_AddOne_Graph
import Theorems.hex_b9.hex_ef.Thm_MinDegST_RAM_relocate_spec
import Theorems.hex_fe.hex_fd.Thm_MinDegST_RAM_writeOut_spec
import Theorems.hex_48.hex_22.Thm_MinDegST_Greedy_mainPart_spec

section
set_option autoImplicit false

namespace MinDegST.RAM

open Function

theorem bounded_update {V : ℕ} {σ : Regs} (h : Bounded V σ) (d : ℕ) {v : ℤ}
    (hv : v.natAbs ≤ V) : Bounded V (Function.update σ d v) := by
  intro j
  rw [Function.update_apply]
  split_ifs
  · exact hv
  · exact h j

section rules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem r_mono {s : Stmt} {Q' : ℕ → Regs → Prop} (h : Runs V s σ Q)
    (hQ : ∀ k σ', Q k σ' → Q' k σ') : Runs V s σ Q' := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, hQ _ _ h2⟩

theorem r_seq {a b : Stmt}
    (h : Runs V a σ (fun k1 σ1 => Runs V b σ1 (fun k2 σ2 => Q (k1 + k2) σ2))) :
    Runs V (.seq a b) σ Q := by
  obtain ⟨k1, σ1, h1, k2, σ2, h2, hQ⟩ := h
  exact ⟨k1 + k2, σ2, .seq _ _ _ _ _ _ _ h1 h2, hQ⟩

end rules

/-! ### Rules for natural-number values -/

section natRules
variable {V : ℕ} {σ : Regs} {Q : ℕ → Regs → Prop}

theorem exec_bounded {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    Bounded V σ → Bounded V σ' := by
  induction h with
  | skip σ => exact id
  | const d c σ hv => exact fun hb => bounded_update hb d hv
  | copy d s σ => exact fun hb => bounded_update hb d (hb s)
  | add d a b σ hv => exact fun hb => bounded_update hb d hv
  | sub d a b σ hv => exact fun hb => bounded_update hb d hv
  | mul d a b σ hv => exact fun hb => bounded_update hb d hv
  | div d a b σ hv => exact fun hb => bounded_update hb d hv
  | mod d a b σ hv => exact fun hb => bounded_update hb d hv
  | load d a σ => exact fun hb => bounded_update hb d (hb _)
  | store a s σ => exact fun hb => bounded_update hb _ (hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)
  | ifle_t x y s t σ σ' k _ _ ih => exact ih
  | ifle_f x y s t σ σ' k _ _ ih => exact ih
  | while_done x y body σ _ => exact id
  | while_step x y body σ σ₁ σ₂ k₁ k₂ _ _ _ ih1 ih2 => exact fun hb => ih2 (ih1 hb)

/-- Boundedness of the registers is preserved and may be added to any postcondition. -/
theorem r_bounded {s : Stmt} (hb : Bounded V σ) (h : Runs V s σ Q) :
    Runs V s σ (fun k σ' => Q k σ' ∧ Bounded V σ') := by
  obtain ⟨k, σ', h1, h2⟩ := h
  exact ⟨k, σ', h1, h2, exec_bounded h1 hb⟩

end natRules

end MinDegST.RAM
end

section
set_option autoImplicit false

namespace MinDegST.RAM
open CongruencyTU MinDegST.AddOne Function

/-! ## The compiler -/

def Stmt.size : Stmt → ℕ
  | .skip => 0
  | .seq s t => s.size + t.size
  | .ifle _ _ s t => s.size + t.size + 2
  | .whilelt _ _ body => body.size + 2
  | _ => 1

/-- Code for a statement placed at absolute address `base`; `jle 0 0` is the unconditional jump. -/
def Stmt.comp : ℕ → Stmt → Program
  | _, .skip => []
  | _, .const d c => [.const d c]
  | _, .copy d s => [.copy d s]
  | _, .add d a b => [.add d a b]
  | _, .sub d a b => [.sub d a b]
  | _, .mul d a b => [.mul d a b]
  | _, .div d a b => [.div d a b]
  | _, .mod d a b => [.mod d a b]
  | _, .load d a => [.load d a]
  | _, .store a s => [.store a s]
  | base, .seq s t => s.comp base ++ t.comp (base + s.size)
  | base, .ifle x y s t =>
      [.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2)
  | base, .whilelt x y body =>
      [.jle y x (base + body.size + 2)] ++ body.comp (base + 1) ++ [.jle 0 0 base]

/-- The whole program: the statement, then `halt`. -/
def program (s : Stmt) : Program := s.comp 0 ++ [.halt]

/-! ## Compiler correctness -/

/-- The machine state of a deterministic run. -/
def mk (pc : ℕ) (σ : Regs) (cost : ℕ) : State := ⟨pc, σ, 0, cost, 0, 0⟩

abbrev stepD (P : Program) : State → State := step P noOracle noCoins

/-- From registers `σ` at `pc`, `k` steps reach `σ'` at `pc'`; all registers on the way are
bounded by `V` provided the initial ones are. -/
def Reach (P : Program) (V : ℕ) (pc : ℕ) (σ : Regs) (k : ℕ) (pc' : ℕ) (σ' : Regs) : Prop :=
  Bounded V σ → Bounded V σ' ∧ ∀ c, (stepD P)^[k] (mk pc σ c) = mk pc' σ' (c + k) ∧
    ∀ t ≤ k, Bounded V ((stepD P)^[t] (mk pc σ c)).reg

theorem Reach.refl (P : Program) (V pc : ℕ) (σ : Regs) : Reach P V pc σ 0 pc σ := by
  intro hb
  refine ⟨hb, fun c => ⟨rfl, fun t ht => ?_⟩⟩
  obtain rfl : t = 0 := by omega
  exact hb

theorem Reach.trans {P : Program} {V pc₀ pc₁ pc₂ k₁ k₂ : ℕ} {σ₀ σ₁ σ₂ : Regs}
    (h₁ : Reach P V pc₀ σ₀ k₁ pc₁ σ₁) (h₂ : Reach P V pc₁ σ₁ k₂ pc₂ σ₂) :
    Reach P V pc₀ σ₀ (k₁ + k₂) pc₂ σ₂ := by
  intro hb
  obtain ⟨hb1, h1⟩ := h₁ hb
  obtain ⟨hb2, h2⟩ := h₂ hb1
  refine ⟨hb2, fun c => ?_⟩
  obtain ⟨e1, d1⟩ := h1 c
  obtain ⟨e2, d2⟩ := h2 (c + k₁)
  refine ⟨?_, fun t ht => ?_⟩
  · rw [add_comm k₁ k₂, Function.iterate_add_apply, e1, e2, add_assoc, add_comm k₂ k₁]
  · by_cases h : t ≤ k₁
    · exact d1 t h
    · obtain ⟨u, rfl⟩ : ∃ u, t = u + k₁ := ⟨t - k₁, by omega⟩
      rw [Function.iterate_add_apply, e1]
      exact d2 u (by omega)

theorem Reach.one {P : Program} {V pc pc' : ℕ} {σ σ' : Regs}
    (h : ∀ c, stepD P (mk pc σ c) = mk pc' σ' (c + 1))
    (hb' : Bounded V σ → Bounded V σ') : Reach P V pc σ 1 pc' σ' := by
  intro hb
  refine ⟨hb' hb, fun c => ⟨by simpa using h c, fun t ht => ?_⟩⟩
  rcases t with _ | t
  · exact hb
  · obtain rfl : t = 0 := by omega
    simp only [zero_add, Function.iterate_one, h c]
    exact hb' hb

theorem comp_length (s : Stmt) : ∀ base, (s.comp base).length = s.size := by
  induction s with
  | seq s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]
  | ifle x y s t ihs iht => intro base; simp [Stmt.comp, Stmt.size, ihs, iht]; omega
  | whilelt x y body ih => intro base; simp [Stmt.comp, Stmt.size, ih]
  | _ => intro base; simp [Stmt.comp, Stmt.size]

theorem get_head {P pre post l : Program} {base : ℕ} {ins : Instr}
    (hP : P = pre ++ (ins :: l) ++ post) (hpre : pre.length = base) : P[base]? = some ins := by
  subst hP hpre
  rw [List.append_assoc, List.getElem?_append_right (le_refl _)]
  simp

/-- One data instruction. -/
theorem reach_ins {P pre post : Program} {base d : ℕ} {ins : Instr} {V : ℕ} {σ : Regs} {v : ℤ}
    (hP : P = pre ++ [ins] ++ post) (hpre : pre.length = base)
    (hstep : ∀ c, P[base]? = some ins →
      stepD P (mk base σ c) = (mk base σ c).setNext d v)
    (hv : Bounded V σ → v.natAbs ≤ V) :
    Reach P V base σ 1 (base + 1) (Function.update σ d v) := by
  refine Reach.one (fun c => ?_) (fun hb => bounded_update hb d (hv hb))
  rw [hstep c (get_head hP hpre)]
  rfl

/-- One conditional jump. -/
theorem reach_jle {P : Program} {V base a b target : ℕ} {σ : Regs}
    (h : P[base]? = some (.jle a b target)) :
    Reach P V base σ 1 (if σ a ≤ σ b then target else base + 1) σ := by
  refine Reach.one (fun c => ?_) id
  simp [stepD, step, mk, h]
  congr

theorem sim {V : ℕ} {P : Program} {s : Stmt} {σ σ' : Regs} {k : ℕ} (h : Exec V s σ k σ') :
    ∀ (base : ℕ) (pre post : Program), P = pre ++ s.comp base ++ post →
      pre.length = base → Reach P V base σ k (base + s.size) σ' := by
  induction h with
  | skip σ => intro base pre post _ _; exact Reach.refl _ _ _ _
  | const d c σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | copy d s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | add d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | sub d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mul d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | div d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | mod d a b σ hv =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun _ => hv)
  | load d a σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb _)
  | store a s σ =>
    intro base pre post hP hpre
    exact reach_ins hP hpre (fun c' h => by simp [stepD, step, mk, h]) (fun hb => hb s)
  | seq s t σ σ₁ σ₂ k₁ k₂ _ _ ihs iht =>
    intro base pre post hP hpre
    have h1 := ihs base pre (t.comp (base + s.size) ++ post)
      (by rw [hP]; simp [Stmt.comp]) hpre
    have h2 := iht (base + s.size) (pre ++ s.comp base) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length])
    simpa [Stmt.size, add_assoc] using h1.trans h2
  | ifle_t x y s t σ σ' k hle _ ihs =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + t.size + 2) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_pos hle] at this
    have h1 := ihs (base + t.size + 2)
      (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)]) post
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre, comp_length]; omega)
    have := h0.trans h1
    rw [show 1 + k = k + 1 by omega] at this
    rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
      simp [Stmt.size]; omega]
  | ifle_f x y s t σ σ' k hle _ iht =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle x y (base + t.size + 2) :: (t.comp (base + 1) ++
        [Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2))) ++
        post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg hle] at this
    have h1 := iht (base + 1) (pre ++ [Instr.jle x y (base + t.size + 2)])
      ([Instr.jle 0 0 (base + t.size + 2 + s.size)] ++ s.comp (base + t.size + 2) ++ post)
      (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)) ++
        (Instr.jle 0 0 (base + t.size + 2 + s.size) :: s.comp (base + t.size + 2)) ++
        post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle x y (base + t.size + 2)] ++ t.comp (base + 1)).length =
        base + 1 + t.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + t.size) σ' 1 (base + (Stmt.ifle x y s t).size) σ' := by
      have := reach_jle (V := V) (σ := σ') (get_head hP2 hl2)
      rw [if_pos (le_refl (σ' 0))] at this
      rwa [show base + (Stmt.ifle x y s t).size = base + t.size + 2 + s.size by
        simp [Stmt.size]; omega]
    have := (h0.trans h1).trans h2
    rwa [show 1 + k + 1 = k + 2 by omega] at this
  | while_done x y body σ hlt =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
    rw [if_pos (not_lt.mp hlt)] at this
    rwa [show base + (Stmt.whilelt x y body).size = base + body.size + 2 by
      simp [Stmt.size]; omega]
  | while_step x y body σ σ₁ σ₂ k₁ k₂ hlt _ _ ihb ihr =>
    intro base pre post hP hpre
    have hP0 : P = pre ++ (Instr.jle y x (base + body.size + 2) :: (body.comp (base + 1) ++
        [Instr.jle 0 0 base])) ++ post := by rw [hP]; simp [Stmt.comp]
    have h0 : Reach P V base σ 1 (base + 1) σ := by
      have := reach_jle (V := V) (σ := σ) (get_head hP0 hpre)
      rwa [if_neg (not_le.mpr hlt)] at this
    have h1 := ihb (base + 1) (pre ++ [Instr.jle y x (base + body.size + 2)])
      ([Instr.jle 0 0 base] ++ post) (by rw [hP]; simp [Stmt.comp]) (by simp [hpre])
    have hP2 : P = (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)) ++
        [Instr.jle 0 0 base] ++ post := by
      rw [hP]; simp [Stmt.comp]
    have hl2 : (pre ++ [Instr.jle y x (base + body.size + 2)] ++ body.comp (base + 1)).length =
        base + 1 + body.size := by simp [hpre, comp_length]; omega
    have h2 : Reach P V (base + 1 + body.size) σ₁ 1 base σ₁ := by
      have := reach_jle (V := V) (σ := σ₁) (get_head hP2 hl2)
      rwa [if_pos (le_refl (σ₁ 0))] at this
    have h3 := ihr base pre post hP hpre
    have := ((h0.trans h1).trans h2).trans h3
    rwa [show 1 + k₁ + 1 + k₂ = k₁ + k₂ + 2 by omega] at this

/-- Neither coins nor queries occur in compiled code. -/
theorem comp_det (s : Stmt) : ∀ base, ∀ i ∈ s.comp base,
    (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
  induction s with
  | skip => intro base i hi; simp [Stmt.comp] at hi
  | seq s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append] at hi
    rcases hi with hi | hi
    · exact ihs _ i hi
    · exact iht _ i hi
  | ifle x y s t ihs iht =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with ((hi | hi) | hi) | hi
    · subst hi; simp
    · exact iht _ i hi
    · subst hi; simp
    · exact ihs _ i hi
  | whilelt x y body ih =>
    intro base i hi
    simp only [Stmt.comp, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | hi
    · subst hi; simp
    · exact ih _ i hi
    · subst hi; simp
  | _ =>
    intro base i hi
    simp [Stmt.comp] at hi
    subst hi
    simp

theorem program_det (s : Stmt) :
    (∀ d, Instr.coin d ∉ program s) ∧ ∀ a, Instr.query a ∉ program s := by
  have key : ∀ i ∈ program s, (∀ d, i ≠ .coin d) ∧ ∀ a, i ≠ .query a := by
    intro i hi
    simp only [program, List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi
    · exact comp_det s 0 i hi
    · subst hi; simp
  exact ⟨fun d h => (key _ h).1 d rfl, fun a h => (key _ h).2 a rfl⟩

theorem run_eq_iterate (P : Program) (I : List ℤ) (t : ℕ) :
    run P noOracle noCoins I t = (stepD P)^[t] (initState I) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ← ih]; rfl

/-- **Compiler correctness.** A terminating execution of cost `k` from the input registers is a
machine run that is halted after `k` steps with cost `k` and the same registers, and every register
at every step of the (infinite) run is bounded by `V`. -/
theorem program_correct {V k : ℕ} {s : Stmt} {I : List ℤ} {σ' : Regs}
    (hb : Bounded V (initState I).reg) (h : Exec V s (initState I).reg k σ') :
    isHalted (program s) (run (program s) noOracle noCoins I k) = true ∧
      (run (program s) noOracle noCoins I k).cost = k ∧
      (run (program s) noOracle noCoins I k).reg = σ' ∧
      ∀ t j, ((run (program s) noOracle noCoins I t).reg j).natAbs ≤ V := by
  have hR := sim (P := program s) h 0 [] [.halt] (by simp [program]) rfl
  obtain ⟨_, h1⟩ := hR hb
  obtain ⟨he, hd⟩ := h1 0
  have hinit : initState I = mk 0 (initState I).reg 0 := rfl
  have hk : run (program s) noOracle noCoins I k = mk s.size σ' k := by
    rw [run_eq_iterate, hinit, he]; simp
  have hhalt : (program s)[s.size]? = some .halt := by
    rw [program, List.getElem?_append_right (by rw [comp_length])]
    simp [comp_length]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hk]; simp [isHalted, mk, hhalt]
  · rw [hk]; rfl
  · rw [hk]; rfl
  · intro t j
    by_cases ht : t ≤ k
    · rw [run_eq_iterate, hinit]; exact hd t ht j
    · have hfix : ∀ u, (stepD (program s))^[u] (mk s.size σ' k) = mk s.size σ' k := by
        intro u
        refine Function.iterate_fixed ?_ u
        simp [stepD, step, mk, hhalt]
      obtain ⟨u, rfl⟩ : ∃ u, t = u + k := ⟨t - k, by omega⟩
      rw [run_eq_iterate, Function.iterate_add_apply, ← run_eq_iterate _ _ k, hk, hfix]
      have := hd k le_rfl
      rw [he] at this
      exact this j

def outputRegs (σ : Regs) : List ℤ := readBlock σ 0 (σ 0).toNat

theorem outputRegs_eq {σ : Regs} {l : List ℤ} (h0 : σ 0 = l.length)
    (h : ∀ i (hi : i < l.length), σ (i + 1) = l[i]) : outputRegs σ = l := by
  unfold outputRegs readBlock
  rw [h0, Int.toNat_natCast]
  refine List.ext_getElem (by simp) (fun i h1 h2 => ?_)
  simp only [List.getElem_map, List.getElem_range, zero_add]
  rw [add_comm]
  exact h i h2

/-- The initial registers of an input of natural numbers below `M` are bounded. -/
theorem bounded_init {V : ℕ} (I : List ℤ) (hL : I.length ≤ V) (h : ∀ z ∈ I, z.natAbs ≤ V) :
    Bounded V (initState I).reg := by
  intro j
  simp only [initState]
  split_ifs
  · simpa using hL
  · rw [List.getD_eq_getElem?_getD]
    cases hj : I[j - 1]? with
    | none => simp
    | some z => exact h z (List.mem_of_getElem? hj)

/-- A value bounded by `C · (scale + 2)` fits in a word of width `Nat.size C + 1`. -/
theorem size_le_word {v C scale : ℕ} (h : v ≤ C * (scale + 2)) :
    Nat.size v ≤ (Nat.size C + 1) * (1 + Nat.log2 (2 + scale)) := by
  have h1 : scale + 2 < 2 ^ (Nat.log2 (2 + scale) + 1) := by
    rw [add_comm scale 2, Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : C < 2 ^ Nat.size C := Nat.lt_size_self C
  have h3 : v < 2 ^ (Nat.size C + (Nat.log2 (2 + scale) + 1)) := by
    rw [pow_add]
    exact lt_of_le_of_lt h (Nat.mul_lt_mul'' h2 h1)
  refine le_trans (Nat.size_le.mpr h3) ?_
  have : (Nat.size C + 1) * (1 + Nat.log2 (2 + scale)) =
      Nat.size C + (Nat.log2 (2 + scale) + 1) + Nat.size C * Nat.log2 (2 + scale) := by ring
  omega

/-- **Packaging.** From a `Runs` statement about `s` on the input registers to the mission's
`WordBounded` and `HaltsWithin` for the compiled program. -/
theorem haltsWithin_of_runs {V : ℕ} {s : Stmt} {I : List ℤ} {C scale : ℕ} {Bd : ℝ}
    {Good : List ℤ → Prop} (hb : Bounded V (initState I).reg) (hV : V ≤ C * (scale + 2))
    (h : Runs V s (initState I).reg (fun k σ' => (k : ℝ) ≤ Bd ∧ Good (outputRegs σ'))) :
    WordBounded (program s) I (Nat.size C + 1) scale ∧ HaltsWithin (program s) I Bd Good := by
  obtain ⟨k, σ', hex, hk, hg⟩ := h
  obtain ⟨hh, hc, hr, hbd⟩ := program_correct hb hex
  refine ⟨fun t j => size_le_word (le_trans (hbd t j) hV), k, hh, ?_, ?_⟩
  · rw [hc]; exact hk
  · have : outputOf (run (program s) noOracle noCoins I k) = outputRegs σ' := by
      unfold outputOf outputRegs; rw [hr]
    rw [this]; exact hg

theorem deterministic_program (s : Stmt) : Deterministic (program s) := program_det s

end MinDegST.RAM
end

section
set_option autoImplicit false

namespace MinDegST.Greedy
open MinDegST.RAM Function

section model
variable (n : ℕ) (A : ℕ → List ℕ)

theorem off_succ (v : ℕ) : off A (v + 1) = off A v + (len A v + 1) := by
  simp [off, List.range_succ]

theorem mem_bk {v d w : ℕ} : w ∈ bk A v d ↔ w < v ∧ len A w = d := by
  simp [bk]

theorem bk_nodup (v d : ℕ) : (bk A v d).Nodup := by
  unfold bk
  exact List.nodup_reverse.mpr (List.nodup_range.filter _)

theorem ordUp_succ (d : ℕ) : ordUp n A (d + 1) = ordUp n A d ++ bk A n d := by
  simp [ordUp, List.range_succ, List.flatMap_append]

theorem mem_ordUp {d w : ℕ} : w ∈ ordUp n A d ↔ w < n ∧ len A w < d := by
  simp only [ordUp, List.mem_flatMap, List.mem_range, mem_bk]
  constructor
  · rintro ⟨e, he, hw, rfl⟩; exact ⟨hw, he⟩
  · rintro ⟨hw, hd⟩; exact ⟨_, hd, hw, rfl⟩

theorem ordUp_nodup (d : ℕ) : (ordUp n A d).Nodup := by
  induction d with
  | zero => simp [ordUp]
  | succ d ih =>
    rw [ordUp_succ]
    refine List.Nodup.append ih (bk_nodup _ _ _) ?_
    intro w h1 h2
    rw [mem_ordUp] at h1
    rw [mem_bk] at h2
    omega

theorem ordUp_sorted (d : ℕ) : (ordUp n A d).Pairwise (fun a b => len A a ≤ len A b) := by
  induction d with
  | zero => simp [ordUp]
  | succ d ih =>
    rw [ordUp_succ, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · refine List.pairwise_of_forall_mem_list (fun a ha b hb => ?_)
      rw [mem_bk] at ha hb
      omega
    · intro a ha b hb
      rw [mem_ordUp] at ha
      rw [mem_bk] at hb
      omega

theorem ordUp_perm (h : ∀ v < n, len A v < n) : (ordUp n A n).Perm (List.range n) := by
  rw [List.perm_ext_iff_of_nodup (ordUp_nodup n A n) List.nodup_range]
  intro w
  rw [mem_ordUp, List.mem_range]
  exact ⟨fun h' => h'.1, fun hw => ⟨hw, h w hw⟩⟩

theorem ordUp_length_le (h : ∀ v < n, len A v < n) (d : ℕ) (hd : d ≤ n) :
    (ordUp n A d).length ≤ n := by
  have hsub : ordUp n A d ⊆ List.range n := fun w hw =>
    List.mem_range.mpr ((mem_ordUp n A).mp hw).1
  simpa using ((ordUp_nodup n A d).subperm hsub).length_le

theorem greedy_snoc (P : List ℕ) (v : ℕ) : greedy A (P ++ [v]) = gstep A (greedy A P) v := by
  simp [greedy, List.foldl_append]

theorem greedy_sublist (P : List ℕ) : (greedy A P).Sublist P := by
  induction P using List.reverseRecOn with
  | nil => simp [greedy]
  | append_singleton P v ih =>
    rw [greedy_snoc]
    unfold gstep
    split_ifs
    · exact ih.append (List.Sublist.refl _)
    · exact ih.trans (List.sublist_append_left _ _)

theorem greedy_spec (hsym : ∀ v < n, ∀ w < n, w ∈ A v → v ∈ A w) (hirr : ∀ v < n, v ∉ A v)
    (P : List ℕ) (hP : ∀ v ∈ P, v < n) (hs : P.Pairwise (fun a b => len A a ≤ len A b)) :
    (∀ u ∈ greedy A P, ∀ v ∈ greedy A P, v ∉ A u) ∧
      ∀ u ∈ P, ∃ v ∈ greedy A P, (v = u ∨ u ∈ A v) ∧ len A v ≤ len A u := by
  induction P using List.reverseRecOn with
  | nil => simp [greedy]
  | append_singleton P x ih =>
    rw [List.pairwise_append] at hs
    obtain ⟨hsP, _, hsx⟩ := hs
    have hPn : ∀ v ∈ P, v < n := fun v hv => hP v (List.mem_append_left _ hv)
    have hx : x < n := hP x (by simp)
    obtain ⟨hind, hdom⟩ := ih hPn hsP
    have hsub : ∀ v ∈ greedy A P, v ∈ P := fun v hv => (greedy_sublist A P).subset hv
    rw [greedy_snoc]
    unfold gstep
    split_ifs with hfree
    · constructor
      · intro u hu v hv
        rw [List.mem_append, List.mem_singleton] at hu hv
        rcases hu with hu | rfl <;> rcases hv with hv | rfl
        · exact hind u hu v hv
        · intro h
          have hun := hPn u (hsub u hu)
          exact hfree u (hsym u hun _ hx h) hu
        · intro h
          exact hfree v h hv
        · exact hirr _ hx
      · intro u hu
        rw [List.mem_append, List.mem_singleton] at hu
        rcases hu with hu | rfl
        · obtain ⟨v, hv, h⟩ := hdom u hu
          exact ⟨v, List.mem_append_left _ hv, h⟩
        · exact ⟨u, by simp, Or.inl rfl, le_rfl⟩
    · refine ⟨hind, fun u hu => ?_⟩
      rw [List.mem_append, List.mem_singleton] at hu
      rcases hu with hu | rfl
      · exact hdom u hu
      · push Not at hfree
        obtain ⟨w, hwA, hwS⟩ := hfree
        have hwP := hsub w hwS
        exact ⟨w, hwS, Or.inr (hsym u hx w (hPn w hwP) hwA), hsx w hwP u (by simp)⟩

theorem wl_append (l₁ l₂ : List ℕ) : wl A (l₁ ++ l₂) = wl A l₁ + wl A l₂ := by
  simp [wl]

theorem wb_zero_aux (d : ℕ) :
    ((List.range d).map fun e => wl A (bk A n e) + 6).sum = wl A (ordUp n A d) + 6 * d := by
  induction d with
  | zero => simp [ordUp, wl]
  | succ d ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, ordUp_succ, wl_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

theorem wl_range (d : ℕ) : wl A (List.range d) + 8 * d = 8 * off A d + 19 * d := by
  induction d with
  | zero => simp [wl, off]
  | succ d ih =>
    rw [List.range_succ, wl_append, off_succ]
    simp only [wl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at ih ⊢
    omega

theorem wb_zero (h : ∀ v < n, len A v < n) : wb n A 0 ≤ 8 * off A n + 25 * n := by
  have h1 : wb n A 0 = wl A (ordUp n A n) + 6 * n := by
    rw [← wb_zero_aux]
    simp [wb, List.range_eq_range']
  have h2 : wl A (ordUp n A n) = wl A (List.range n) :=
    ((ordUp_perm n A h).map _).sum_eq
  have h3 := wl_range A n
  omega

end model

end MinDegST.Greedy
end

section
set_option autoImplicit false

namespace MinDegST.Greedy
open MinDegST.RAM MinDegST.AddOne CongruencyTU Function

def prog : Stmt := .seq relocate (.seq mainPart writeOut)

/-! ## The instance -/

section inst
variable (n : ℕ) (adj : Fin n → List (Fin n))

/-- The adjacency lists as lists of natural numbers. -/
def natAdj (v : ℕ) : List ℕ := if h : v < n then (adj ⟨v, h⟩).map Fin.val else []

def record (A : ℕ → List ℕ) (v : ℕ) : List ℤ := (len A v : ℤ) :: (A v).map fun w : ℕ => (w : ℤ)

theorem record_length (A : ℕ → List ℕ) (v : ℕ) : (record A v).length = len A v + 1 := by
  simp [record, len]

theorem natAdj_val (v : Fin n) : natAdj n adj v.val = (adj v).map Fin.val := by
  simp [natAdj, v.isLt]

theorem encAdj_eq (m : ℕ) : encAdj n m adj =
    [(n : ℤ), (m : ℤ)] ++ (List.range n).flatMap (record (natAdj n adj)) := by
  unfold encAdj
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine List.flatMap_congr (fun v _ => ?_)
  simp [record, len, natAdj_val, Function.comp_def]

theorem flat_length (A : ℕ → List ℕ) (v : ℕ) :
    ((List.range v).flatMap (record A)).length = off A v := by
  rw [List.length_flatMap, off]
  congr 1
  exact List.map_congr_left (fun w _ => record_length A w)

theorem flat_getD (A : ℕ → List ℕ) (v i : ℕ) (hv : v < n) (hi : i < len A v + 1) :
    ((List.range n).flatMap (record A)).getD (off A v + i) 0 = (record A v).getD i 0 := by
  have hsplit : List.range n = List.range (v + 1) ++ List.range' (v + 1) (n - (v + 1)) := by
    rw [List.range_eq_range', List.range_eq_range']
    have := List.range'_append (s := 0) (m := v + 1) (n := n - (v + 1)) (step := 1)
    simp only [Nat.one_mul, Nat.zero_add] at this
    rw [this]
    congr 1
    omega
  rw [hsplit, List.range_succ, List.flatMap_append, List.flatMap_append, List.flatMap_singleton]
  have hl := flat_length A v
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by rw [List.length_append, hl, record_length]; omega),
    List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

end inst

/-! ## The counting argument -/

theorem count_bound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 1 ≤ n)
    (I : Finset (Fin n))
    (hdom : ∀ u, ∃ v ∈ I, (v = u ∨ G.Adj v u) ∧ G.degree v ≤ G.degree u) :
    (n : ℝ) ^ 2 / ((n : ℝ) + 2 * G.edgeFinset.card) ≤ (I.card : ℝ) := by
  classical
  choose f hfI hfadj hfdeg using hdom
  have hpos : ∀ v : Fin n, (0 : ℝ) < (G.degree v : ℝ) + 1 := fun v => by positivity
  have hsum : ∑ u : Fin n, ((G.degree u : ℝ) + 1) = (n : ℝ) + 2 * G.edgeFinset.card := by
    rw [Finset.sum_add_distrib]
    have h := G.sum_degrees_eq_twice_card_edges
    have h' : ∑ u : Fin n, (G.degree u : ℝ) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast h
    rw [h']
    simp [add_comm]
  have hCS : (n : ℝ) ^ 2 / ((n : ℝ) + 2 * G.edgeFinset.card) ≤
      ∑ u : Fin n, 1 / ((G.degree u : ℝ) + 1) := by
    have h := Finset.sq_sum_div_le_sum_sq_div (Finset.univ : Finset (Fin n))
      (fun _ => (1 : ℝ)) (g := fun u => (G.degree u : ℝ) + 1) (fun u _ => hpos u)
    rw [hsum] at h
    simpa using h
  refine le_trans hCS ?_
  have h1 : ∑ u : Fin n, 1 / ((G.degree u : ℝ) + 1) ≤
      ∑ u : Fin n, 1 / ((G.degree (f u) : ℝ) + 1) := by
    refine Finset.sum_le_sum (fun u _ => ?_)
    refine one_div_le_one_div_of_le (hpos _) ?_
    have : (G.degree (f u) : ℝ) ≤ G.degree u := by exact_mod_cast hfdeg u
    linarith
  refine le_trans h1 ?_
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := I) (fun u _ => hfI u)]
  have h2 : ∀ v ∈ I, ∑ u ∈ Finset.univ.filter (fun u => f u = v),
      1 / ((G.degree (f u) : ℝ) + 1) ≤ 1 := by
    intro v _
    have e : ∑ u ∈ Finset.univ.filter (fun u => f u = v), 1 / ((G.degree (f u) : ℝ) + 1)
        = ∑ _u ∈ Finset.univ.filter (fun u => f u = v), 1 / ((G.degree v : ℝ) + 1) := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      rw [(Finset.mem_filter.mp hu).2]
    rw [e, Finset.sum_const, nsmul_eq_mul, mul_one_div, div_le_one (hpos v)]
    have hsub : Finset.univ.filter (fun u => f u = v) ⊆ insert v (G.neighborFinset v) := by
      intro u hu
      have hfu := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      rcases hfadj u with h | h
      · exact Or.inl (h.symm.trans hfu)
      · exact Or.inr (hfu ▸ h)
    have := le_trans (Finset.card_le_card hsub) (Finset.card_insert_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    exact_mod_cast this
  refine le_trans (Finset.sum_le_sum h2) ?_
  simp

end MinDegST.Greedy

namespace MinDegST.AddOne
open MinDegST.RAM MinDegST.Greedy CongruencyTU Function

/-- **Lemma 17.5** ([Hoc97]). One deterministic word-RAM program and a constant `K > 0` such that:
for every simple graph `G` on `Fin n` with `n ≥ 1` and `m` edges, given by adjacency lists `adj`
(each list in any order), the program halts within `K · (n + m) + K` steps and outputs the nodes of
an independent set `I` of `G` with `|I| ≥ n² / (n + 2m)`. -/
theorem chk_lemma_17_5 :
    ∃ (P : CongruencyTU.Program) (width : ℕ) (K : ℝ), Deterministic P ∧ 0 < K ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)),
        1 ≤ n → IsAdjListsOf G adj →
          WordBounded P (encAdj n (numEdges G) adj) width (n + numEdges G) ∧
          HaltsWithin P (encAdj n (numEdges G) adj) (K * ((n : ℝ) + numEdges G) + K)
            (fun out => ∃ I : Finset (Fin n), EncodesSet out I ∧
              (∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) ∧
              (n : ℝ) ^ 2 / ((n : ℝ) + 2 * numEdges G) ≤ (I.card : ℝ)) := by
  refine ⟨program prog, Nat.size 200 + 1, 1000, deterministic_program _, by norm_num, ?_⟩
  intro n G adj hn hadj
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = numEdges G := ⟨_, rfl⟩
  rw [← hm]
  have hmc : m = G.edgeFinset.card := by
    rw [hm, numEdges, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]
  obtain ⟨A, hA⟩ : ∃ A, A = natAdj n adj := ⟨_, rfl⟩
  have hAv : ∀ v : Fin n, A v.val = (adj v).map Fin.val := fun v => hA ▸ natAdj_val n adj v
  have hmemA : ∀ v w : Fin n, w.val ∈ A v.val ↔ G.Adj v w := by
    intro v w
    rw [hAv, List.mem_map_of_injective Fin.val_injective]
    exact (hadj v).2 w
  have hlen : ∀ v : Fin n, len A v.val = G.degree v := by
    intro v
    rw [len, hAv, List.length_map, ← List.toFinset_card_of_nodup (hadj v).1,
      ← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1
    ext w
    rw [List.mem_toFinset, SimpleGraph.mem_neighborFinset]
    exact (hadj v).2 w
  have hdeg_lt : ∀ v < n, len A v < n := by
    intro v hv
    have h := G.degree_lt_card_verts ⟨v, hv⟩
    rw [← hlen, Fintype.card_fin] at h
    exact h
  have hnb_lt : ∀ v < n, ∀ w ∈ A v, w < n := by
    intro v hv w hw
    rw [hAv ⟨v, hv⟩, List.mem_map] at hw
    obtain ⟨u, _, rfl⟩ := hw
    exact u.isLt
  have hoff : off A n = n + 2 * m := by
    have h1 : off A n = ∑ v ∈ Finset.range n, (len A v + 1) := by
      unfold off
      rfl
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun v => len A v + 1)]
    simp only [hlen]
    rw [Finset.sum_add_distrib, G.sum_degrees_eq_twice_card_edges, ← hmc]
    simp [add_comm]
  have hI : encAdj n m adj = [(n : ℤ), (m : ℤ)] ++ (List.range n).flatMap (record A) :=
    hA ▸ encAdj_eq n adj m
  have hIlen : (encAdj n m adj).length = L n A := by
    rw [hI, List.length_append, flat_length]
    rfl
  obtain ⟨σ0, hσ0⟩ : ∃ σ0 : Regs, σ0 = (initState (encAdj n m adj)).reg := ⟨_, rfl⟩
  have hLval : L n A = 2 + n + 2 * m := by unfold L; omega
  obtain ⟨V, hVdef⟩ : ∃ V, V = 200 * (n + m + 2) := ⟨_, rfl⟩
  have s0 : σ0 0 = (L n A : ℤ) := by
    rw [hσ0, ← hIlen]; rfl
  have sk : ∀ j, σ0 (j + 1) = (encAdj n m adj).getD j 0 := by
    intro j
    rw [hσ0]
    simp [initState]
  have s1 : σ0 1 = (n : ℤ) := by rw [sk 0, hI]; rfl
  have s2 : σ0 2 = (m : ℤ) := by rw [sk 1, hI]; rfl
  have srec : ∀ v < n, ∀ i < len A v + 1, σ0 (3 + off A v + i) = (record A v).getD i 0 := by
    intro v hv i hi
    rw [show 3 + off A v + i = (off A v + i + 2) + 1 by omega, sk, hI,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    rw [← flat_getD n A v i hv hi, List.getD_eq_getElem?_getD]
    simp
  have hbinit : Bounded V (initState (encAdj n m adj)).reg := by
    refine bounded_init _ (by rw [hIlen]; omega) (fun z hz => ?_)
    rw [hI, List.mem_append] at hz
    rcases hz with hz | hz
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl <;> simp only [Int.natAbs_natCast] <;> omega
    · rw [List.mem_flatMap] at hz
      obtain ⟨v, hv, hz⟩ := hz
      rw [List.mem_range] at hv
      simp only [record, List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | ⟨w, hw, rfl⟩
      · have := hdeg_lt v hv
        rw [Int.natAbs_natCast]; omega
      · have := hnb_lt v hv w hw
        rw [Int.natAbs_natCast]; omega
  obtain ⟨S, hS⟩ : ∃ S, S = greedy A (ordUp n A n) := ⟨_, rfl⟩
  have hSsub : ∀ v ∈ S, v < n := fun v hv =>
    ((mem_ordUp n A).mp ((greedy_sublist A _).subset (hS ▸ hv))).1
  have hSnd : S.Nodup := hS ▸ (ordUp_nodup n A n).sublist (greedy_sublist A _)
  have hSlen : S.length ≤ n :=
    hS ▸ le_trans (greedy_sublist A _).length_le (ordUp_length_le n A hdeg_lt n le_rfl)
  have hwb := wb_zero n A hdeg_lt
  rw [hoff] at hwb
  -- the run
  have hrun : Runs V prog (initState (encAdj n m adj)).reg (fun k σ' =>
      k ≤ 100 * (n + m) + 1000 ∧ outputRegs σ' = S.map (fun v : ℕ => (v : ℤ))) := by
    rw [← hσ0] at hbinit ⊢
    unfold prog
    refine r_seq (relocate_spec σ0 (L n A) m (by omega) s0 s2 hbinit (by omega) _ ?_)
    intro k1 σ1 B hk1 hB h10 h11 hcopy hzero hb1
    have hHval : H n A B = B + L n A + 32 := rfl
    have g : Good n A V B σ0 := by
      refine ⟨hdeg_lt, hnb_lt, by omega, by omega, s1, ?_, ?_⟩
      · intro v hv
        have h := srec v hv 0 (by omega)
        simpa [record] using h
      · intro v hv j hj
        have h := srec v hv (j + 1) (by omega)
        rw [show 3 + off A v + 1 + j = 3 + off A v + (j + 1) by omega, h]
        have hj' : j < (A v).length := hj
        simp [record, hj']
        try rfl
    have hz : ∀ a, H n A B ≤ a → σ1 a = 0 := by
      intro a ha
      refine hzero a (by omega) ?_
      have e : a = (a - 1) + 1 := by omega
      rw [e, sk, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
    refine r_seq (r_mono (r_bounded hb1 (MinDegST.Greedy.mainPart_spec n A V B σ0 g σ1 h10 h11
      (fun p hp => hcopy p (Or.inl hp)) hz)) ?_)
    rintro k2 σ2 ⟨⟨hk2, m1, mc, mo⟩, hb2⟩
    rw [← hS] at mc
    have hB64 : 64 ≤ B := by omega
    refine writeOut_spec σ2 (H n A B + 4 * n) S.length m1 mc (by omega) (by omega) hb2 (by omega) _ ?_
    intro k3 σ3 hk3 o0 oj
    refine ⟨by omega, outputRegs_eq (by rw [o0, List.length_map]) (fun i hi => ?_)⟩
    rw [List.length_map] at hi
    rw [oj (i + 1) (by omega) (by omega), List.getElem_map,
      show H n A B + 4 * n + (i + 1) = H n A B + 4 * n + 1 + i by omega]
    subst hS
    exact mo i hi
  refine haltsWithin_of_runs (V := V) (C := 200) hbinit (by omega) (r_mono hrun ?_)
  rintro k σ' ⟨hk, hout⟩
  refine ⟨?_, ?_⟩
  · have : (k : ℝ) ≤ 100 * ((n : ℝ) + m) + 1000 := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ (n : ℝ) + m := by positivity
    linarith
  rw [hout]
  obtain ⟨l, hl⟩ : ∃ l : List (Fin n), l = S.pmap Fin.mk hSsub := ⟨_, rfl⟩
  have hlval : l.map Fin.val = S := by
    rw [hl, List.map_pmap]
    simp
  have hmeml : ∀ v : Fin n, v ∈ l.toFinset ↔ v.val ∈ S := by
    intro v
    rw [List.mem_toFinset, ← List.mem_map_of_injective Fin.val_injective, hlval]
  have hlnd : l.Nodup := List.Nodup.of_map Fin.val (hlval.symm ▸ hSnd)
  have hspec := greedy_spec n A
    (fun v hv w hw h => (hmemA ⟨w, hw⟩ ⟨v, hv⟩).mpr ((hmemA ⟨v, hv⟩ ⟨w, hw⟩).mp h).symm)
    (fun v hv h => G.irrefl ((hmemA ⟨v, hv⟩ ⟨v, hv⟩).mp h))
    (ordUp n A n) (fun v hv => ((mem_ordUp n A).mp hv).1) (ordUp_sorted n A n)
  rw [← hS] at hspec
  refine ⟨l.toFinset, ⟨l, hlnd, rfl, ?_⟩, ?_, ?_⟩
  · conv_lhs => rw [← hlval]
    rw [List.map_map]
    rfl
  · intro u hu v hv h
    rw [hmeml] at hu hv
    exact hspec.1 u.val hu v.val hv ((hmemA u v).mpr h)
  · rw [hmc]
    refine count_bound G hn _ (fun u => ?_)
    have hu : u.val ∈ ordUp n A n :=
      (mem_ordUp n A).mpr ⟨u.isLt, hdeg_lt _ u.isLt⟩
    obtain ⟨w, hwS, hw, hwdeg⟩ := hspec.2 u.val hu
    have hwn := hSsub w hwS
    refine ⟨⟨w, hwn⟩, (hmeml _).mpr hwS, ?_, ?_⟩
    · rcases hw with hw | hw
      · exact Or.inl (Fin.ext hw)
      · exact Or.inr ((hmemA ⟨w, hwn⟩ u).mp hw)
    · rw [← hlen, ← hlen]
      exact hwdeg

end MinDegST.AddOne
end

theorem solution : type_of% @MinDegST.AddOne.chk_lemma_17_5 := @MinDegST.AddOne.chk_lemma_17_5
