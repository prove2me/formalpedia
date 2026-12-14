-- Prove2me | solution 1 for LowRankShifts.MatPoly.theorem_2_5
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T14:18:12.877435+00:00
-- url     : https://prove2.me/submissions/7ef40a33-7a0f-4be6-ba03-0f046a331cdf

import Mathlib
import Definitions.hex_5e.hex_66.Def_LowRankShifts_MatPoly_MatPoly
import Definitions.hex_51.hex_33.Def_LowRankShifts_MatPoly_Machine
import Definitions.hex_0a.hex_3e.Def_LowRankShifts_MatPoly_Inputs

set_option autoImplicit false

universe u

open LowRankShifts.MatPoly

namespace DisA0de7502

section Generic

variable {F : Type} [Field F] [DecidableEq F]

/-- Erase the field memory cell `x`. -/
def er (x : ℤ) (σ : Config F) : Config F := { σ with mem := Function.update σ.mem x 0 }

/-- `v` is congruent modulo `n` to an integer of absolute value at most `B`. -/
def GoodV (n B : ℕ) (v : ℤ) : Prop := ∃ a : ℤ, |a| ≤ (B : ℤ) ∧ (n : ℤ) ∣ v - a

/-- Every index register and every index memory cell is `GoodV`. -/
def InvC (n B : ℕ) (σ : Config F) : Prop :=
  (∀ r, GoodV n B (σ.ireg r)) ∧ (∀ y, GoodV n B (σ.imem y))

lemma good_mono {n B B' : ℕ} {v : ℤ} (h : GoodV n B v) (hB : B ≤ B') : GoodV n B' v := by
  obtain ⟨a, ha, hd⟩ := h
  exact ⟨a, ha.trans (by exact_mod_cast hB), hd⟩

lemma good_zero (n B : ℕ) : GoodV n B 0 := ⟨0, by simp, by simp⟩

lemma good_add {n B : ℕ} {v w : ℤ} (hv : GoodV n B v) (hw : GoodV n B w) :
    GoodV n (2 * B + 1) (v + w) := by
  obtain ⟨a, ha, hda⟩ := hv
  obtain ⟨b, hb, hdb⟩ := hw
  refine ⟨a + b, ?_, ?_⟩
  · rw [abs_le] at ha hb ⊢
    push_cast
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · have e : v + w - (a + b) = (v - a) + (w - b) := by ring
    rw [e]; exact dvd_add hda hdb

lemma good_sub {n B : ℕ} {v w : ℤ} (hv : GoodV n B v) (hw : GoodV n B w) :
    GoodV n (2 * B + 1) (v - w) := by
  obtain ⟨a, ha, hda⟩ := hv
  obtain ⟨b, hb, hdb⟩ := hw
  refine ⟨a - b, ?_, ?_⟩
  · rw [abs_le] at ha hb ⊢
    push_cast
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · have e : v - w - (a - b) = (v - a) - (w - b) := by ring
    rw [e]; exact dvd_sub hda hdb

lemma good_add_one {n B : ℕ} {v : ℤ} (hv : GoodV n B v) : GoodV n (2 * B + 1) (v + 1) := by
  obtain ⟨a, ha, hda⟩ := hv
  refine ⟨a + 1, ?_, ?_⟩
  · rw [abs_le] at ha ⊢
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  · have e : v + 1 - (a + 1) = v - a := by ring
    rw [e]; exact hda

lemma good_sub_one {n B : ℕ} {v : ℤ} (hv : GoodV n B v) : GoodV n (2 * B + 1) (v - 1) := by
  obtain ⟨a, ha, hda⟩ := hv
  refine ⟨a - 1, ?_, ?_⟩
  · rw [abs_le] at ha ⊢
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  · have e : v - 1 - (a - 1) = v - a := by ring
    rw [e]; exact hda

lemma good_update {α : Type} [DecidableEq α] {n B : ℕ} {f : α → ℤ} (hf : ∀ r, GoodV n B (f r))
    (d : α) {v : ℤ} (hv : GoodV n B v) : ∀ r, GoodV n B (Function.update f d v r) := by
  intro r
  by_cases h : r = d
  · subst h; simpa using hv
  · rw [Function.update_of_ne h]; exact hf r

lemma writeVec_zero (m : ℤ → F) (base : ℤ) (w : Fin 0 → F) : writeVec m base w = m := by
  funext z
  simp only [writeVec]
  rw [dif_neg]
  intro h
  have h2 := h.2
  push_cast at h2
  omega

lemma readVec_zero (m : ℤ → F) (base : ℤ) : readVec 0 m base = (0 : Fin 0 → F) := by
  funext k; exact k.elim0

lemma upd3 (m : ℤ → F) (x y : ℤ) (v : F) :
    Function.update (Function.update (Function.update m x 0) y v) x 0 =
      Function.update (Function.update m y v) x 0 := by
  funext z
  by_cases hz : z = x <;> by_cases hy : z = y <;> simp [Function.update_apply, hz, hy]

lemma er_er (x : ℤ) (σ : Config F) : er x (er x σ) = er x σ := by
  cases σ; simp [er, Function.update_idem]

lemma bind_congr_supp {α β : Type} (p : PMF α) (f g : α → PMF β)
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext b
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : p a = 0
  · simp [ha]
  · rw [h a ((PMF.mem_support_iff p a).2 ha)]

lemma er_eq_of (x : ℤ) (σ τ : Config F) (hpc : σ.pc = τ.pc) (hreg : σ.reg = τ.reg)
    (hireg : σ.ireg = τ.ireg) (hmem : ∀ y, y ≠ x → σ.mem y = τ.mem y)
    (himem : σ.imem = τ.imem) (hops : σ.ops = τ.ops) (hq : σ.queries = τ.queries)
    (hst : σ.status = τ.status) : er x σ = er x τ := by
  rcases σ with ⟨pc, reg, ireg, mem, imem, ops, queries, status⟩
  rcases τ with ⟨pc', reg', ireg', mem', imem', ops', queries', status'⟩
  simp only at hpc hreg hireg hmem himem hops hq hst
  subst hpc hreg hireg himem hops hq hst
  have hm : Function.update mem x 0 = Function.update mem' x 0 := by
    funext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [Function.update_of_ne hy, hmem y hy]
  simp only [er, hm]

/-- One step commutes with erasing a cell that the current instruction does not load. -/
lemma step_er (samp : PMF F) (O : VecOracle F 0 0) (Pr : Program F) (x : ℤ) (σ : Config F)
    (h : ∀ d i, Pr[σ.pc]? = some (Instr.load d i) → σ.ireg i ≠ x) :
    (step samp O Pr σ).map (er x) = (step samp O Pr (er x σ)).map (er x) := by
  rcases σ with ⟨pc, reg, ireg, mem, imem, ops, queries, status⟩
  have h' : ∀ d i, Pr[pc]? = some (Instr.load d i) → ireg i ≠ x := h
  cases status with
  | halted acc base =>
    simp only [er, step, PMF.pure_map, Function.update_idem]
  | running =>
    simp only [er, step]
    cases hP : Pr[pc]? with
    | none =>
      simp only [er, PMF.pure_map, Function.update_idem]
    | some ins =>
      cases ins
      case load d i =>
        have hne := h' d i hP
        simp only [er, exec, PMF.pure_map, Config.tick, Function.update_idem,
          Function.update_of_ne hne]
      case store i a =>
        simp only [er, exec, PMF.pure_map, Config.tick, upd3]
      case jeq a b L =>
        simp only [exec, PMF.pure_map]
        split_ifs <;> simp only [er, Config.jumpTo, Config.tick, Function.update_idem]
      case ijle a b L =>
        simp only [exec, PMF.pure_map]
        split_ifs <;> simp only [er, Config.jumpTo, Config.tick, Function.update_idem]
      case sample d =>
        simp only [er, exec, PMF.map_comp, Function.comp_def, Config.tick, Function.update_idem]
      case query s t =>
        simp only [er, exec, PMF.map_comp, Function.comp_def, readVec_zero, writeVec_zero,
          Function.update_idem]
      all_goals simp only [er, exec, PMF.pure_map, Config.tick, Config.jumpTo, Function.update_idem]

/-- One step preserves the invariant, with a doubled bound. -/
lemma inv_step (samp : PMF F) {qa qb : ℕ} (O : VecOracle F qa qb) (Pr : Program F) {n B : ℕ}
    (σ τ : Config F) (hσ : InvC n B σ) (hτ : τ ∈ (step samp O Pr σ).support) :
    InvC n (2 * B + 1) τ := by
  rcases σ with ⟨pc, reg, ireg, mem, imem, ops, queries, status⟩
  have hr : ∀ r, GoodV n B (ireg r) := hσ.1
  have hm : ∀ y, GoodV n B (imem y) := hσ.2
  have hB : B ≤ 2 * B + 1 := by omega
  have hr' : ∀ r, GoodV n (2 * B + 1) (ireg r) := fun r => good_mono (hr r) hB
  have hm' : ∀ y, GoodV n (2 * B + 1) (imem y) := fun y => good_mono (hm y) hB
  cases status with
  | halted acc base =>
    simp only [step, PMF.mem_support_pure_iff] at hτ
    subst hτ; exact ⟨hr', hm'⟩
  | running =>
    simp only [step] at hτ
    cases hP : Pr[pc]? with
    | none =>
      simp only [hP, PMF.mem_support_pure_iff] at hτ
      subst hτ; exact ⟨hr', hm'⟩
    | some ins =>
      simp only [hP] at hτ
      cases ins
      case sample d =>
        simp only [exec, PMF.mem_support_map_iff] at hτ
        obtain ⟨c, _, rfl⟩ := hτ
        exact ⟨hr', hm'⟩
      case query s t =>
        simp only [exec, PMF.mem_support_map_iff] at hτ
        obtain ⟨w, _, rfl⟩ := hτ
        exact ⟨hr', hm'⟩
      case jeq a b L =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        split_ifs <;> exact ⟨hr', hm'⟩
      case ijle a b L =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        split_ifs <;> exact ⟨hr', hm'⟩
      case iset0 d =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨good_update hr' d (good_zero _ _), hm'⟩
      case icopy d a =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨good_update hr' d (hr' a), hm'⟩
      case iinc d =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨good_update hr' d (good_add_one (hr d)), hm'⟩
      case idec d =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨good_update hr' d (good_sub_one (hr d)), hm'⟩
      case iadd d a b =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨good_update hr' d (good_add (hr a) (hr b)), hm'⟩
      case isub d a b =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨good_update hr' d (good_sub (hr a) (hr b)), hm'⟩
      case iload d i =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨good_update hr' d (hm' (ireg i)), hm'⟩
      case istore i a =>
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨hr', good_update hm' (ireg i) (hr' a)⟩
      all_goals
        simp only [exec, PMF.mem_support_pure_iff] at hτ
        subst hτ
        exact ⟨hr', hm'⟩

lemma run_zero' (samp : PMF F) {qa qb : ℕ} (O : VecOracle F qa qb) (Pr : Program F)
    (σ : Config F) : run samp O Pr 0 σ = PMF.pure σ := rfl

lemma run_succ' (samp : PMF F) {qa qb : ℕ} (O : VecOracle F qa qb) (Pr : Program F) (t : ℕ)
    (σ : Config F) : run samp O Pr (t + 1) σ = (run samp O Pr t σ).bind (step samp O Pr) := rfl

/-- The bound after `t` steps. -/
def bnd : ℕ → ℕ
  | 0 => 1
  | t + 1 => 2 * bnd t + 1

lemma bnd_succ (t : ℕ) : bnd (t + 1) = 2 * bnd t + 1 := rfl

lemma bnd_mono : Monotone bnd :=
  monotone_nat_of_le_succ (fun t => by rw [bnd_succ]; omega)

lemma run_inv (samp : PMF F) {qa qb : ℕ} (O : VecOracle F qa qb) (Pr : Program F) {n : ℕ}
    (σ0 : Config F) (h0 : InvC n 1 σ0) :
    ∀ t, ∀ τ ∈ (run samp O Pr t σ0).support, InvC n (bnd t) τ := by
  intro t
  induction t with
  | zero =>
    intro τ hτ
    rw [run_zero', PMF.mem_support_pure_iff] at hτ
    subst hτ; exact h0
  | succ t ih =>
    intro τ hτ
    rw [run_succ', PMF.mem_support_bind_iff] at hτ
    obtain ⟨σ, hσ, hτ⟩ := hτ
    rw [bnd_succ]
    exact inv_step samp O Pr σ τ (ih σ hσ) hτ

lemma run_er (samp : PMF F) (O : VecOracle F 0 0) (Pr : Program F) {n : ℕ} (x : ℤ)
    (N : ℕ) (hx : ¬ GoodV n (bnd N) x) (σ0 : Config F) (h0 : InvC n 1 σ0) :
    ∀ t ≤ N, (run samp O Pr t σ0).map (er x) = (run samp O Pr t (er x σ0)).map (er x) := by
  have h0' : InvC n 1 (er x σ0) := h0
  have key : ∀ t < N, ∀ σ1 : Config F, InvC n 1 σ1 →
      (run samp O Pr (t + 1) σ1).map (er x) =
        ((run samp O Pr t σ1).map (er x)).bind (fun σ => (step samp O Pr σ).map (er x)) := by
    intro t ht σ1 hσ1
    rw [run_succ', PMF.map_bind, PMF.bind_map]
    apply bind_congr_supp
    intro σ hσ
    have hinv := run_inv samp O Pr σ1 hσ1 t σ hσ
    show (step samp O Pr σ).map (er x) = (step samp O Pr (er x σ)).map (er x)
    apply step_er
    intro d i _ heq
    apply hx
    rw [← heq]
    exact good_mono (hinv.1 i) (bnd_mono (Nat.le_of_lt ht))
  intro t
  induction t with
  | zero => intro _; simp only [run_zero', PMF.pure_map, er_er]
  | succ t ih =>
    intro ht
    rw [key t (by omega) σ0 h0, key t (by omega) (er x σ0) h0', ih (by omega)]

lemma verdict_law_eq (samp : PMF F) (O : VecOracle F 0 0) (Pr : Program F) {n : ℕ} (x : ℤ)
    (N : ℕ) (hx : ¬ GoodV n (bnd N) x) (σ0 σ1 : Config F) (h0 : InvC n 1 σ0) (h1 : InvC n 1 σ1)
    (he : er x σ0 = er x σ1) :
    (run samp O Pr N σ0).map verdict = (run samp O Pr N σ1).map verdict := by
  have hv : ∀ μ : PMF (Config F), μ.map verdict = (μ.map (er x)).map verdict := by
    intro μ
    rw [PMF.map_comp] <;> rfl
  rw [hv, hv (run samp O Pr N σ1), run_er samp O Pr x N hx σ0 h0 N le_rfl,
    run_er samp O Pr x N hx σ1 h1 N le_rfl, he]

lemma probOut_false_of_true (μ : PMF (Config F))
    (h : probOut μ verdict (some true) = 1) : probOut μ verdict (some false) = 0 := by
  unfold probOut at h ⊢
  have h1 : (μ.map verdict) (some true) = 1 := by
    rwa [ENNReal.toReal_eq_one_iff] at h
  rw [PMF.apply_eq_one_iff] at h1
  have h2 : (μ.map verdict) (some false) = 0 := by
    rw [PMF.apply_eq_zero_iff, h1]
    simp
  simp [h2]

end Generic

section Concrete

lemma not_good (M : ℕ) : ¬ GoodV (2 * M + 1 + 1) M ((M : ℤ) + 1) := by
  rintro ⟨a, ha, hd⟩
  rw [abs_le] at ha
  have h1 : ((M : ℤ) + 1) - a = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hd
    rw [abs_lt]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  linarith [ha.2]

lemma getD_good {n B : ℕ} {l : List ℤ} (hl : ∀ v ∈ l, GoodV n B v) (r : ℕ) :
    GoodV n B (l.getD r 0) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : l[r]? with
  | none => simpa using good_zero n B
  | some v => simpa using hl v (List.mem_of_getElem? h)

lemma matList_length {F : Type} [Field F] {n m : ℕ} (A : Matrix (Fin n) (Fin m) F) :
    (matList A).length = n * m := by
  unfold matList
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange]
  rw [List.map_const', List.sum_replicate_nat, List.length_finRange]

lemma inv_init {F : Type} [Field F] (n : ℕ) (A : Fin 0 → Matrix (Fin n) (Fin n) F)
    (C : Matrix (Fin n) (Fin n) F) :
    InvC n 1 (verifierInput ([] : MatPolynomial F 0) 1 A C) := by
  refine ⟨fun r => ?_, fun y => ?_⟩
  · simp only [verifierInput, initConfig]
    apply getD_good
    intro v hv
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp [size]⟩
  · have hl : ∀ v ∈ blockStarts ((tupleBlocks A ++
        [matList C, coeffBlock ([] : MatPolynomial F 0)]).map List.length) ++
        wordCode ([] : MatPolynomial F 0), GoodV n 1 v := by
      intro v hv
      have e : blockStarts ((tupleBlocks A ++
          [matList C, coeffBlock ([] : MatPolynomial F 0)]).map List.length) ++
          wordCode ([] : MatPolynomial F 0) =
            [((0 : ℕ) : ℤ), (((0 + (matList C).length : ℕ)) : ℤ)] := by
        first
          | rfl
          | simp [blockStarts, tupleBlocks, coeffBlock, wordCode]
      rw [e] at hv
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl <;> exact ⟨0, by simp, by simp [matList_length]⟩
    simp only [verifierInput, initConfig, listMem]
    split_ifs
    · exact getD_good hl _
    · exact good_zero _ _

/-- The hidden matrix: a single `1` in row `0`, column `M + 1`. -/
def C1mat (M : ℕ) : Matrix (Fin (2 * M + 1 + 1)) (Fin (2 * M + 1 + 1)) (ZMod 2) :=
  fun i j => if (i : ℕ) = 0 ∧ (j : ℕ) = M + 1 then 1 else 0

lemma C1mat_ne_zero (M : ℕ) :
    (0 : Matrix (Fin (2 * M + 1 + 1)) (Fin (2 * M + 1 + 1)) (ZMod 2)) ≠ C1mat M := by
  intro h
  have := congrFun (congrFun h 0) ⟨M + 1, by omega⟩
  simp [C1mat] at this

lemma flatMap_finRange_succ {α : Type} {m : ℕ} (f : Fin (m + 1) → List α) :
    (List.finRange (m + 1)).flatMap f = f 0 ++ (List.finRange m).flatMap (fun i => f i.succ) := by
  rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]

lemma getD_zero_of_all {α : Type} [Zero α] {l : List α} (h : ∀ v ∈ l, v = 0) (p : ℕ) :
    l.getD p 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  cases hp : l[p]? with
  | none => rfl
  | some v => exact h v (List.mem_of_getElem? hp)

lemma matList_zero_getD (m p : ℕ) :
    (matList (0 : Matrix (Fin m) (Fin m) (ZMod 2))).getD p 0 = 0 := by
  apply getD_zero_of_all
  intro v hv
  simp only [matList, List.mem_flatMap, List.mem_map] at hv
  obtain ⟨i, _, j, _, rfl⟩ := hv
  rfl

lemma matList_C1_getD (M p : ℕ) (hp : p ≠ M + 1) : (matList (C1mat M)).getD p 0 = 0 := by
  unfold matList
  rw [flatMap_finRange_succ]
  by_cases hlt : p < 2 * M + 1 + 1
  · rw [List.getD_append, List.getD_eq_getElem]
    · simp [C1mat, hp]
    · simpa using hlt
    · simpa using hlt
  · rw [not_lt] at hlt
    rw [List.getD_append_right]
    swap
    · simpa using hlt
    apply getD_zero_of_all
    intro v hv
    simp only [List.mem_flatMap, List.mem_map] at hv
    obtain ⟨i, _, j, _, rfl⟩ := hv
    simp [C1mat]

lemma er_init_eq (M : ℕ) (A : Fin 0 → Matrix (Fin (2 * M + 1 + 1)) (Fin (2 * M + 1 + 1)) (ZMod 2)) :
    er ((M : ℤ) + 1) (verifierInput ([] : MatPolynomial (ZMod 2) 0) 1 A 0) =
      er ((M : ℤ) + 1) (verifierInput ([] : MatPolynomial (ZMod 2) 0) 1 A (C1mat M)) := by
  apply er_eq_of
  · rfl
  · rfl
  · rfl
  · intro y hy
    simp only [verifierInput, initConfig, tupleBlocks, coeffBlock, List.ofFn_zero, List.map_nil,
      List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil, listMem]
    by_cases h0 : 0 ≤ y
    · rw [if_pos h0, if_pos h0, matList_zero_getD, matList_C1_getD]
      omega
    · rw [if_neg h0, if_neg h0]
  · simp [verifierInput, initConfig, tupleBlocks, coeffBlock, matList_length]
  · rfl
  · rfl
  · rfl

end Concrete

end DisA0de7502

open DisA0de7502 in
theorem solution : ¬ (∃ C' : ℝ, ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
      ∃ R : Program F, ∀ (ℓ n : ℕ) (P : MatPolynomial F ℓ) (k : ℕ), 1 ≤ k →
        ∀ (A : Fin ℓ → Matrix (Fin n) (Fin n) F) (C : Matrix (Fin n) (Fin n) F)
          (O : VecOracle F 0 0),
          let T : ℝ := C' * (k : ℝ) * (size P : ℝ) * (degree P : ℝ) * (n : ℝ) ^ 2 + C'
          RunsWithin (PMF.uniformOfFintype F) O R (verifierInput P k A C) T 0 ∧
          (eval P A = C →
            probOut (finalLaw (PMF.uniformOfFintype F) O R (verifierInput P k A C) T 0)
              verdict (some true) = 1) ∧
          (eval P A ≠ C →
            1 - (Fintype.card F : ℝ) ^ (-(k : ℤ)) ≤
              probOut (finalLaw (PMF.uniformOfFintype F) O R (verifierInput P k A C) T 0)
                verdict (some false))) := by
  intro H
  obtain ⟨C', hC'⟩ := H
  obtain ⟨R, hR⟩ := hC' (ZMod 2)
  set N : ℕ := stepBudget C' 0 with hN
  set M : ℕ := bnd N with hM
  let A : Fin 0 → Matrix (Fin (2 * M + 1 + 1)) (Fin (2 * M + 1 + 1)) (ZMod 2) :=
    fun i => Fin.elim0 i
  let O : VecOracle (ZMod 2) 0 0 := fun _ => PMF.pure 0
  have h0 := hR 0 (2 * M + 1 + 1) [] 1 le_rfl A 0 O
  have h1 := hR 0 (2 * M + 1 + 1) [] 1 le_rfl A (C1mat M) O
  simp only [size, List.length_nil, Nat.cast_zero, mul_zero, zero_mul, zero_add] at h0 h1
  obtain ⟨_, h0c, _⟩ := h0
  obtain ⟨_, _, h1s⟩ := h1
  have he : eval ([] : MatPolynomial (ZMod 2) 0) A = 0 := by simp [eval]
  have hne : eval ([] : MatPolynomial (ZMod 2) 0) A ≠ C1mat M := by
    rw [he]; exact C1mat_ne_zero M
  have ht := h0c he
  have hs := h1s hne
  have hlaw : (finalLaw (PMF.uniformOfFintype (ZMod 2)) O R
      (verifierInput ([] : MatPolynomial (ZMod 2) 0) 1 A 0) C' 0).map verdict =
      (finalLaw (PMF.uniformOfFintype (ZMod 2)) O R
      (verifierInput ([] : MatPolynomial (ZMod 2) 0) 1 A (C1mat M)) C' 0).map verdict := by
    unfold finalLaw
    exact verdict_law_eq _ O R ((M : ℤ) + 1) N (not_good M) _ _
      (inv_init _ A 0) (inv_init _ A (C1mat M)) (er_init_eq M A)
  have hf := probOut_false_of_true _ ht
  have hkey : probOut (finalLaw (PMF.uniformOfFintype (ZMod 2)) O R
      (verifierInput ([] : MatPolynomial (ZMod 2) 0) 1 A (C1mat M)) C' 0) verdict (some false) =
      probOut (finalLaw (PMF.uniformOfFintype (ZMod 2)) O R
      (verifierInput ([] : MatPolynomial (ZMod 2) 0) 1 A 0) C' 0) verdict (some false) := by
    unfold probOut; rw [hlaw]
  rw [hkey, hf] at hs
  norm_num [ZMod.card] at hs
