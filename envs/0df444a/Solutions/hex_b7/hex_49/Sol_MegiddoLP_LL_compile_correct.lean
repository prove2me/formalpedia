-- Prove2me | solution 1 for MegiddoLP.LL.compile_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:45:14.603906+00:00
-- url     : https://prove2.me/submissions/6b27887b-2bea-4ffb-a8a2-29cfb289db86

import Definitions.hex_6b.hex_04.Def_MegiddoLP_LL
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Data.List.GetD

namespace MegiddoLP.LL.Comp
open SmaleNinth MegiddoLP.LL Stmt

def Embeds (P : RAMProgram) (code : List RAMInstr) (off : ℕ) : Prop :=
  ∀ (k : ℕ) (x : RAMInstr), code[k]? = some x → P[off + k]? = some x

theorem Embeds.append {P : RAMProgram} {l₁ l₂ : List RAMInstr} {off : ℕ}
    (h : Embeds P (l₁ ++ l₂) off) : Embeds P l₁ off ∧ Embeds P l₂ (off + l₁.length) := by
  constructor
  · intro k x hk
    apply h k x
    rw [List.getElem?_append_left]; exact hk
    exact (List.getElem?_eq_some_iff.1 hk).1
  · intro k x hk
    have := h (l₁.length + k) x (by rw [List.getElem?_append_right (by omega)]; simpa using hk)
    simpa [Nat.add_assoc] using this

theorem Embeds.head {P : RAMProgram} {i : RAMInstr} {l : List RAMInstr} {off : ℕ}
    (h : Embeds P (i :: l) off) : P[off]? = some i := by
  simpa using h 0 i rfl

theorem len_compile (s : Stmt) (off : ℕ) : (s.compile off).length = s.len := by
  induction s generalizing off <;> simp [Stmt.compile, Stmt.len, *] <;> omega

theorem step_straight {P : RAMProgram} {pc : ℕ} {i : RAMInstr} (h : P[pc]? = some i)
    (hi : IsStraight i) (σ : St) : RAMStep P (σ.cfg pc) = (opEff i σ).cfg (pc + 1) := by
  cases i <;> simp_all [RAMStep, St.cfg, opEff, IsStraight]

theorem step_jle {P : RAMProgram} {pc r tgt : ℕ} (h : P[pc]? = some (.jle r tgt)) (σ : St) :
    RAMStep P (σ.cfg pc) = if σ.regs r ≤ 0 then σ.cfg tgt else σ.cfg (pc + 1) := by
  simp only [RAMStep, St.cfg, h]; by_cases hc : σ.regs r ≤ 0 <;> simp [hc]

theorem step_pjle {P : RAMProgram} {pc q q' tgt : ℕ} (h : P[pc]? = some (.pjle q q' tgt))
    (σ : St) :
    RAMStep P (σ.cfg pc) = if σ.ptrs q ≤ σ.ptrs q' then σ.cfg tgt else σ.cfg (pc + 1) := by
  simp only [RAMStep, St.cfg, h]; by_cases hc : σ.ptrs q ≤ σ.ptrs q' <;> simp [hc]

theorem Embeds.of_eq {P : RAMProgram} {c : List RAMInstr} {o o' : ℕ} (h : Embeds P c o)
    (he : o = o') : Embeds P c o' := he ▸ h

theorem embeds_if {P : RAMProgram} {j : RAMInstr} {ca cb : List RAMInstr} {tgt off : ℕ}
    (h : Embeds P ([j] ++ cb ++ [RAMInstr.pjle 0 0 tgt] ++ ca) off) :
    P[off]? = some j ∧ Embeds P cb (off + 1) ∧
      P[off + 1 + cb.length]? = some (RAMInstr.pjle 0 0 tgt) ∧
      Embeds P ca (off + cb.length + 2) := by
  have e := Embeds.append h
  have e1 := Embeds.append e.1
  have e2 := Embeds.append e1.1
  simp only [List.length_append, List.length_singleton] at e e1 e2
  refine ⟨Embeds.head (l := []) e2.1, e2.2, ?_, e.2.of_eq (by omega)⟩
  have := Embeds.head (l := []) e1.2
  rwa [show off + (1 + cb.length) = off + 1 + cb.length by omega] at this

theorem embeds_while {P : RAMProgram} {j : RAMInstr} {cb : List RAMInstr} {off : ℕ}
    (h : Embeds P ([j] ++ cb ++ [RAMInstr.pjle 0 0 off]) off) :
    P[off]? = some j ∧ Embeds P cb (off + 1) ∧
      P[off + 1 + cb.length]? = some (RAMInstr.pjle 0 0 off) := by
  have e := Embeds.append h
  have e1 := Embeds.append e.1
  simp only [List.length_append, List.length_singleton] at e e1
  refine ⟨Embeds.head (l := []) e1.1, e1.2, ?_⟩
  have := Embeds.head (l := []) e.2
  rwa [show off + (1 + cb.length) = off + 1 + cb.length by omega] at this

theorem iter_trans {P : RAMProgram} {c₁ c₂ c₃ : RAMConfig} {t₁ t₂ : ℕ}
    (h₁ : (RAMStep P)^[t₁] c₁ = c₂) (h₂ : (RAMStep P)^[t₂] c₂ = c₃) :
    (RAMStep P)^[t₁ + t₂] c₁ = c₃ := by
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem iter_one {P : RAMProgram} {c₁ c₂ : RAMConfig} (h : RAMStep P c₁ = c₂) :
    (RAMStep P)^[1] c₁ = c₂ := h

theorem compile_correct {s : Stmt} {σ σ' : St} {t : ℕ} (h : Exec s σ σ' t)
    {P : RAMProgram} {off : ℕ} (hP : Embeds P (s.compile off) off) :
    (RAMStep P)^[t] (σ.cfg off) = σ'.cfg (off + s.len) := by
  induction h generalizing off with
  | skip => simp [Stmt.len]
  | @op i σ hs =>
    have hpc : P[off]? = some i := Embeds.head (l := []) hP
    simpa [Stmt.len] using step_straight hpc hs σ
  | @seq a b σ σ₁ σ₂ t₁ t₂ _ _ iha ihb =>
    have hP' := Embeds.append (by simpa [Stmt.compile] using hP)
    rw [len_compile] at hP'
    have := iter_trans (iha hP'.1) (ihb hP'.2)
    simpa [Stmt.len, Nat.add_assoc] using this
  | @ifleT r a b σ σ' t hc ha iha =>
    obtain ⟨hpc, -, -, ea⟩ := embeds_if hP
    rw [len_compile] at ea
    have hl : off + (Stmt.ifle r a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 1 = 1 + t by omega]
    exact iter_trans (iter_one (by rw [step_jle hpc, if_pos hc])) (iha ea)
  | @ifleF r a b σ σ' t hc hb ihb =>
    obtain ⟨hpc, eb, hpc2, -⟩ := embeds_if hP
    rw [len_compile] at hpc2
    have hl : off + (Stmt.ifle r a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 2 = 1 + t + 1 by omega]
    exact iter_trans (iter_trans (iter_one (by rw [step_jle hpc, if_neg hc])) (ihb eb))
      (iter_one (by rw [step_pjle hpc2, if_pos le_rfl]))
  | @ifpleT q q' a b σ σ' t hc ha iha =>
    obtain ⟨hpc, -, -, ea⟩ := embeds_if hP
    rw [len_compile] at ea
    have hl : off + (Stmt.ifple q q' a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 1 = 1 + t by omega]
    exact iter_trans (iter_one (by rw [step_pjle hpc, if_pos hc])) (iha ea)
  | @ifpleF q q' a b σ σ' t hc hb ihb =>
    obtain ⟨hpc, eb, hpc2, -⟩ := embeds_if hP
    rw [len_compile] at hpc2
    have hl : off + (Stmt.ifple q q' a b).len = off + b.len + 2 + a.len := by
      simp only [Stmt.len]; omega
    rw [hl, show t + 2 = 1 + t + 1 by omega]
    exact iter_trans (iter_trans (iter_one (by rw [step_pjle hpc, if_neg hc])) (ihb eb))
      (iter_one (by rw [step_pjle hpc2, if_pos le_rfl]))
  | @whileGtExit r body σ hc =>
    obtain ⟨hpc, -, -⟩ := embeds_while hP
    have hl : off + (Stmt.whileGt r body).len = off + body.len + 2 := by
      simp only [Stmt.len]; omega
    rw [hl]
    exact iter_one (by rw [step_jle hpc, if_pos hc])
  | @whileGtStep r body σ σ₁ σ₂ t₁ t₂ hc hb _ ihb ihw =>
    have hw := ihw hP
    obtain ⟨hpc, eb, hpc2⟩ := embeds_while hP
    rw [len_compile] at hpc2
    rw [show t₁ + 2 + t₂ = 1 + t₁ + 1 + t₂ by omega]
    exact iter_trans (iter_trans (iter_trans (iter_one (by rw [step_jle hpc, if_neg hc]))
      (ihb eb)) (iter_one (by rw [step_pjle hpc2, if_pos le_rfl]))) hw
  | @whilePgtExit q q' body σ hc =>
    obtain ⟨hpc, -, -⟩ := embeds_while hP
    have hl : off + (Stmt.whilePgt q q' body).len = off + body.len + 2 := by
      simp only [Stmt.len]; omega
    rw [hl]
    exact iter_one (by rw [step_pjle hpc, if_pos hc])
  | @whilePgtStep q q' body σ σ₁ σ₂ t₁ t₂ hc hb _ ihb ihw =>
    have hw := ihw hP
    obtain ⟨hpc, eb, hpc2⟩ := embeds_while hP
    rw [len_compile] at hpc2
    rw [show t₁ + 2 + t₂ = 1 + t₁ + 1 + t₂ by omega]
    exact iter_trans (iter_trans (iter_trans (iter_one (by rw [step_pjle hpc, if_neg hc]))
      (ihb eb)) (iter_one (by rw [step_pjle hpc2, if_pos le_rfl]))) hw

def LF : Stmt → Prop
  | .skip => True
  | .op _ => True
  | .seq a b => LF a ∧ LF b
  | .ifle _ a b => LF a ∧ LF b
  | .ifple _ _ a b => LF a ∧ LF b
  | .whileGt _ _ => False
  | .whilePgt _ _ _ => False

theorem Exec.le_len {s : Stmt} {σ σ' : St} {t : ℕ} (h : Exec s σ σ' t) (hs : LF s) :
    t ≤ s.len := by
  induction h with
  | skip => simp [Stmt.len]
  | op => simp [Stmt.len]
  | seq _ _ iha ihb => simp only [Stmt.len]; have := iha hs.1; have := ihb hs.2; omega
  | ifleT _ _ ih => simp only [Stmt.len]; have := ih hs.1; omega
  | ifleF _ _ ih => simp only [Stmt.len]; have := ih hs.2; omega
  | ifpleT _ _ ih => simp only [Stmt.len]; have := ih hs.1; omega
  | ifpleF _ _ ih => simp only [Stmt.len]; have := ih hs.2; omega
  | whileGtExit => exact absurd hs id
  | whileGtStep => exact absurd hs id
  | whilePgtExit => exact absurd hs id
  | whilePgtStep => exact absurd hs id

theorem LF_seqs (l : List Stmt) (h : ∀ s ∈ l, LF s) : LF (seqs l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact ⟨h a (by simp), ih (fun s hs => h s (by simp [hs]))⟩

theorem LF_rep (n : ℕ) (s : Stmt) (h : LF s) : LF (rep n s) :=
  LF_seqs _ (fun x hx => by rw [List.eq_of_mem_replicate hx]; exact h)

theorem len_rep (n : ℕ) (s : Stmt) : (rep n s).len = n * s.len := by
  unfold rep
  induction n with
  | zero => simp [seqs, Stmt.len]
  | succ n ih => simp only [List.replicate_succ, seqs, Stmt.len, ih]; ring

theorem exec_seqs_inv (ss : List Stmt) (I : ℕ → St → Prop)
    (h : ∀ i (hi : i < ss.length) σ, I i σ → ∃ σ' t, Exec ss[i] σ σ' t ∧ I (i + 1) σ') :
    ∀ σ, I 0 σ → ∃ σ' t, Exec (seqs ss) σ σ' t ∧ I ss.length σ' := by
  induction ss generalizing I with
  | nil => intro σ hσ; exact ⟨σ, 0, .skip, hσ⟩
  | cons a l ih =>
    intro σ hσ
    obtain ⟨σ₁, t₁, h₁, hI₁⟩ := h 0 (by simp) σ hσ
    obtain ⟨σ₂, t₂, h₂, hI₂⟩ := ih (fun i x => I (i + 1) x)
      (fun i hi x hx => h (i + 1) (by simp; omega) x hx) σ₁ hI₁
    exact ⟨σ₂, t₁ + t₂, .seq h₁ h₂, by simpa using hI₂⟩

theorem exec_seqs_map_range (n : ℕ) (f : ℕ → Stmt) (I : ℕ → St → Prop)
    (h : ∀ i < n, ∀ σ, I i σ → ∃ σ' t, Exec (f i) σ σ' t ∧ I (i + 1) σ') :
    ∀ σ, I 0 σ → ∃ σ' t, Exec (seqs ((List.range n).map f)) σ σ' t ∧ I n σ' := by
  intro σ hσ
  have := exec_seqs_inv ((List.range n).map f) I (fun i hi x hx => by
    simp only [List.length_map, List.length_range] at hi
    simpa using h i hi x hx) σ hσ
  simpa using this

theorem exec_rep (n : ℕ) (s : Stmt) (I : ℕ → St → Prop)
    (h : ∀ i < n, ∀ σ, I i σ → ∃ σ' t, Exec s σ σ' t ∧ I (i + 1) σ') :
    ∀ σ, I 0 σ → ∃ σ' t, Exec (rep n s) σ σ' t ∧ I n σ' := by
  intro σ hσ
  have := exec_seqs_inv (List.replicate n s) I (fun i hi x hx => by
    simp only [List.length_replicate] at hi
    simpa using h i hi x hx) σ hσ
  simpa [rep] using this

theorem exec_op' {i : RAMInstr} (hs : IsStraight i) (σ : St) : Exec (.op i) σ (opEff i σ) 1 :=
  .op hs

theorem exec_rep_pinc (n q : ℕ) (σ : St) :
    ∃ t, Exec (rep n (.op (.pinc q))) σ ⟨σ.regs, Function.update σ.ptrs q (σ.ptrs q + n), σ.mem⟩ t := by
  obtain ⟨σ', t, h, hI⟩ := exec_rep n (.op (.pinc q))
    (fun i x => x = ⟨σ.regs, Function.update σ.ptrs q (σ.ptrs q + i), σ.mem⟩)
    (fun i _ x hx => ⟨_, 1, .op trivial, by
      subst hx; simp only [opEff]; congr 1; ext p
      by_cases hp : p = q
      · subst hp; simp; ring
      · simp [hp]⟩) σ (by
      ext <;> simp)
  exact ⟨t, hI ▸ h⟩

theorem exec_rep_pdec (n q : ℕ) (σ : St) :
    ∃ t, Exec (rep n (.op (.pdec q))) σ ⟨σ.regs, Function.update σ.ptrs q (σ.ptrs q - n), σ.mem⟩ t := by
  obtain ⟨σ', t, h, hI⟩ := exec_rep n (.op (.pdec q))
    (fun i x => x = ⟨σ.regs, Function.update σ.ptrs q (σ.ptrs q - i), σ.mem⟩)
    (fun i _ x hx => ⟨_, 1, .op trivial, by
      subst hx; simp only [opEff]; congr 1; ext p
      by_cases hp : p = q
      · subst hp; simp; ring
      · simp [hp]⟩) σ (by
      ext <;> simp)
  exact ⟨t, hI ▸ h⟩

theorem whileGt_count {r : ℕ} {body : Stmt} (N c : ℕ) (I : ℕ → St → Prop)
    (hcont : ∀ i < N, ∀ x, I i x →
      ¬ x.regs r ≤ 0 ∧ ∃ y t, Exec body x y t ∧ I (i + 1) y ∧ t ≤ c)
    (hstop : ∀ x, I N x → x.regs r ≤ 0) :
    ∀ x, I 0 x → ∃ y t, Exec (.whileGt r body) x y t ∧ I N y ∧ t ≤ N * (c + 2) + 1 := by
  suffices H : ∀ k i, i + k = N → ∀ x, I i x →
      ∃ y t, Exec (.whileGt r body) x y t ∧ I N y ∧ t ≤ k * (c + 2) + 1 by
    intro x hx; exact H N 0 (by omega) x hx
  intro k
  induction k with
  | zero =>
    intro i hi x hx
    obtain rfl : i = N := by omega
    exact ⟨x, 1, .whileGtExit (hstop x hx), hx, by omega⟩
  | succ k ih =>
    intro i hi x hx
    obtain ⟨hc, y, t, hb, hy, ht⟩ := hcont i (by omega) x hx
    obtain ⟨z, t', hw, hz, ht'⟩ := ih (i + 1) (by omega) y hy
    exact ⟨z, t + 2 + t', .whileGtStep hc hb hw, hz, by rw [Nat.succ_mul]; omega⟩

theorem embeds_main (s : Stmt) (tail : List RAMInstr) :
    Embeds (s.compile 0 ++ tail) (s.compile 0) 0 := by
  intro k x hk
  rw [zero_add, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hk).1]; exact hk

theorem run_main (s : Stmt) (tail : List RAMInstr) {σ σ' : St} {t : ℕ} (h : Exec s σ σ' t) :
    (RAMStep (s.compile 0 ++ tail))^[t] (σ.cfg 0) = σ'.cfg s.len := by
  simpa using compile_correct h (embeds_main s tail)

end MegiddoLP.LL.Comp


namespace MegiddoLP.LL.Comp
open SmaleNinth MegiddoLP.LL Stmt

@[simp] theorem rT_ne_rS (u s : ℕ) : rT u ≠ rS s := by simp only [rT, rS]; omega
@[simp] theorem rS_ne_rT (u s : ℕ) : rS s ≠ rT u := by simp only [rT, rS]; omega
@[simp] theorem rR1_ne_rT (u s : ℕ) : rR1 s ≠ rT u := by simp only [rT, rR1]; omega
@[simp] theorem rR2_ne_rT (u s : ℕ) : rR2 s ≠ rT u := by simp only [rT, rR2]; omega
@[simp] theorem rT_ne_rR1 (u s : ℕ) : rT u ≠ rR1 s := by simp only [rT, rR1]; omega
@[simp] theorem rT_ne_rR2 (u s : ℕ) : rT u ≠ rR2 s := by simp only [rT, rR2]; omega
@[simp] theorem rS_ne_rR1 (u s : ℕ) : rS u ≠ rR1 s := by simp only [rS, rR1]; omega
@[simp] theorem rS_ne_rR2 (u s : ℕ) : rS u ≠ rR2 s := by simp only [rS, rR2]; omega
@[simp] theorem rR1_ne_rS (u s : ℕ) : rR1 u ≠ rS s := by simp only [rS, rR1]; omega
@[simp] theorem rR2_ne_rS (u s : ℕ) : rR2 u ≠ rS s := by simp only [rS, rR2]; omega
@[simp] theorem rR1_ne_rR2 (u s : ℕ) : rR1 u ≠ rR2 s := by simp only [rR1, rR2]; omega
@[simp] theorem rR2_ne_rR1 (u s : ℕ) : rR2 u ≠ rR1 s := by simp only [rR1, rR2]; omega
@[simp] theorem rT_inj (u v : ℕ) : rT u = rT v ↔ u = v := by simp only [rT]; omega
@[simp] theorem rS_inj (u v : ℕ) : rS u = rS v ↔ u = v := by simp only [rS]; omega
@[simp] theorem rR1_inj (u v : ℕ) : rR1 u = rR1 v ↔ u = v := by simp only [rR1]; omega
@[simp] theorem rR2_inj (u v : ℕ) : rR2 u = rR2 v ↔ u = v := by simp only [rR2]; omega
@[simp] theorem pEnd_inj (u v : ℕ) : pEnd u = pEnd v ↔ u = v := by simp only [pEnd]; omega
@[simp] theorem pEnd_ne_pAdr (u : ℕ) : pEnd u ≠ pAdr := by simp only [pEnd, pAdr]; omega
@[simp] theorem pEnd_ne_pRow (u : ℕ) : pEnd u ≠ pRow := by simp only [pEnd, pRow]; omega
@[simp] theorem pEnd_ne_pCur (u : ℕ) : pEnd u ≠ pCur := by simp only [pEnd, pCur]; omega
@[simp] theorem pEnd_ne_pA (u : ℕ) : pEnd u ≠ pA := by simp only [pEnd, pA]; omega
@[simp] theorem pEnd_ne_pB (u : ℕ) : pEnd u ≠ pB := by simp only [pEnd, pB]; omega
@[simp] theorem pAdr_ne_pEnd (u : ℕ) : pAdr ≠ pEnd u := by simp only [pEnd, pAdr]; omega
@[simp] theorem pRow_ne_pEnd (u : ℕ) : pRow ≠ pEnd u := by simp only [pEnd, pRow]; omega
@[simp] theorem pCur_ne_pEnd (u : ℕ) : pCur ≠ pEnd u := by simp only [pEnd, pCur]; omega
@[simp] theorem pA_ne_pEnd (u : ℕ) : pA ≠ pEnd u := by simp only [pEnd, pA]; omega
@[simp] theorem pB_ne_pEnd (u : ℕ) : pB ≠ pEnd u := by simp only [pEnd, pB]; omega
@[simp] theorem pRow_ne_pAdr : pRow ≠ pAdr := by decide
@[simp] theorem pCur_ne_pAdr : pCur ≠ pAdr := by decide
@[simp] theorem pA_ne_pAdr : pA ≠ pAdr := by decide
@[simp] theorem pB_ne_pAdr : pB ≠ pAdr := by decide
@[simp] theorem pAdr_ne_pRow : pAdr ≠ pRow := by decide
@[simp] theorem pAdr_ne_pCur : pAdr ≠ pCur := by decide
@[simp] theorem pAdr_ne_pA : pAdr ≠ pA := by decide
@[simp] theorem pAdr_ne_pB : pAdr ≠ pB := by decide
@[simp] theorem pRow_ne_pCur : pRow ≠ pCur := by decide
@[simp] theorem pCur_ne_pRow : pCur ≠ pRow := by decide
@[simp] theorem pA_ne_pB : pA ≠ pB := by decide
@[simp] theorem pB_ne_pA : pB ≠ pA := by decide

@[simp] theorem opEff_const (d : ℕ) (c : ℝ) (σ : St) :
    opEff (.const d c) σ = ⟨Function.update σ.regs d c, σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_add (d i j : ℕ) (σ : St) :
    opEff (.add d i j) σ = ⟨Function.update σ.regs d (σ.regs i + σ.regs j), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_sub (d i j : ℕ) (σ : St) :
    opEff (.sub d i j) σ = ⟨Function.update σ.regs d (σ.regs i - σ.regs j), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_load (d q : ℕ) (σ : St) :
    opEff (.load d q) σ = ⟨Function.update σ.regs d (σ.mem (σ.ptrs q)), σ.ptrs, σ.mem⟩ := rfl
@[simp] theorem opEff_store (q i : ℕ) (σ : St) :
    opEff (.store q i) σ = ⟨σ.regs, σ.ptrs, Function.update σ.mem (σ.ptrs q) (σ.regs i)⟩ := rfl
@[simp] theorem opEff_pset (q : ℕ) (c : ℤ) (σ : St) :
    opEff (.pset q c) σ = ⟨σ.regs, Function.update σ.ptrs q c, σ.mem⟩ := rfl
@[simp] theorem opEff_pcopy (q q' : ℕ) (σ : St) :
    opEff (.pcopy q q') σ = ⟨σ.regs, Function.update σ.ptrs q (σ.ptrs q'), σ.mem⟩ := rfl
@[simp] theorem opEff_pinc (q : ℕ) (σ : St) :
    opEff (.pinc q) σ = ⟨σ.regs, Function.update σ.ptrs q (σ.ptrs q + 1), σ.mem⟩ := rfl
@[simp] theorem opEff_pdec (q : ℕ) (σ : St) :
    opEff (.pdec q) σ = ⟨σ.regs, Function.update σ.ptrs q (σ.ptrs q - 1), σ.mem⟩ := rfl

noncomputable def evalR (σ : St) (e : Ex) : ℝ :=
  e.eval (fun s => σ.regs (rS s)) (fun j => σ.regs (rR1 j)) (fun j => σ.regs (rR2 j))

def exDepth : Ex → ℕ
  | .c _ => 1
  | .v _ => 1
  | .col _ => 1
  | .col2 _ => 1
  | .add a b => max (exDepth a) (exDepth b + 1)
  | .sub a b => max (exDepth a) (exDepth b + 1)
  | .mul a b => max (exDepth a) (exDepth b + 1)
  | .div a b => max (exDepth a) (exDepth b + 1)

theorem evalR_congr {σ σ' : St} (e : Ex) (h : ∀ i, (∀ u, i ≠ rT u) → σ'.regs i = σ.regs i) :
    evalR σ' e = evalR σ e := by
  unfold evalR
  have h1 : (fun s => σ'.regs (rS s)) = (fun s => σ.regs (rS s)) :=
    funext fun s => h _ (fun u => by simp)
  have h2 : (fun s => σ'.regs (rR1 s)) = (fun s => σ.regs (rR1 s)) :=
    funext fun s => h _ (fun u => by simp)
  have h3 : (fun s => σ'.regs (rR2 s)) = (fun s => σ.regs (rR2 s)) :=
    funext fun s => h _ (fun u => by simp)
  rw [h1, h2, h3]

theorem exec_copyReg {d s : ℕ} (hds : d ≠ s) (σ : St) :
    Exec (copyReg d s) σ ⟨Function.update σ.regs d (σ.regs s), σ.ptrs, σ.mem⟩ 2 := by
  have h := Exec.seq (exec_op' (i := .const d 0) trivial σ)
    (exec_op' (i := .add d d s) trivial _)
  have e : opEff (.add d d s) (opEff (.const d 0) σ) =
      ⟨Function.update σ.regs d (σ.regs s), σ.ptrs, σ.mem⟩ := by
    simp [Function.update_of_ne (Ne.symm hds)]
  exact e ▸ h

def CExSpec (e : Ex) (t : ℕ) (σ σ' : St) : Prop :=
  σ'.ptrs = σ.ptrs ∧ σ'.mem = σ.mem ∧ σ'.regs (rT t) = evalR σ e ∧
    ∀ i, (∀ u, t ≤ u → u < t + exDepth e → i ≠ rT u) → σ'.regs i = σ.regs i

theorem cEx_bin (a b : Ex) (t : ℕ) (mk : ℕ → ℕ → ℕ → RAMInstr) (f : ℝ → ℝ → ℝ)
    (hs : ∀ d i j, IsStraight (mk d i j))
    (hmk : ∀ σ d i j, opEff (mk d i j) σ =
      ⟨Function.update σ.regs d (f (σ.regs i) (σ.regs j)), σ.ptrs, σ.mem⟩)
    (iha : ∀ t σ, ∃ σ' τ, Exec (cEx a t) σ σ' τ ∧ CExSpec a t σ σ')
    (ihb : ∀ t σ, ∃ σ' τ, Exec (cEx b t) σ σ' τ ∧ CExSpec b t σ σ') (σ : St) :
    ∃ σ' τ, Exec (seqs [cEx a t, cEx b (t + 1), .op (mk (rT t) (rT t) (rT (t + 1)))]) σ σ' τ ∧
      σ'.ptrs = σ.ptrs ∧ σ'.mem = σ.mem ∧ σ'.regs (rT t) = f (evalR σ a) (evalR σ b) ∧
      ∀ i, (∀ u, t ≤ u → u < t + max (exDepth a) (exDepth b + 1) → i ≠ rT u) →
        σ'.regs i = σ.regs i := by
  obtain ⟨σ₁, τ₁, h₁, p₁, m₁, v₁, f₁⟩ := iha t σ
  obtain ⟨σ₂, τ₂, h₂, p₂, m₂, v₂, f₂⟩ := ihb (t + 1) σ₁
  have h₃ := exec_op' (hs (rT t) (rT t) (rT (t + 1))) σ₂
  refine ⟨_, _, .seq h₁ (.seq h₂ (.seq h₃ .skip)), ?_, ?_, ?_, ?_⟩
  · rw [hmk]; simp [p₂, p₁]
  · rw [hmk]; simp [m₂, m₁]
  · rw [hmk]
    simp only [Function.update_self]
    have e1 : σ₂.regs (rT t) = σ₁.regs (rT t) := f₂ _ (fun u hu _ => by simp; omega)
    have e2 : evalR σ₁ b = evalR σ b := evalR_congr b (fun i hi => f₁ i (fun u _ _ => hi u))
    rw [e1, v₁, v₂, e2]
  · intro i hi
    rw [hmk]
    have hit : i ≠ rT t := hi t le_rfl (by omega)
    simp only [Function.update_of_ne hit]
    rw [f₂ i (fun u hu1 hu2 => hi u (by omega) (by omega)),
      f₁ i (fun u hu1 hu2 => hi u (by omega) (by omega))]

theorem cEx_spec (e : Ex) : ∀ t σ, ∃ σ' τ, Exec (cEx e t) σ σ' τ ∧ CExSpec e t σ σ' := by
  induction e with
  | c x =>
    intro t σ
    refine ⟨_, _, exec_op' (i := .const (rT t) x) trivial σ, ?_⟩
    refine ⟨rfl, rfl, by simp [opEff, evalR, Ex.eval], fun i hi => ?_⟩
    have : i ≠ rT t := hi t le_rfl (by simp [exDepth])
    simp [opEff, this]
  | v s =>
    intro t σ
    refine ⟨_, _, exec_copyReg (by simp) σ, rfl, rfl, by simp [evalR, Ex.eval], fun i hi => ?_⟩
    have : i ≠ rT t := hi t le_rfl (by simp [exDepth])
    simp [this]
  | col j =>
    intro t σ
    refine ⟨_, _, exec_copyReg (by simp) σ, rfl, rfl, by simp [evalR, Ex.eval], fun i hi => ?_⟩
    have : i ≠ rT t := hi t le_rfl (by simp [exDepth])
    simp [this]
  | col2 j =>
    intro t σ
    refine ⟨_, _, exec_copyReg (by simp) σ, rfl, rfl, by simp [evalR, Ex.eval], fun i hi => ?_⟩
    have : i ≠ rT t := hi t le_rfl (by simp [exDepth])
    simp [this]
  | add a b iha ihb =>
    intro t σ
    obtain ⟨σ', τ, h, p, m, v, f⟩ := cEx_bin a b t RAMInstr.add (· + ·) (fun _ _ _ => trivial)
      (fun _ _ _ _ => rfl) iha ihb σ
    exact ⟨σ', τ, h, p, m, by rw [v]; rfl, f⟩
  | sub a b iha ihb =>
    intro t σ
    obtain ⟨σ', τ, h, p, m, v, f⟩ := cEx_bin a b t RAMInstr.sub (· - ·) (fun _ _ _ => trivial)
      (fun _ _ _ _ => rfl) iha ihb σ
    exact ⟨σ', τ, h, p, m, by rw [v]; rfl, f⟩
  | mul a b iha ihb =>
    intro t σ
    obtain ⟨σ', τ, h, p, m, v, f⟩ := cEx_bin a b t RAMInstr.mul (· * ·) (fun _ _ _ => trivial)
      (fun _ _ _ _ => rfl) iha ihb σ
    exact ⟨σ', τ, h, p, m, by rw [v]; rfl, f⟩
  | div a b iha ihb =>
    intro t σ
    obtain ⟨σ', τ, h, p, m, v, f⟩ := cEx_bin a b t RAMInstr.div (· / ·) (fun _ _ _ => trivial)
      (fun _ _ _ _ => rfl) iha ihb σ
    exact ⟨σ', τ, h, p, m, by rw [v]; rfl, f⟩

theorem LF_copyReg (d s : ℕ) : LF (copyReg d s) := ⟨trivial, trivial⟩

theorem LF_cEx (e : Ex) (t : ℕ) : LF (cEx e t) := by
  induction e generalizing t with
  | c x => trivial
  | v s => exact LF_copyReg _ _
  | col j => exact LF_copyReg _ _
  | col2 j => exact LF_copyReg _ _
  | add a b iha ihb => exact ⟨iha t, ihb (t + 1), trivial, trivial⟩
  | sub a b iha ihb => exact ⟨iha t, ihb (t + 1), trivial, trivial⟩
  | mul a b iha ihb => exact ⟨iha t, ihb (t + 1), trivial, trivial⟩
  | div a b iha ihb => exact ⟨iha t, ihb (t + 1), trivial, trivial⟩

theorem exec_setAdr {q : ℕ} (off : ℕ) (_hq : q ≠ pAdr) (σ : St) :
    ∃ τ, Exec (setAdr q off) σ
      ⟨σ.regs, Function.update σ.ptrs pAdr (σ.ptrs q + (off : ℤ)), σ.mem⟩ τ := by
  have h1 := exec_op' (i := .pcopy pAdr q) trivial σ
  obtain ⟨τ, h2⟩ := exec_rep_pinc off pAdr (opEff (.pcopy pAdr q) σ)
  refine ⟨_, .seq h1 (by convert h2 using 2 <;> simp)⟩

theorem LF_setAdr (q off : ℕ) : LF (setAdr q off) := ⟨trivial, LF_rep _ _ trivial⟩

theorem loadRow_spec (W V q Y : ℕ) (dst : ℕ → ℕ) (hq : q ≠ pAdr)
    (hinj : ∀ j j', dst j = dst j' → j = j') (σ : St) :
    ∃ σ' τ, Exec (loadRow W V q Y dst) σ σ' τ ∧ σ'.mem = σ.mem ∧
      (∀ p, p ≠ pAdr → σ'.ptrs p = σ.ptrs p) ∧
      (∀ j < W, σ'.regs (dst j) = σ.mem (σ.ptrs q + ((W * Y + j : ℕ) : ℤ))) ∧
      (∀ i, (∀ j < W, i ≠ dst j) → σ'.regs i = σ.regs i) := by
  obtain ⟨σ', τ, h, hI⟩ := exec_seqs_map_range W
    (fun j => seq (setAdr q (W * Y + j)) (.op (.load (dst j) pAdr)))
    (fun k x => x.mem = σ.mem ∧ (∀ p, p ≠ pAdr → x.ptrs p = σ.ptrs p) ∧
      (∀ j < k, x.regs (dst j) = σ.mem (σ.ptrs q + ((W * Y + j : ℕ) : ℤ))) ∧
      (∀ i, (∀ j < k, i ≠ dst j) → x.regs i = σ.regs i))
    (by
      intro k _ x ⟨hm, hp, hr, hf⟩
      obtain ⟨τ, h1⟩ := exec_setAdr (W * Y + k) hq x
      refine ⟨_, _, .seq h1 (exec_op' (i := .load (dst k) pAdr) trivial _), ?_, ?_, ?_, ?_⟩
      · simpa [opEff] using hm
      · intro p hpa; simpa [opEff, Function.update_of_ne hpa] using hp p hpa
      · intro j hj
        simp only [opEff, Function.update_self, hm, hp q hq]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : dst j ≠ dst k := fun e => hjk (hinj _ _ e)
          simp only [Function.update_of_ne hne]
          exact hr j (by omega)
      · intro i hi
        have hne : i ≠ dst k := hi k (by omega)
        simp only [opEff, Function.update_of_ne hne]
        exact hf i (fun j hj => hi j (by omega)))
    σ ⟨rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  exact ⟨σ', τ, h, hI⟩

theorem LF_loadRow (W V q Y : ℕ) (dst : ℕ → ℕ) : LF (loadRow W V q Y dst) :=
  LF_seqs _ (fun s hs => by
    simp only [List.mem_map] at hs
    obtain ⟨j, -, rfl⟩ := hs
    exact ⟨LF_setAdr _ _, trivial⟩)

theorem emitCode_spec (W V L : ℕ) (es : List Ex) (D : ℕ)
    (hD : ∀ j < W, exDepth (es.getD j (.c 0)) ≤ D) (σ : St) :
    ∃ σ' τ, Exec (emitCode W V L es) σ σ' τ ∧
      σ'.ptrs (pEnd L) = σ.ptrs (pEnd L) - ((W * V : ℕ) : ℤ) ∧
      (∀ p, p ≠ pAdr → p ≠ pEnd L → σ'.ptrs p = σ.ptrs p) ∧
      (∀ j < W, σ'.mem (σ.ptrs (pEnd L) + ((W * L + j : ℕ) : ℤ)) = evalR σ (es.getD j (.c 0))) ∧
      (∀ a, (∀ j < W, a ≠ σ.ptrs (pEnd L) + ((W * L + j : ℕ) : ℤ)) → σ'.mem a = σ.mem a) ∧
      (∀ i, (∀ u < D, i ≠ rT u) → σ'.regs i = σ.regs i) := by
  set p := σ.ptrs (pEnd L) with hpdef
  obtain ⟨σ₁, τ₁, h₁, hp1, hf1, hm1, hmo1⟩ := exec_seqs_map_range W
    (fun j => seqs [cEx (es.getD j (.c 0)) 0, setAdr (pEnd L) (W * L + j),
      .op (.store pAdr (rT 0))])
    (fun k x => (∀ q, q ≠ pAdr → x.ptrs q = σ.ptrs q) ∧
      (∀ i, (∀ u < D, i ≠ rT u) → x.regs i = σ.regs i) ∧
      (∀ j < k, x.mem (p + ((W * L + j : ℕ) : ℤ)) = evalR σ (es.getD j (.c 0))) ∧
      (∀ a, (∀ j < k, a ≠ p + ((W * L + j : ℕ) : ℤ)) → x.mem a = σ.mem a))
    (by
      intro k hk x ⟨hp, hr, hm, hmo⟩
      obtain ⟨x₁, τa, ha, pa, ma, va, fa⟩ := cEx_spec (es.getD k (.c 0)) 0 x
      obtain ⟨τb, hb⟩ := exec_setAdr (W * L + k) (pEnd_ne_pAdr L) x₁
      have hc := exec_op' (i := .store pAdr (rT 0)) trivial
        ⟨x₁.regs, Function.update x₁.ptrs pAdr (x₁.ptrs (pEnd L) + ((W * L + k : ℕ) : ℤ)), x₁.mem⟩
      refine ⟨_, _, .seq ha (.seq hb (.seq hc .skip)), ?_, ?_, ?_, ?_⟩
      · intro q hq; simp [opEff, Function.update_of_ne hq, pa, hp q hq]
      · intro i hi
        simp only [opEff]
        rw [fa i (fun u _ hu => hi u (by have := hD k hk; omega)), hr i hi]
      · have hval : x₁.regs (rT 0) = evalR σ (es.getD k (.c 0)) := by
          rw [va]; exact evalR_congr _ (fun i hi => hr i (fun u _ => hi u))
        have hpe : x₁.ptrs (pEnd L) = p := by rw [pa, hp _ (pEnd_ne_pAdr L)]
        intro j hj
        simp only [opEff, Function.update_self, hpe]
        by_cases hjk : j = k
        · subst hjk; simp [hval]
        · rw [Function.update_of_ne (by push_cast; omega), ma]
          exact hm j (by omega)
      · intro a ha'
        have hpe : x₁.ptrs (pEnd L) = p := by rw [pa, hp _ (pEnd_ne_pAdr L)]
        simp only [opEff, Function.update_self, hpe]
        rw [Function.update_of_ne (ha' k (by omega)), ma]
        exact hmo a (fun j hj => ha' j (by omega)))
    σ ⟨fun _ _ => rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  obtain ⟨τ₂, h₂⟩ := exec_rep_pdec (W * V) (pEnd L) σ₁
  refine ⟨_, _, .seq h₁ h₂, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hp1 _ (pEnd_ne_pAdr L), hpdef]
  · intro q hq1 hq2; simp [Function.update_of_ne hq2, hp1 q hq1]
  · exact hm1
  · exact hmo1
  · exact hf1

theorem LF_emitCode (W V L : ℕ) (es : List Ex) : LF (emitCode W V L es) := by
  refine ⟨LF_seqs _ (fun s hs => ?_), LF_rep _ _ trivial⟩
  simp only [List.mem_map] at hs
  obtain ⟨j, -, rfl⟩ := hs
  exact ⟨LF_cEx _ _, LF_setAdr _ _, trivial, trivial⟩

theorem countDown_spec (src : ℕ) (s : Stmt) (k cs : ℕ) (J : ℕ → St → Prop)
    (hsrc0 : src ≠ rT 0)
    (hJ : ∀ i x y, J i x → y.ptrs = x.ptrs → y.mem = x.mem →
      (∀ r, r ≠ rT 0 → r ≠ rT 1 → y.regs r = x.regs r) → J i y)
    (hstep : ∀ i < k, ∀ x, J i x → ∃ y τ, Exec s x y τ ∧ J (i + 1) y ∧
      y.regs (rT 0) = x.regs (rT 0) ∧ y.regs (rT 1) = x.regs (rT 1) ∧ τ ≤ cs)
    (σ : St) (hσ : J 0 σ) (hk : σ.regs src = k) :
    ∃ y τ, Exec (countDown src s) σ y τ ∧ J k y ∧ τ ≤ k * (cs + 3) + 4 := by
  have h1 := exec_copyReg (Ne.symm hsrc0) σ
  have h2 := exec_op' (i := .const (rT 1) 1) trivial
    ⟨Function.update σ.regs (rT 0) (σ.regs src), σ.ptrs, σ.mem⟩
  set σ₂ := opEff (.const (rT 1) 1)
    ⟨Function.update σ.regs (rT 0) (σ.regs src), σ.ptrs, σ.mem⟩ with hσ₂
  have hJ2 : J 0 σ₂ := hJ 0 σ σ₂ hσ rfl rfl (fun r h0 h1 => by
    simp [hσ₂, opEff, Function.update_of_ne h0, Function.update_of_ne h1])
  have hr0 : σ₂.regs (rT 0) = k := by simp [hσ₂, opEff, hk]
  have hr1 : σ₂.regs (rT 1) = 1 := by simp [hσ₂, opEff]
  obtain ⟨y, τ, hw, ⟨hy, -, -⟩, hτ⟩ := whileGt_count (r := rT 0)
    (body := seq (.op (.sub (rT 0) (rT 0) (rT 1))) s) k (1 + cs)
    (fun i x => J i x ∧ x.regs (rT 0) = (k : ℝ) - i ∧ x.regs (rT 1) = 1)
    (by
      intro i hi x ⟨hx, hx0, hx1⟩
      refine ⟨by
        rw [hx0, not_le, sub_pos]; exact_mod_cast hi, ?_⟩
      set x₀ := opEff (.sub (rT 0) (rT 0) (rT 1)) x with hx₀
      have hJ0 : J i x₀ := hJ i x x₀ hx rfl rfl (fun r h0 _ => by
        simp [hx₀, opEff, Function.update_of_ne h0])
      obtain ⟨y, τ, hs, hy, hy0, hy1, hτ⟩ := hstep i hi x₀ hJ0
      refine ⟨y, 1 + τ, .seq (exec_op' (i := .sub (rT 0) (rT 0) (rT 1)) trivial x) hs, ⟨hy, ?_, ?_⟩, by omega⟩
      · rw [hy0]; simp [hx₀, opEff, hx0, hx1]; ring
      · rw [hy1]; simp [hx₀, opEff, hx1])
    (fun x ⟨_, hx0, _⟩ => by rw [hx0]; simp)
    σ₂ ⟨hJ2, by rw [hr0]; simp, hr1⟩
  refine ⟨y, 2 + (1 + (τ + 0)), .seq h1 (.seq h2 (.seq hw .skip)), hy, ?_⟩
  have : k * (1 + cs + 2) = k * (cs + 3) := by ring
  omega

end MegiddoLP.LL.Comp


namespace MegiddoLP.LL.Comp
open SmaleNinth MegiddoLP.LL Stmt

def adr (W V L r j : ℕ) : ℤ := -(((W * V : ℕ) : ℤ) * ((r : ℤ) + 1)) + ((W * L + j : ℕ) : ℤ)

theorem lt_K {W V L j : ℕ} (hL : L < V) (hj : j < W) : W * L + j < W * V := by
  have : W * (L + 1) ≤ W * V := Nat.mul_le_mul_left _ hL
  rw [Nat.mul_succ] at this; omega

theorem adr_neg {W V L r j : ℕ} (hL : L < V) (hj : j < W) : adr W V L r j < 0 := by
  have h := lt_K hL hj
  unfold adr
  have : ((W * V : ℕ) : ℤ) ≤ ((W * V : ℕ) : ℤ) * ((r : ℤ) + 1) := by
    have : (0 : ℤ) ≤ r := by positivity
    nlinarith
  have : ((W * L + j : ℕ) : ℤ) < ((W * V : ℕ) : ℤ) := by exact_mod_cast h
  linarith

theorem div_mod_aux {K a x : ℕ} (hx : x < K) : (K * a + x) / K = a ∧ (K * a + x) % K = x := by
  have hK : 0 < K := by omega
  constructor
  · rw [Nat.mul_add_div hK, Nat.div_eq_of_lt hx, Nat.add_zero]
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

theorem adr_inj {W V L L' r r' j j' : ℕ} (hL : L < V) (hL' : L' < V) (hj : j < W) (hj' : j' < W)
    (h : adr W V L r j = adr W V L' r' j') : L = L' ∧ r = r' ∧ j = j' := by
  have hx := lt_K hL hj
  have hx' := lt_K hL' hj'
  unfold adr at h
  have hN : W * V * (r' + 1) + (W * L + j) = W * V * (r + 1) + (W * L' + j') := by
    have : ((W * V * (r' + 1) + (W * L + j) : ℕ) : ℤ) =
        ((W * V * (r + 1) + (W * L' + j') : ℕ) : ℤ) := by
      push_cast at h ⊢; linarith
    exact_mod_cast this
  have e1 := div_mod_aux (a := r' + 1) hx
  have e2 := div_mod_aux (a := r + 1) hx'
  rw [hN] at e1
  have hr : r = r' := by omega
  have hxx : W * L + j = W * L' + j' := by omega
  have f1 := div_mod_aux (a := L) hj
  have f2 := div_mod_aux (a := L') hj'
  rw [hxx] at f1
  refine ⟨by omega, hr, by omega⟩

def LRep (W V : ℕ) (inp : ℤ → ℝ) (sc : ℕ → ℝ) (ls : ℕ → List Row) (σ : St) : Prop :=
  (∀ s, σ.regs (rS s) = sc s) ∧
  (∀ L < V, σ.ptrs (pEnd L) = -(((W * V : ℕ) : ℤ) * (((ls L).length : ℤ) + 1))) ∧
  (∀ L < V, ∀ r < (ls L).length, ∀ j < W,
    σ.mem (adr W V L r j) = ((ls L).getD r (fun _ => 0)) j) ∧
  (∀ a : ℤ, 0 ≤ a → σ.mem a = inp a)

variable {W V : ℕ} {inp : ℤ → ℝ}

theorem LRep.frame {sc : ℕ → ℝ} {ls : ℕ → List Row} {σ σ' : St} (h : LRep W V inp sc ls σ)
    (hr : ∀ s, σ'.regs (rS s) = σ.regs (rS s)) (hp : ∀ L < V, σ'.ptrs (pEnd L) = σ.ptrs (pEnd L))
    (hm : σ'.mem = σ.mem) : LRep W V inp sc ls σ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun s => (hr s).trans (h1 s), fun L hL => (hp L hL).trans (h2 L hL), ?_, ?_⟩
  · intro L hL r hr' j hj; rw [hm]; exact h3 L hL r hr' j hj
  · intro a ha; rw [hm]; exact h4 a ha

theorem LRep.frame' {sc : ℕ → ℝ} {ls : ℕ → List Row} {σ σ' : St} (h : LRep W V inp sc ls σ)
    (hr : ∀ i, (∀ u, i ≠ rT u) → σ'.regs i = σ.regs i)
    (hp : ∀ q, q ≠ pAdr → σ'.ptrs q = σ.ptrs q) (hm : σ'.mem = σ.mem) : LRep W V inp sc ls σ' :=
  h.frame (fun s => hr _ (fun u => by simp)) (fun L _ => hp _ (by simp)) hm

theorem LRep.set {sc : ℕ → ℝ} {ls : ℕ → List Row} {σ σ' : St} (h : LRep W V inp sc ls σ)
    (s : ℕ) (x : ℝ) (hs : σ'.regs (rS s) = x) (hr : ∀ s', s' ≠ s → σ'.regs (rS s') = σ.regs (rS s'))
    (hp : ∀ L < V, σ'.ptrs (pEnd L) = σ.ptrs (pEnd L))
    (hm : σ'.mem = σ.mem) : LRep W V inp (Function.update sc s x) ls σ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun s' => ?_, fun L hL => (hp L hL).trans (h2 L hL), ?_, ?_⟩
  · by_cases e : s' = s
    · subst e; simpa using hs
    · rw [Function.update_of_ne e, hr s' e, h1]
  · intro L hL r hr' j hj; rw [hm]; exact h3 L hL r hr' j hj
  · intro a ha; rw [hm]; exact h4 a ha

theorem getD_append_left' (l l' : List Row) (r : ℕ) (hr : r < l.length) :
    (l ++ l').getD r (fun _ => 0) = l.getD r (fun _ => 0) := by
  exact List.getD_append _ _ _ _ hr

theorem LRep.emit {sc : ℕ → ℝ} {ls : ℕ → List Row} {σ σ' : St} (h : LRep W V inp sc ls σ)
    {L : ℕ} (hL : L < V) (row : Row)
    (hp : σ'.ptrs (pEnd L) = σ.ptrs (pEnd L) - ((W * V : ℕ) : ℤ))
    (hpo : ∀ L' < V, L' ≠ L → σ'.ptrs (pEnd L') = σ.ptrs (pEnd L'))
    (hm : ∀ j < W, σ'.mem (σ.ptrs (pEnd L) + ((W * L + j : ℕ) : ℤ)) = row j)
    (hmo : ∀ a, (∀ j < W, a ≠ σ.ptrs (pEnd L) + ((W * L + j : ℕ) : ℤ)) → σ'.mem a = σ.mem a)
    (hr : ∀ s, σ'.regs (rS s) = σ.regs (rS s)) :
    LRep W V inp sc (Function.update ls L (ls L ++ [row])) σ' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hpL : ∀ j, σ.ptrs (pEnd L) + ((W * L + j : ℕ) : ℤ) = adr W V L (ls L).length j := by
    intro j; rw [h2 L hL]; rfl
  refine ⟨fun s => (hr s).trans (h1 s), ?_, ?_, ?_⟩
  · intro L' hL'
    by_cases e : L' = L
    · subst e; rw [hp, h2 L' hL']; simp; ring
    · rw [hpo L' hL' e, h2 L' hL', Function.update_of_ne e]
  · intro L' hL' r hr' j hj
    by_cases e : L' = L
    · subst e
      simp only [Function.update_self, List.length_append, List.length_singleton] at hr' ⊢
      by_cases hrl : r = (ls L').length
      · subst hrl
        rw [← hpL, hm j hj, List.getD_eq_getElem _ _ (by simp)]
        simp
      · have hrl' : r < (ls L').length := by omega
        rw [hmo _ (fun j' hj' heq => by
          rw [hpL] at heq
          have := (adr_inj hL' hL' hj hj' heq).2.1; omega),
          getD_append_left' _ _ r hrl']
        exact h3 L' hL' r hrl' j hj
    · simp only [Function.update_of_ne e] at hr' ⊢
      rw [hmo _ (fun j' hj' heq => by
        rw [hpL] at heq
        exact e (adr_inj hL' hL hj hj' heq).1)]
      exact h3 L' hL' r hr' j hj
  · intro a ha
    rw [hmo a (fun j hj heq => by
      rw [hpL] at heq
      have := adr_neg (r := (ls L).length) hL hj
      omega)]
    exact h4 a ha

end MegiddoLP.LL.Comp


namespace MegiddoLP.LL.Comp
open SmaleNinth MegiddoLP.LL Stmt

theorem evalR_eq {σ : St} {W : ℕ} {sc : ℕ → ℝ} {r r2 : Row} (e : Ex) (he : e.colLt W)
    (hs : ∀ s, σ.regs (rS s) = sc s) (h1 : ∀ j < W, σ.regs (rR1 j) = r j)
    (h2 : ∀ j < W, σ.regs (rR2 j) = r2 j) : evalR σ e = e.eval sc r r2 := by
  induction e with
  | c x => rfl
  | v s => exact hs s
  | col j => exact h1 j he
  | col2 j => exact h2 j he
  | add a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]
  | sub a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]
  | mul a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]
  | div a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]

theorem evalR_eqO {σ : St} {sc : ℕ → ℝ} (e : Ex) (he : e.noCol)
    (hs : ∀ s, σ.regs (rS s) = sc s) : evalR σ e = e.evalO sc := by
  unfold Ex.evalO
  induction e with
  | c x => rfl
  | v s => exact hs s
  | col j => exact absurd he id
  | col2 j => exact absurd he id
  | add a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]
  | sub a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]
  | mul a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]
  | div a b iha ihb => simp only [evalR, Ex.eval] at iha ihb ⊢; rw [iha he.1, ihb he.2]

def maxDepth (es : List Ex) : ℕ := es.foldr (fun e m => max (exDepth e) m) 1

theorem le_maxDepth (es : List Ex) : 1 ≤ maxDepth es ∧ ∀ e ∈ es, exDepth e ≤ maxDepth es := by
  induction es with
  | nil => exact ⟨le_rfl, by simp⟩
  | cons a l ih =>
    simp only [maxDepth, List.foldr_cons] at ih ⊢
    refine ⟨le_max_of_le_right ih.1, ?_⟩
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih.2 e he)

theorem getD_prop (es : List Ex) (P : Ex → Prop) (h0 : P (.c 0)) (h : ∀ e ∈ es, P e) (j : ℕ) :
    P (es.getD j (.c 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases hj : es[j]? with
  | none => exact h0
  | some e => exact h e (List.mem_of_getElem? hj)

theorem mkRow_map (es : List Ex) (f : Ex → ℝ) (hf : f (.c 0) = 0) (j : ℕ) :
    mkRow (es.map f) j = f (es.getD j (.c 0)) := by
  unfold mkRow
  have := List.getD_map es (.c 0) (n := j) f
  rw [hf] at this; exact this

theorem depth_getD_le (es : List Ex) (j : ℕ) : exDepth (es.getD j (.c 0)) ≤ maxDepth es :=
  getD_prop es (fun e => exDepth e ≤ maxDepth es) (le_maxDepth es).1 (le_maxDepth es).2 j

def CurRel (W V : ℕ) (Z : Option ℕ) (st : RSt) (σ : St) : Prop :=
  match Z with
  | none => st.cur = []
  | some z => ∃ i ≤ (st.out z).length, st.cur = (st.out z).drop i ∧
      σ.ptrs pCur = -(((W * V : ℕ) : ℤ) * ((i : ℤ) + 1))

def SRep (W V : ℕ) (inp : ℤ → ℝ) (Z : Option ℕ) (st : RSt) (σ : St) : Prop :=
  LRep W V inp st.sc st.out σ ∧ (∀ j < W, σ.regs (rR2 j) = st.r2 j) ∧ CurRel W V Z st σ

variable {W V : ℕ} {inp : ℤ → ℝ}

theorem CurRel.congr {Z : Option ℕ} {st st' : RSt} {σ σ' : St} (h : CurRel W V Z st σ)
    (hc : st'.cur = st.cur) (ho : ∀ z, Z = some z → st'.out z = st.out z)
    (hp : σ'.ptrs pCur = σ.ptrs pCur) : CurRel W V Z st' σ' := by
  cases Z with
  | none => simpa [CurRel, hc] using h
  | some z =>
    obtain ⟨i, hi, hcur, hpc⟩ := h
    exact ⟨i, by rw [ho z rfl]; exact hi, by rw [hc, ho z rfl]; exact hcur, by rw [hp]; exact hpc⟩

theorem run_out (W V Y : ℕ) (Z : Option ℕ) (r : Row) (body : RS) (hb : body.wf W V Y Z)
    (L : ℕ) (hL : L = Y ∨ Z = some L) : ∀ st, (body.run r st).out L = st.out L := by
  induction body with
  | skip => intro st; rfl
  | seq a b iha ihb => intro st; simp only [RS.run]; rw [ihb hb.2, iha hb.1]
  | set s e => intro st; rfl
  | ite e a b iha ihb =>
    intro st; simp only [RS.run]
    split
    · exact iha hb.2.1 st
    · exact ihb hb.2.2 st
  | emit L' es =>
    intro st
    obtain ⟨_, hY, hZ, _⟩ := hb
    have hne : L ≠ L' := by
      rintro rfl
      rcases hL with rfl | h
      · exact hY rfl
      · exact hZ h
    simp only [RS.run]
    exact Function.update_of_ne hne _ _
  | next a b iha ihb =>
    intro st; simp only [RS.run]
    split
    · exact iha hb.1 _
    · exact ihb hb.2 _

theorem run_cur_none (W V Y : ℕ) (r : Row) (body : RS) (hb : body.wf W V Y none) :
    ∀ st : RSt, st.cur = [] → (body.run r st).cur = [] := by
  induction body with
  | skip => intro st h; exact h
  | seq a b iha ihb => intro st h; exact ihb hb.2 _ (iha hb.1 _ h)
  | set s e => intro st h; exact h
  | ite e a b iha ihb =>
    intro st h; simp only [RS.run]
    split
    · exact iha hb.2.1 st h
    · exact ihb hb.2.2 st h
  | emit L' es => intro st h; exact h
  | next a b iha ihb =>
    intro st h; simp only [RS.run]
    rw [h]; exact ihb hb.2 _ h

theorem LF_cRS (W V Y : ℕ) (Z : Option ℕ) (body : RS) : LF (cRS W V Y Z body) := by
  induction body with
  | skip => trivial
  | seq a b iha ihb => exact ⟨iha, ihb⟩
  | set s e => exact ⟨LF_cEx _ _, LF_copyReg _ _⟩
  | ite e a b iha ihb => exact ⟨LF_cEx _ _, iha, ihb⟩
  | emit L es => exact LF_emitCode _ _ _ _
  | next a b iha ihb =>
    cases Z with
    | none => exact ihb
    | some z => exact ⟨ihb, LF_loadRow _ _ _ _ _, LF_rep _ _ trivial, iha, trivial⟩

theorem drop_cons_facts {l t : List Row} {i : ℕ} {h : Row} (hd : l.drop i = h :: t) :
    i < l.length ∧ l.getD i (fun _ => 0) = h ∧ l.drop (i + 1) = t := by
  have hi : i < l.length := by
    by_contra hc
    rw [List.drop_eq_nil_iff.2 (by omega)] at hd
    simp at hd
  rw [List.drop_eq_getElem_cons hi] at hd
  obtain ⟨h1, h2⟩ := List.cons.inj hd
  exact ⟨hi, by rw [List.getD_eq_getElem _ _ hi, h1], h2⟩

theorem K_pos {W V z : ℕ} (hW : 0 < W) (hz : z < V) : (0 : ℤ) < ((W * V : ℕ) : ℤ) := by
  have : 0 < W * V := Nat.mul_pos hW (by omega)
  exact_mod_cast this

theorem neg_K_lt {K : ℤ} (hK : 0 < K) {a b : ℕ} (hab : a < b) :
    -(K * ((b : ℤ) + 1)) < -(K * ((a : ℤ) + 1)) := by
  have : (a : ℤ) < b := by exact_mod_cast hab
  nlinarith

theorem cRS_spec (hW : 0 < W) {Y : ℕ} {Z : Option ℕ} (_hY : Y < V)
    (hZ : ∀ z, Z = some z → z < V) (r : Row) (body : RS) (hb : body.wf W V Y Z) :
    ∀ st σ, SRep W V inp Z st σ → (∀ j < W, σ.regs (rR1 j) = r j) →
      ∃ σ' τ, Exec (cRS W V Y Z body) σ σ' τ ∧ SRep W V inp Z (body.run r st) σ' ∧
        (∀ j < W, σ'.regs (rR1 j) = r j) ∧ σ'.ptrs pRow = σ.ptrs pRow := by
  induction body with
  | skip => intro st σ h h1; exact ⟨σ, 0, .skip, h, h1, rfl⟩
  | seq a b iha ihb =>
    intro st σ h h1
    obtain ⟨σ₁, τ₁, e₁, h₁, h₁', p₁⟩ := iha hb.1 st σ h h1
    obtain ⟨σ₂, τ₂, e₂, h₂, h₂', p₂⟩ := ihb hb.2 _ σ₁ h₁ h₁'
    exact ⟨σ₂, τ₁ + τ₂, .seq e₁ e₂, h₂, h₂', p₂.trans p₁⟩
  | set s e =>
    intro st σ ⟨hL, h2, hc⟩ h1
    obtain ⟨σ₁, τ₁, e₁, p₁, m₁, v₁, f₁⟩ := cEx_spec e 0 σ
    have hf : ∀ i, (∀ u, i ≠ rT u) → σ₁.regs i = σ.regs i := fun i hi => f₁ i (fun u _ _ => hi u)
    have e₂ := exec_copyReg (d := rS s) (s := rT 0) (by simp) σ₁
    have hv : σ₁.regs (rT 0) = e.eval st.sc r st.r2 := by
      rw [v₁]; exact evalR_eq e hb hL.1 h1 h2
    refine ⟨_, _, .seq e₁ e₂, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine hL.set s _ (by simp [hv]) (fun s' hs' => ?_) (fun L _ => by simp [p₁])
        (by simp [m₁])
      simp only [Function.update_of_ne (Ne.symm ((rS_inj s s').not.2 (Ne.symm hs')))]
      exact hf _ (fun u => by simp)
    · intro j hj; simp only [Function.update_of_ne (rR2_ne_rS j s)]
      rw [hf _ (fun u => by simp)]; exact h2 j hj
    · exact hc.congr rfl (fun _ _ => rfl) (by simp [p₁])
    · intro j hj; simp only [Function.update_of_ne (rR1_ne_rS j s)]
      rw [hf _ (fun u => by simp)]; exact h1 j hj
    · simp [p₁]
  | ite e a b iha ihb =>
    intro st σ h h1
    obtain ⟨σ₁, τ₁, e₁, p₁, m₁, v₁, f₁⟩ := cEx_spec e 0 σ
    have hf : ∀ i, (∀ u, i ≠ rT u) → σ₁.regs i = σ.regs i := fun i hi => f₁ i (fun u _ _ => hi u)
    have hS : SRep W V inp Z st σ₁ :=
      ⟨h.1.frame' hf (fun q _ => by rw [p₁]) m₁,
        fun j hj => (hf _ (fun u => by simp)).trans (h.2.1 j hj),
        h.2.2.congr rfl (fun _ _ => rfl) (by rw [p₁])⟩
    have h1' : ∀ j < W, σ₁.regs (rR1 j) = r j := fun j hj => (hf _ (fun u => by simp)).trans (h1 j hj)
    have hv : σ₁.regs (rT 0) = e.eval st.sc r st.r2 := by
      rw [v₁]; exact evalR_eq e hb.1 h.1.1 h1 h.2.1
    by_cases hc : e.eval st.sc r st.r2 ≤ 0
    · obtain ⟨σ₂, τ₂, e₂, h₂, h₂', p₂⟩ := iha hb.2.1 st σ₁ hS h1'
      refine ⟨σ₂, _, .seq e₁ (.ifleT (by rw [hv]; exact hc) e₂), ?_, h₂', by rw [p₂, p₁]⟩
      simpa [RS.run, hc] using h₂
    · obtain ⟨σ₂, τ₂, e₂, h₂, h₂', p₂⟩ := ihb hb.2.2 st σ₁ hS h1'
      refine ⟨σ₂, _, .seq e₁ (.ifleF (by rw [hv]; exact hc) e₂), ?_, h₂', by rw [p₂, p₁]⟩
      simpa [RS.run, hc] using h₂
  | emit L es =>
    intro st σ ⟨hL, h2, hc⟩ h1
    obtain ⟨hLV, hLY, hLZ, -, hcol⟩ := hb
    obtain ⟨σ', τ, ex, pE, pO, mN, mO, fR⟩ :=
      emitCode_spec W V L es (maxDepth es) (fun j _ => depth_getD_le es j) σ
    have hf : ∀ i, (∀ u, i ≠ rT u) → σ'.regs i = σ.regs i := fun i hi => fR i (fun u _ => hi u)
    refine ⟨σ', τ, ex, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · refine hL.emit hLV _ pE (fun L' _ hne => pO _ (by simp) (by simpa using hne)) ?_ mO
        (fun s => hf _ (fun u => by simp))
      intro j hj
      rw [mN j hj, mkRow_map es _ rfl j]
      exact evalR_eq _ (getD_prop es (Ex.colLt W) trivial hcol j) hL.1 h1 h2
    · intro j hj; rw [hf _ (fun u => by simp)]; exact h2 j hj
    · refine hc.congr rfl (fun z hz => ?_) (pO _ (by simp) (by simp))
      have : z ≠ L := by rintro rfl; exact hLZ hz
      exact Function.update_of_ne this _ _
    · intro j hj; rw [hf _ (fun u => by simp)]; exact h1 j hj
    · exact pO _ (by simp) (by simp)
  | next a b iha ihb =>
    intro st σ h h1
    cases Z with
    | none =>
      have hcur : st.cur = [] := h.2.2
      obtain ⟨σ₂, τ₂, e₂, h₂, h₂', p₂⟩ := ihb hb.2 st σ h h1
      refine ⟨σ₂, τ₂, e₂, ?_, h₂', p₂⟩
      simp only [RS.run, hcur]; exact h₂
    | some z =>
      have hz := hZ z rfl
      obtain ⟨hL, h2, i, hi, hcur, hpc⟩ := h
      have hK := K_pos hW hz
      have hpe := hL.2.1 z hz
      cases hcl : st.cur with
      | nil =>
        have hi' : i = (st.out z).length := by
          rw [hcl] at hcur
          have := List.drop_eq_nil_iff.1 hcur.symm; omega
        obtain ⟨σ₂, τ₂, e₂, h₂, h₂', p₂⟩ :=
          ihb hb.2 st σ ⟨hL, h2, i, hi, hcur, hpc⟩ h1
        refine ⟨σ₂, _, .ifpleT (by rw [hpc, hpe, hi']) e₂, ?_, h₂', p₂⟩
        simp only [RS.run, hcl]; exact h₂
      | cons hd tl =>
        rw [hcl] at hcur
        obtain ⟨hil, hget, hdrop⟩ := drop_cons_facts hcur.symm
        have hgt : ¬ σ.ptrs pCur ≤ σ.ptrs (pEnd z) := by
          rw [hpc, hpe, not_le]; exact neg_K_lt hK hil
        obtain ⟨σ₁, τ₁, e₁, m₁, p₁, r₁, f₁⟩ :=
          loadRow_spec W V pCur z rR2 (by simp) (fun j j' h => (rR2_inj j j').1 h) σ
        obtain ⟨τ₂, e₂⟩ := exec_rep_pdec (W * V) pCur σ₁
        set σ₂ : St := ⟨σ₁.regs, Function.update σ₁.ptrs pCur (σ₁.ptrs pCur - ((W * V : ℕ) : ℤ)),
          σ₁.mem⟩ with hσ₂
        have f₁' : ∀ i, (∀ j, i ≠ rR2 j) → σ₁.regs i = σ.regs i := fun i hi => f₁ i (fun j _ => hi j)
        let st' : RSt := { st with cur := tl, r2 := hd }
        have hS : SRep W V inp (some z) st' σ₂ := by
          refine ⟨hL.frame (fun s => f₁' _ (fun j => by simp)) (fun L _ => ?_) m₁, ?_, ?_⟩
          · simp [hσ₂, p₁ _ (pEnd_ne_pAdr L)]
          · intro j hj
            simp only [hσ₂, st']
            rw [r₁ j hj, hpc]
            have := hL.2.2.1 z hz i hil j hj
            unfold adr at this
            rw [this, hget]
          · refine ⟨i + 1, by simp only [st']; omega, by simp only [st']; rw [hdrop], ?_⟩
            simp only [hσ₂, Function.update_self, p₁ _ pCur_ne_pAdr, hpc]
            push_cast; ring
        have h1' : ∀ j < W, σ₂.regs (rR1 j) = r j := fun j hj => by
          simp only [hσ₂]; rw [f₁' _ (fun j' => by simp)]; exact h1 j hj
        obtain ⟨σ₃, τ₃, e₃, h₃, h₃', p₃⟩ := iha hb.1 st' σ₂ hS h1'
        refine ⟨σ₃, _, .ifpleF hgt (.seq e₁ (.seq e₂ (.seq e₃ .skip))), ?_, h₃', ?_⟩
        · simp only [RS.run, hcl]; exact h₃
        · rw [p₃]; simp [hσ₂, p₁ _ pRow_ne_pAdr]

theorem scanLoop_spec (hW : 0 < W) {Y : ℕ} {Z : Option ℕ} (hY : Y < V)
    (hZ : ∀ z, Z = some z → z < V) (body : RS) (hb : body.wf W V Y Z) (Ylist : List Row) :
    ∀ n s0 st σ, s0 + n = Ylist.length → st.out Y = Ylist → SRep W V inp Z st σ →
      σ.ptrs pRow = -(((W * V : ℕ) : ℤ) * ((s0 : ℤ) + 1)) →
      ∃ σ' τ, Exec (scanLoop W V Y Z body) σ σ' τ ∧
        SRep W V inp Z ((Ylist.drop s0).foldl (fun st r => body.run r st) st) σ' ∧
        τ ≤ n * (scanLoop W V Y Z body).len + 1 := by
  have hK := K_pos hW hY
  intro n
  induction n with
  | zero =>
    intro s0 st σ hs hY' hS hp
    have hd : Ylist.drop s0 = [] := List.drop_eq_nil_iff.2 (by omega)
    refine ⟨σ, 1, .whilePgtExit ?_, by rw [hd]; exact hS, by omega⟩
    rw [hp, hS.1.2.1 Y hY, hY']
    have : s0 = Ylist.length := by omega
    rw [this]
  | succ n ih =>
    intro s0 st σ hs hY' hS hp
    have hlt : s0 < Ylist.length := by omega
    have hgt : ¬ σ.ptrs pRow ≤ σ.ptrs (pEnd Y) := by
      rw [hp, hS.1.2.1 Y hY, hY', not_le]; exact neg_K_lt hK hlt
    obtain ⟨σ₁, τ₁, e₁, m₁, p₁, r₁, f₁⟩ :=
      loadRow_spec W V pRow Y rR1 (by simp) (fun j j' h => (rR1_inj j j').1 h) σ
    have f₁' : ∀ i, (∀ j, i ≠ rR1 j) → σ₁.regs i = σ.regs i := fun i hi => f₁ i (fun j _ => hi j)
    have hS1 : SRep W V inp Z st σ₁ :=
      ⟨hS.1.frame (fun s => f₁' _ (fun j => by simp)) (fun L _ => p₁ _ (by simp)) m₁,
        fun j hj => (f₁' _ (fun j' => by simp)).trans (hS.2.1 j hj),
        hS.2.2.congr rfl (fun _ _ => rfl) (p₁ _ (by simp))⟩
    have hrow : ∀ j < W, σ₁.regs (rR1 j) = Ylist[s0] j := by
      intro j hj
      rw [r₁ j hj, hp]
      have := hS.1.2.2.1 Y hY s0 (by rw [hY']; exact hlt) j hj
      unfold adr at this
      rw [this, hY', List.getD_eq_getElem _ _ hlt]
    obtain ⟨σ₂, τ₂, e₂, hS2, -, p₂⟩ := cRS_spec hW hY hZ (Ylist[s0]) body hb st σ₁ hS1 hrow
    obtain ⟨τ₃, e₃⟩ := exec_rep_pdec (W * V) pRow σ₂
    set σ₃ : St := ⟨σ₂.regs, Function.update σ₂.ptrs pRow (σ₂.ptrs pRow - ((W * V : ℕ) : ℤ)),
      σ₂.mem⟩ with hσ₃
    have hS3 : SRep W V inp Z (body.run (Ylist[s0]) st) σ₃ :=
      ⟨hS2.1.frame (fun _ => rfl) (fun L _ => by simp [hσ₃]) rfl, hS2.2.1,
        hS2.2.2.congr rfl (fun _ _ => rfl) (by simp [hσ₃])⟩
    have hp3 : σ₃.ptrs pRow = -(((W * V : ℕ) : ℤ) * (((s0 + 1 : ℕ) : ℤ) + 1)) := by
      simp only [hσ₃, Function.update_self, p₂, p₁ _ pRow_ne_pAdr, hp]; push_cast; ring
    have hY3 : (body.run (Ylist[s0]) st).out Y = Ylist := by
      rw [run_out W V Y Z _ body hb Y (Or.inl rfl), hY']
    obtain ⟨σ₄, τ₄, e₄, hS4, hτ₄⟩ := ih (s0 + 1) _ σ₃ (by omega) hY3 hS3 hp3
    have eb : Exec (seqs [loadRow W V pRow Y rR1, cRS W V Y Z body, rep (W * V) (.op (.pdec pRow))])
        σ σ₃ (τ₁ + (τ₂ + (τ₃ + 0))) := .seq e₁ (.seq e₂ (.seq e₃ .skip))
    have hLF : LF (seqs [loadRow W V pRow Y rR1, cRS W V Y Z body, rep (W * V) (.op (.pdec pRow))]) :=
      ⟨LF_loadRow _ _ _ _ _, LF_cRS _ _ _ _ _, LF_rep _ _ trivial, trivial⟩
    have hle := Exec.le_len eb hLF
    refine ⟨σ₄, _, .whilePgtStep hgt eb e₄, ?_, ?_⟩
    · rw [List.drop_eq_getElem_cons hlt, List.foldl_cons]; exact hS4
    · have hl : (scanLoop W V Y Z body).len =
          (seqs [loadRow W V pRow Y rR1, cRS W V Y Z body, rep (W * V) (.op (.pdec pRow))]).len + 2 :=
        rfl
      rw [hl] at hτ₄ ⊢
      rw [Nat.succ_mul]
      omega

end MegiddoLP.LL.Comp


namespace MegiddoLP.LL.Comp
open SmaleNinth MegiddoLP.LL Stmt

variable {W V : ℕ} {inp : ℤ → ℝ}

theorem SRep.frame {Z : Option ℕ} {st : RSt} {x y : St} (h : SRep W V inp Z st x)
    (hr : ∀ i, (∀ u, i ≠ rT u) → y.regs i = x.regs i)
    (hp : ∀ L, y.ptrs (pEnd L) = x.ptrs (pEnd L)) (hc : y.ptrs pCur = x.ptrs pCur)
    (hm : y.mem = x.mem) : SRep W V inp Z st y :=
  ⟨h.1.frame (fun s => hr _ (fun u => by simp)) (fun L _ => hp L) hm,
    fun j hj => (hr _ (fun u => by simp)).trans (h.2.1 j hj), h.2.2.congr rfl (fun _ _ => rfl) hc⟩

theorem len_countDown (src : ℕ) (s : Stmt) : (countDown src s).len = s.len + 6 := by
  simp only [countDown, seqs, Stmt.len, copyReg]; omega

theorem LF_scanInit (Z : Option ℕ) : LF (scanInit W V Z) := by
  refine ⟨LF_seqs _ (fun s hs => ?_), ?_⟩
  · simp only [List.mem_map] at hs
    obtain ⟨j, -, rfl⟩ := hs; trivial
  · cases Z <;> trivial

theorem time_aux {t A B C N : ℕ} (h : t ≤ N * A + C) (hA : A ≤ B) (hC : C ≤ B) :
    t ≤ B * (N + 1) := by
  have := Nat.mul_le_mul_left N hA
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm B N]
  omega

def st0 (E : Env) (Z : Option ℕ) : RSt :=
  ⟨E.sc, E.ls, (match Z with | none => [] | some z => E.ls z), fun _ => 0⟩

theorem scanInit_spec {Z : Option ℕ} (hZ : ∀ z, Z = some z → z < V) (E : Env) (σ : St)
    (h : LRep W V inp E.sc E.ls σ) :
    ∃ σ' τ, Exec (scanInit W V Z) σ σ' τ ∧ SRep W V inp Z (st0 E Z) σ' := by
  obtain ⟨σ₁, τ₁, e₁, p₁, m₁, r₁, f₁⟩ := exec_seqs_map_range W
    (fun j => .op (.const (rR2 j) 0))
    (fun k x => x.ptrs = σ.ptrs ∧ x.mem = σ.mem ∧ (∀ j < k, x.regs (rR2 j) = 0) ∧
      (∀ i, (∀ j, i ≠ rR2 j) → x.regs i = σ.regs i))
    (by
      intro k _ x ⟨hp, hm, hr, hf⟩
      refine ⟨_, _, exec_op' (i := .const (rR2 k) 0) trivial x, hp, hm, ?_, ?_⟩
      · intro j hj
        by_cases e : j = k
        · subst e; simp
        · simp only [opEff_const]
          rw [Function.update_of_ne (by simpa using e)]; exact hr j (by omega)
      · intro i hi
        simp only [opEff_const]
        rw [Function.update_of_ne (hi k)]; exact hf i hi)
    σ ⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  have hL1 : LRep W V inp E.sc E.ls σ₁ :=
    h.frame (fun s => f₁ _ (fun j => by simp)) (fun L _ => by rw [p₁]) m₁
  cases Z with
  | none =>
    exact ⟨σ₁, τ₁ + 0, .seq e₁ .skip, hL1, fun j hj => r₁ j hj, rfl⟩
  | some z =>
    have hz := hZ z rfl
    refine ⟨_, τ₁ + 1, .seq e₁ (exec_op' (i := .pset pCur (-((W * V : ℕ) : ℤ))) trivial σ₁),
      hL1.frame (fun _ => rfl) (fun L _ => by simp) rfl, fun j hj => r₁ j hj, ?_⟩
    refine ⟨0, by simp, by simp [st0], by simp⟩

theorem scan_spec (hW : 0 < W) {Y : ℕ} {Z : Option ℕ} {body : RS}
    (hwf : OS.wf W V (.scan Y Z body)) (E : Env) (σ : St) (h : LRep W V inp E.sc E.ls σ) :
    ∃ σ' t, Exec (cOS W V (.scan Y Z body)) σ σ' t ∧
      LRep W V inp (scanEnv E Z body (E.ls Y)).sc (scanEnv E Z body (E.ls Y)).ls σ' ∧
      t ≤ ((cOS W V (.scan Y Z body)).len + 10) * ((E.ls Y).length + 1) := by
  obtain ⟨hY, hZ, hb⟩ := hwf
  obtain ⟨σ₁, τ₁, e₁, hS₁⟩ := scanInit_spec hZ E σ h
  have e₂ := exec_op' (i := .pset pRow (-((W * V : ℕ) : ℤ))) trivial σ₁
  have hS₂ : SRep W V inp Z (st0 E Z) (opEff (.pset pRow (-((W * V : ℕ) : ℤ))) σ₁) :=
    hS₁.frame (fun _ _ => rfl) (fun L => by simp) (by simp) rfl
  obtain ⟨σ₃, τ₃, e₃, hS₃, hτ₃⟩ := scanLoop_spec hW hY hZ body hb (E.ls Y) (E.ls Y).length 0
    (st0 E Z) _ (by omega) rfl hS₂ (by simp)
  refine ⟨σ₃, τ₁ + (1 + (τ₃ + 0)), .seq e₁ (.seq e₂ (.seq e₃ .skip)), ?_, ?_⟩
  · rw [List.drop_zero] at hS₃; exact hS₃.1
  · have hτ₁ := Exec.le_len e₁ (LF_scanInit (W := W) (V := V) Z)
    have hl : (cOS W V (.scan Y Z body)).len =
        (scanInit W V Z).len + (1 + ((scanLoop W V Y Z body).len + 0)) := rfl
    rw [hl]
    exact time_aux (A := (scanLoop W V Y Z body).len) (C := (scanInit W V Z).len + 2)
      (by omega) (by omega) (by omega)

theorem scanLast_spec (hW : 0 < W) {Y m : ℕ} {Z : Option ℕ} {body : RS}
    (hwf : OS.wf W V (.scanLast Y m Z body)) (E : Env) (k : ℕ) (hk : E.sc m = k)
    (hkl : k ≤ (E.ls Y).length) (σ : St) (h : LRep W V inp E.sc E.ls σ) :
    ∃ σ' t, Exec (cOS W V (.scanLast Y m Z body)) σ σ' t ∧
      LRep W V inp (scanEnv E Z body ((E.ls Y).drop ((E.ls Y).length - k))).sc
        (scanEnv E Z body ((E.ls Y).drop ((E.ls Y).length - k))).ls σ' ∧
      t ≤ ((cOS W V (.scanLast Y m Z body)).len + 10) * (k + 1) := by
  obtain ⟨hY, hZ, hb⟩ := hwf
  set K : ℤ := ((W * V : ℕ) : ℤ) with hKdef
  set len := (E.ls Y).length with hlen
  obtain ⟨σ₁, τ₁, e₁, hS₁⟩ := scanInit_spec hZ E σ h
  have e₂ := exec_op' (i := .pcopy pRow (pEnd Y)) trivial σ₁
  set σ₂ := opEff (.pcopy pRow (pEnd Y)) σ₁ with hσ₂
  have hS₂ : SRep W V inp Z (st0 E Z) σ₂ :=
    hS₁.frame (fun _ _ => rfl) (fun L => by simp [hσ₂]) (by simp [hσ₂]) rfl
  have hp₂ : σ₂.ptrs pRow = -(K * ((len : ℤ) + 1)) := by
    simp only [hσ₂, opEff_pcopy, Function.update_self]
    exact hS₁.1.2.1 Y hY
  obtain ⟨σ₃, τ₃, e₃, ⟨hS₃, hp₃⟩, hτ₃⟩ := countDown_spec (rS m) (rep (W * V) (.op (.pinc pRow)))
    k (W * V)
    (fun i x => SRep W V inp Z (st0 E Z) x ∧ x.ptrs pRow = -(K * ((len : ℤ) + 1)) + K * i)
    (by simp)
    (fun i x y ⟨hx, hxp⟩ hp hm hr => ⟨hx.frame
      (fun r hr' => hr r (hr' 0) (hr' 1)) (fun L => by rw [hp]) (by rw [hp]) hm, by rw [hp]; exact hxp⟩)
    (by
      intro i _ x ⟨hx, hxp⟩
      obtain ⟨τ, ex⟩ := exec_rep_pinc (W * V) pRow x
      refine ⟨_, τ, ex, ⟨hx.frame (fun _ _ => rfl) (fun L => by simp) (by simp) rfl, ?_⟩,
        rfl, rfl, ?_⟩
      · simp only [Function.update_self, hxp, hKdef]; push_cast; ring
      · have := Exec.le_len ex (LF_rep _ _ trivial)
        rw [len_rep] at this; simpa [Stmt.len] using this)
    σ₂ ⟨hS₂, by rw [hp₂]; simp⟩ (by rw [hS₂.1.1 m]; exact hk)
  have hp₃' : σ₃.ptrs pRow = -(K * (((len - k : ℕ) : ℤ) + 1)) := by
    rw [hp₃, hKdef]; push_cast [hkl]; ring
  obtain ⟨σ₄, τ₄, e₄, hS₄, hτ₄⟩ := scanLoop_spec hW hY hZ body hb (E.ls Y) k (len - k)
    (st0 E Z) σ₃ (by omega) rfl hS₃ hp₃'
  refine ⟨σ₄, τ₁ + (1 + (τ₃ + (τ₄ + 0))), .seq e₁ (.seq e₂ (.seq e₃ (.seq e₄ .skip))), hS₄.1, ?_⟩
  have hτ₁ := Exec.le_len e₁ (LF_scanInit (W := W) (V := V) Z)
  have hl : (cOS W V (.scanLast Y m Z body)).len =
      (scanInit W V Z).len + (1 + ((countDown (rS m) (rep (W * V) (.op (.pinc pRow)))).len +
        ((scanLoop W V Y Z body).len + 0))) := rfl
  have hcd : (countDown (rS m) (rep (W * V) (.op (.pinc pRow)))).len = W * V + 6 := by
    rw [len_countDown, len_rep]; simp [Stmt.len]
  have hτ₃' : τ₃ ≤ k * (W * V + 3) + 4 := by simpa [Stmt.len] using hτ₃
  have hmul : k * (W * V + 3) + k * (scanLoop W V Y Z body).len =
      k * (W * V + 3 + (scanLoop W V Y Z body).len) := by ring
  rw [hl, hcd]
  exact time_aux (A := W * V + 3 + (scanLoop W V Y Z body).len) (C := (scanInit W V Z).len + 6)
    (by omega) (by omega) (by omega)

theorem dropLast_spec {L m : ℕ} (hL : L < V) (E : Env) (k : ℕ) (hk : E.sc m = k)
    (hkl : k ≤ (E.ls L).length) (σ : St) (h : LRep W V inp E.sc E.ls σ) :
    ∃ σ' t, Exec (cOS W V (.dropLast L m)) σ σ' t ∧
      LRep W V inp E.sc (Function.update E.ls L ((E.ls L).take ((E.ls L).length - k))) σ' ∧
      t ≤ ((cOS W V (.dropLast L m)).len + 10) * (k + 1) := by
  set K : ℤ := ((W * V : ℕ) : ℤ) with hKdef
  obtain ⟨σ₃, τ₃, e₃, ⟨hp₃, hpo₃, hm₃, hr₃⟩, hτ₃⟩ :=
    countDown_spec (rS m) (rep (W * V) (.op (.pinc (pEnd L)))) k (W * V)
    (fun i x => x.ptrs (pEnd L) = σ.ptrs (pEnd L) + K * i ∧
      (∀ L', L' ≠ L → x.ptrs (pEnd L') = σ.ptrs (pEnd L')) ∧ x.mem = σ.mem ∧
      ∀ s, x.regs (rS s) = σ.regs (rS s))
    (by simp)
    (fun i x y ⟨h1, h2, h3, h4⟩ hp hm hr => ⟨by rw [hp]; exact h1,
      fun L' hL' => by rw [hp]; exact h2 L' hL', by rw [hm]; exact h3,
      fun s => by rw [hr _ (by simp) (by simp)]; exact h4 s⟩)
    (by
      intro i _ x ⟨h1, h2, h3, h4⟩
      obtain ⟨τ, ex⟩ := exec_rep_pinc (W * V) (pEnd L) x
      refine ⟨_, τ, ex, ⟨?_, fun L' hL' => ?_, h3, h4⟩, rfl, rfl, ?_⟩
      · simp only [Function.update_self, h1, hKdef]; push_cast; ring
      · dsimp only; rw [Function.update_of_ne (by simpa using hL')]; exact h2 L' hL'
      · have := Exec.le_len ex (LF_rep _ _ trivial)
        rw [len_rep] at this; simpa [Stmt.len] using this)
    σ ⟨by simp, fun _ _ => rfl, rfl, fun _ => rfl⟩ (by rw [h.1 m, hk])
  refine ⟨σ₃, τ₃, e₃, ⟨fun s => by rw [hr₃ s, h.1 s], ?_, ?_, ?_⟩, ?_⟩
  · intro L' hL'
    by_cases e : L' = L
    · subst e
      simp only [Function.update_self, List.length_take, hp₃, h.2.1 L' hL', hKdef]
      rw [min_eq_left (by omega)]
      push_cast [hkl]; ring
    · rw [hpo₃ L' e, Function.update_of_ne e]; exact h.2.1 L' hL'
  · intro L' hL' r hr j hj
    rw [hm₃]
    by_cases e : L' = L
    · subst e
      simp only [Function.update_self, List.length_take] at hr ⊢
      have hr' : r < (E.ls L').length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take,
        ← List.getD_eq_getElem _ (fun _ => 0) hr']
      exact h.2.2.1 L' hL' r hr' j hj
    · simp only [Function.update_of_ne e] at hr ⊢
      exact h.2.2.1 L' hL' r hr j hj
  · intro a ha; rw [hm₃]; exact h.2.2.2 a ha
  · have hl : (cOS W V (.dropLast L m)).len = W * V + 6 := by
      show (countDown _ _).len = _
      rw [len_countDown, len_rep]; simp [Stmt.len]
    rw [hl]
    exact time_aux (A := W * V + 3) (C := 4) (by simpa [Stmt.len] using hτ₃) (by omega) (by omega)

theorem clear_spec {L : ℕ} (hL : L < V) (E : Env) (σ : St) (h : LRep W V inp E.sc E.ls σ) :
    ∃ σ' t, Exec (cOS W V (.clear L)) σ σ' t ∧
      LRep W V inp E.sc (Function.update E.ls L []) σ' ∧ t ≤ ((cOS W V (.clear L)).len + 10) * 1 := by
  refine ⟨_, 1, exec_op' (i := .pset (pEnd L) (-((W * V : ℕ) : ℤ))) trivial σ,
    ⟨fun s => h.1 s, ?_, ?_, fun a ha => h.2.2.2 a ha⟩, by simp [cOS, Stmt.len]⟩
  · intro L' hL'
    by_cases e : L' = L
    · subst e; simp
    · simp only [opEff_pset]
      rw [Function.update_of_ne (by simpa using e), Function.update_of_ne e]; exact h.2.1 L' hL'
  · intro L' hL' r hr j hj
    by_cases e : L' = L
    · subst e; simp at hr
    · simp only [Function.update_of_ne e] at hr ⊢
      exact h.2.2.1 L' hL' r hr j hj

end MegiddoLP.LL.Comp


namespace MegiddoLP.LL.Comp
open SmaleNinth MegiddoLP.LL Stmt

variable {W V : ℕ} {inp : ℤ → ℝ}

theorem getD_cols (d j : ℕ) :
    ((List.range (d + 1)).map Ex.col).getD j (.c 0) = if j < d + 1 then Ex.col j else Ex.c 0 := by
  by_cases hj : j < d + 1 <;> simp [List.getD_eq_getElem?_getD, hj]

theorem mkRow_range (d j : ℕ) (f : ℕ → ℝ) :
    mkRow ((List.range (d + 1)).map f) j = if j < d + 1 then f j else 0 := by
  by_cases hj : j < d + 1 <;> simp [mkRow, List.getD_eq_getElem?_getD, hj]

theorem update_append_range (ls : ℕ → List Row) (L i : ℕ) (g : ℕ → Row) :
    Function.update (Function.update ls L (ls L ++ (List.range i).map g)) L
      ((Function.update ls L (ls L ++ (List.range i).map g)) L ++ [g i]) =
    Function.update ls L (ls L ++ (List.range (i + 1)).map g) := by
  simp [List.range_succ]

noncomputable def lpRow (inp : ℤ → ℝ) (n d i : ℕ) : Row :=
  mkRow ((List.range (d + 1)).map fun (j : ℕ) =>
    if j < d then inp (2 + (i : ℤ) * (d : ℤ) + (j : ℤ)) else inp (2 + (n : ℤ) * (d : ℤ) + (i : ℤ)))

theorem lpRows_eq (inp : ℤ → ℝ) (n d : ℕ) : lpRows inp n d = (List.range n).map (lpRow inp n d) :=
  rfl

def loadBody (W V L d : ℕ) : Stmt :=
  seqs [.op (.sub (rT 5) (rT 5) (rT 6)),
    seqs ((List.range d).map fun j => seq (.op (.load (rR1 j) pA)) (.op (.pinc pA))),
    .op (.load (rR1 d) pB), .op (.pinc pB),
    emitCode W V L ((List.range (d + 1)).map Ex.col)]

theorem LF_loadBody (W V L d : ℕ) : LF (loadBody W V L d) := by
  refine ⟨trivial, LF_seqs _ (fun s hs => ?_), trivial, trivial, LF_emitCode _ _ _ _, trivial⟩
  simp only [List.mem_map] at hs
  obtain ⟨j, -, rfl⟩ := hs
  exact ⟨trivial, trivial⟩

def LInv (W V : ℕ) (inp : ℤ → ℝ) (E : Env) (L n d i : ℕ) (x : St) : Prop :=
  LRep W V inp E.sc (Function.update E.ls L (E.ls L ++ (List.range i).map (lpRow inp n d))) x ∧
    x.regs (rT 5) = (n : ℝ) - i ∧ x.regs (rT 6) = 1 ∧ x.ptrs pA = 2 + (i : ℤ) * (d : ℤ) ∧
    x.ptrs pB = 2 + (n : ℤ) * (d : ℤ) + (i : ℤ)

theorem loadBody_spec {L d : ℕ} (hL : L < V) (E : Env) (n i : ℕ)
    (x : St) (hx : LInv W V inp E L n d i x) :
    ∃ y t, Exec (loadBody W V L d) x y t ∧ LInv W V inp E L n d (i + 1) y := by
  obtain ⟨hR, h5, h6, hpA, hpB⟩ := hx
  have e1 := exec_op' (i := .sub (rT 5) (rT 5) (rT 6)) trivial x
  set x1 := opEff (.sub (rT 5) (rT 5) (rT 6)) x with hx1
  obtain ⟨x2, τ2, e2, m2, pa2, po2, r2, f2⟩ := exec_seqs_map_range d
    (fun j => seq (.op (.load (rR1 j) pA)) (.op (.pinc pA)))
    (fun k y => y.mem = x.mem ∧ y.ptrs pA = x.ptrs pA + k ∧ (∀ q, q ≠ pA → y.ptrs q = x.ptrs q) ∧
      (∀ j < k, y.regs (rR1 j) = inp (2 + (i : ℤ) * (d : ℤ) + (j : ℤ))) ∧
      (∀ r, (∀ j, r ≠ rR1 j) → y.regs r = x1.regs r))
    (by
      intro k hk y ⟨hm, hpa, hpo, hr, hf⟩
      have ea := exec_op' (i := .load (rR1 k) pA) trivial y
      have eb := exec_op' (i := .pinc pA) trivial (opEff (.load (rR1 k) pA) y)
      refine ⟨_, _, .seq ea eb, by simp [hm], by simp [hpa]; ring, fun q hq => by simp [hq, hpo q hq],
        ?_, ?_⟩
      · intro j hj
        simp only [opEff_pinc, opEff_load]
        by_cases e : j = k
        · subst e
          simp only [Function.update_self, hpa, hpA, hm]
          rw [hR.2.2.2 _ (by positivity)]
        · rw [Function.update_of_ne (by simpa using e)]; exact hr j (by omega)
      · intro r hr'
        simp only [opEff_pinc, opEff_load]
        rw [Function.update_of_ne (hr' k)]; exact hf r hr')
    x1 ⟨by simp [hx1], by simp [hx1], fun q _ => by simp [hx1], fun j hj => absurd hj (Nat.not_lt_zero _),
      fun _ _ => rfl⟩
  have e3 := exec_op' (i := .load (rR1 d) pB) trivial x2
  set x3 := opEff (.load (rR1 d) pB) x2 with hx3
  have e4 := exec_op' (i := .pinc pB) trivial x3
  set x4 := opEff (.pinc pB) x3 with hx4

  have hreg4 : ∀ r, (∀ j, r ≠ rR1 j) → x4.regs r = x1.regs r := by
    intro r hr; simp only [hx4, hx3, opEff_pinc, opEff_load]
    rw [Function.update_of_ne (hr d)]; exact f2 r hr
  have hrow4 : ∀ j < d + 1, x4.regs (rR1 j) =
      if j < d then inp (2 + (i : ℤ) * (d : ℤ) + (j : ℤ)) else inp (2 + (n : ℤ) * (d : ℤ) + (i : ℤ)) := by
    intro j hj
    simp only [hx4, hx3, opEff_pinc, opEff_load]
    by_cases e : j = d
    · subst e
      simp only [Function.update_self, lt_irrefl, if_false]
      rw [po2 pB (by simp), m2, hpB]
      exact hR.2.2.2 _ (by positivity)
    · rw [Function.update_of_ne (by simpa using e), r2 j (by omega), if_pos (by omega)]
  have hR4 : LRep W V inp E.sc (Function.update E.ls L (E.ls L ++ (List.range i).map (lpRow inp n d))) x4 :=
    hR.frame (fun s => by rw [hreg4 _ (fun j => by simp)]; simp [hx1])
      (fun L' _ => by simp [hx4, hx3, po2 _ (by simp : pEnd L' ≠ pA)])
      (by simp [hx4, hx3, m2])
  have hpA4 : x4.ptrs pA = 2 + ((i + 1 : ℕ) : ℤ) * (d : ℤ) := by
    simp only [hx4, hx3, opEff_pinc, opEff_load]
    rw [Function.update_of_ne (by simp), pa2, hpA]; push_cast; ring
  have hpB4 : x4.ptrs pB = 2 + (n : ℤ) * (d : ℤ) + ((i + 1 : ℕ) : ℤ) := by
    simp only [hx4, hx3, opEff_pinc, opEff_load, Function.update_self]
    rw [po2 pB (by simp), hpB]; push_cast; ring
  have h54 : x4.regs (rT 5) = (n : ℝ) - ((i + 1 : ℕ) : ℝ) := by
    rw [hreg4 _ (fun j => by simp)]; simp [hx1, h5, h6]; ring
  have h64 : x4.regs (rT 6) = 1 := by
    rw [hreg4 _ (fun j => by simp)]; simp [hx1, h6]

  obtain ⟨x5, τ5, e5, pE, pO, mN, mO, fR⟩ := emitCode_spec W V L ((List.range (d + 1)).map Ex.col) 1
    (fun j _ => by rw [getD_cols]; split <;> simp [exDepth]) x4
  refine ⟨x5, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 .skip)))), ?_, ?_, ?_, ?_, ?_⟩
  · have := hR4.emit hL (lpRow inp n d i) pE (fun L' _ hne => pO _ (by simp) (by simpa using hne))
      (fun j hj => by
        rw [mN j hj, getD_cols, lpRow, mkRow_range]
        by_cases hjd : j < d + 1
        · rw [if_pos hjd, if_pos hjd]; exact hrow4 j hjd
        · rw [if_neg hjd, if_neg hjd]; rfl)
      mO (fun s => fR _ (fun u hu => by simp))
    rwa [update_append_range] at this
  · rw [fR _ (fun u hu => by simp; omega)]; exact h54
  · rw [fR _ (fun u hu => by simp; omega)]; exact h64
  · rw [pO _ (by simp) (by simp)]; exact hpA4
  · rw [pO _ (by simp) (by simp)]; exact hpB4

theorem loadLP_spec {L d : ℕ} (hL : L < V) (E : Env) (n : ℕ) (hn : inp 0 = n) (σ : St)
    (h : LRep W V inp E.sc E.ls σ) :
    ∃ σ' t, Exec (cOS W V (.loadLP L d)) σ σ' t ∧
      LRep W V inp E.sc (Function.update E.ls L (E.ls L ++ lpRows inp n d)) σ' ∧
      t ≤ ((cOS W V (.loadLP L d)).len + 10) * (n + 1) := by
  have e1 := exec_op' (i := .pset pAdr 0) trivial σ
  have e2 := exec_op' (i := .load (rT 2) pAdr) trivial (opEff (.pset pAdr 0) σ)
  have e3 := exec_op' (i := .pset pA 2) trivial (opEff (.load (rT 2) pAdr) (opEff (.pset pAdr 0) σ))
  have e4 := exec_op' (i := .pset pB 2) trivial
    (opEff (.pset pA 2) (opEff (.load (rT 2) pAdr) (opEff (.pset pAdr 0) σ)))
  set σd := opEff (.pset pB 2)
    (opEff (.pset pA 2) (opEff (.load (rT 2) pAdr) (opEff (.pset pAdr 0) σ))) with hσd
  have hRd : LRep W V inp E.sc E.ls σd :=
    h.frame (fun s => by simp [hσd]) (fun L' _ => by simp [hσd]) (by simp [hσd])
  have h2d : σd.regs (rT 2) = n := by
    simp [hσd]; rw [h.2.2.2 0 le_rfl, hn]
  obtain ⟨σe, τe, e5, ⟨hRe, h2e, hpAe, hpBe⟩, hτe⟩ := countDown_spec (rT 2) (rep d (.op (.pinc pB)))
    n d
    (fun i x => LRep W V inp E.sc E.ls x ∧ x.regs (rT 2) = n ∧ x.ptrs pA = 2 ∧
      x.ptrs pB = 2 + (i : ℤ) * (d : ℤ))
    (by simp)
    (fun i x y ⟨h1, h2, h3, h4⟩ hp hm hr => ⟨h1.frame (fun s => hr _ (by simp) (by simp))
      (fun L' _ => by rw [hp]) hm, by rw [hr _ (by simp) (by simp)]; exact h2, by rw [hp]; exact h3,
      by rw [hp]; exact h4⟩)
    (by
      intro i _ x ⟨h1, h2, h3, h4⟩
      obtain ⟨τ, ex⟩ := exec_rep_pinc d pB x
      refine ⟨_, τ, ex, ⟨h1.frame (fun _ => rfl) (fun L' _ => by simp) rfl, h2, by simp [h3],
        by simp [h4]; ring⟩, rfl, rfl, ?_⟩
      have := Exec.le_len ex (LF_rep _ _ trivial)
      rw [len_rep] at this; simpa [Stmt.len] using this)
    σd ⟨hRd, h2d, by simp [hσd], by simp [hσd]⟩ h2d
  have e6 := exec_copyReg (d := rT 5) (s := rT 2) (by simp) σe
  have e7 := exec_op' (i := .const (rT 6) 1) trivial
    ⟨Function.update σe.regs (rT 5) (σe.regs (rT 2)), σe.ptrs, σe.mem⟩
  set σg := opEff (.const (rT 6) 1)
    ⟨Function.update σe.regs (rT 5) (σe.regs (rT 2)), σe.ptrs, σe.mem⟩ with hσg
  have hIg : LInv W V inp E L n d 0 σg := by
    refine ⟨?_, by simp [hσg, h2e], by simp [hσg], by simp [hσg, hpAe], by simp [hσg, hpBe]⟩
    simp only [List.range_zero, List.map_nil, List.append_nil, Function.update_eq_self]
    exact hRe.frame (fun s => by simp [hσg]) (fun L' _ => by simp [hσg]) (by simp [hσg])
  obtain ⟨σh, τh, e8, hIh, hτh⟩ := whileGt_count (r := rT 5) (body := loadBody W V L d) n
    (loadBody W V L d).len (LInv W V inp E L n d)
    (fun i hi x hx => ⟨by rw [hx.2.1, not_le, sub_pos]; exact_mod_cast hi, by
      obtain ⟨y, t, ey, hy⟩ := loadBody_spec hL E n i x hx
      exact ⟨y, t, ey, hy, Exec.le_len ey (LF_loadBody W V L d)⟩⟩)
    (fun x hx => by rw [hx.2.1]; simp) σg hIg
  refine ⟨σh, _, .seq e1 (.seq e2 (.seq e3 (.seq e4 (.seq e5 (.seq e6 (.seq e7 (.seq e8 .skip))))))),
    ?_, ?_⟩
  · rw [lpRows_eq]; exact hIh.1
  · have hl : (cOS W V (.loadLP L d)).len =
        1 + (1 + (1 + (1 + ((countDown (rT 2) (rep d (.op (.pinc pB)))).len + (2 + (1 +
          ((loadBody W V L d).len + 2 + 0))))))) := rfl
    have hcd : (countDown (rT 2) (rep d (.op (.pinc pB)))).len = d + 6 := by
      rw [len_countDown, len_rep]; simp [Stmt.len]
    have hτe' : τe ≤ n * (d + 3) + 4 := by simpa [Stmt.len] using hτe
    have hmul : n * (d + 3) + n * ((loadBody W V L d).len + 2) =
        n * (d + 3 + ((loadBody W V L d).len + 2)) := by ring
    rw [hl, hcd]
    exact time_aux (A := d + 3 + ((loadBody W V L d).len + 2)) (C := 12)
      (by omega) (by omega) (by omega)

end MegiddoLP.LL.Comp


namespace MegiddoLP.LL.Comp
open SmaleNinth MegiddoLP.LL Stmt

variable {W V : ℕ} {inp : ℤ → ℝ}

theorem cEx_run (e : Ex) (σ : St) :
    ∃ σ' τ, Exec (cEx e 0) σ σ' τ ∧ CExSpec e 0 σ σ' ∧ τ ≤ (cEx e 0).len := by
  obtain ⟨σ', τ, h, hs⟩ := cEx_spec e 0 σ
  exact ⟨σ', τ, h, hs, Exec.le_len h (LF_cEx e 0)⟩

theorem cEx_LRep {e : Ex} {σ σ' : St} {sc : ℕ → ℝ} {ls : ℕ → List Row}
    (h : LRep W V inp sc ls σ) (hs : CExSpec e 0 σ σ') : LRep W V inp sc ls σ' :=
  h.frame' (fun i hi => hs.2.2.2 i (fun u _ _ => hi u)) (fun q _ => by rw [hs.1]) hs.2.1

theorem cOS_spec (hW : 0 < W) {P : OS} {E E' : Env} {c : ℕ} (h : LExec inp P E E' c) :
    P.wf W V → ∀ σ, LRep W V inp E.sc E.ls σ →
      ∃ σ' t, Exec (cOS W V P) σ σ' t ∧ LRep W V inp E'.sc E'.ls σ' ∧
        t ≤ ((cOS W V P).len + 10) * c := by
  induction h with
  | skip => intro _ σ hσ; exact ⟨σ, 0, .skip, hσ, by omega⟩
  | @seq a b E E₁ E₂ c₁ c₂ _ _ iha ihb =>
    intro hwf σ hσ
    obtain ⟨σ₁, t₁, e₁, h₁, ht₁⟩ := iha hwf.1 σ hσ
    obtain ⟨σ₂, t₂, e₂, h₂, ht₂⟩ := ihb hwf.2 σ₁ h₁
    refine ⟨σ₂, t₁ + t₂, .seq e₁ e₂, h₂, ?_⟩
    show _ ≤ ((cOS W V a).len + (cOS W V b).len + 10) * (c₁ + c₂)
    have := Nat.mul_le_mul_right c₁
      (show (cOS W V a).len + 10 ≤ (cOS W V a).len + (cOS W V b).len + 10 by omega)
    have := Nat.mul_le_mul_right c₂
      (show (cOS W V b).len + 10 ≤ (cOS W V a).len + (cOS W V b).len + 10 by omega)
    rw [Nat.mul_add]; omega
  | @set s e E =>
    intro hwf σ hσ
    obtain ⟨σ₁, τ₁, e₁, hs₁, hτ₁⟩ := cEx_run e σ
    obtain ⟨p₁, m₁, v₁, f₁⟩ := hs₁
    have hf : ∀ i, (∀ u, i ≠ rT u) → σ₁.regs i = σ.regs i := fun i hi => f₁ i (fun u _ _ => hi u)
    have e₂ := exec_copyReg (d := rS s) (s := rT 0) (by simp) σ₁
    refine ⟨_, _, .seq e₁ e₂, ?_, ?_⟩
    · refine hσ.set s _ (by simp [v₁, evalR_eqO e hwf hσ.1]) (fun s' hs' => ?_)
        (fun L _ => by simp [p₁]) (by simp [m₁])
      simp only [Function.update_of_ne (Ne.symm ((rS_inj s s').not.2 (Ne.symm hs')))]
      exact hf _ (fun u => by simp)
    · show _ ≤ ((cEx e 0).len + (1 + 1) + 10) * 1
      omega
  | @iteT e a b E E' c hc _ iha =>
    intro hwf σ hσ
    obtain ⟨σ₁, τ₁, e₁, hs₁, hτ₁⟩ := cEx_run e σ
    have hv : σ₁.regs (rT 0) = e.evalO E.sc := by rw [hs₁.2.2.1, evalR_eqO e hwf.1 hσ.1]
    obtain ⟨σ₂, t₂, e₂, h₂, ht₂⟩ := iha hwf.2.1 σ₁ (cEx_LRep hσ hs₁)
    refine ⟨σ₂, _, .seq e₁ (.ifleT (by rw [hv]; exact hc) e₂), h₂, ?_⟩
    show _ ≤ ((cEx e 0).len + ((cOS W V a).len + (cOS W V b).len + 2) + 10) * (c + 1)
    rw [Nat.mul_comm] at ht₂
    exact time_aux (A := (cOS W V a).len + 10) (C := (cEx e 0).len + 1) (by omega) (by omega)
      (by omega)
  | @iteF e a b E E' c hc _ ihb =>
    intro hwf σ hσ
    obtain ⟨σ₁, τ₁, e₁, hs₁, hτ₁⟩ := cEx_run e σ
    have hv : σ₁.regs (rT 0) = e.evalO E.sc := by rw [hs₁.2.2.1, evalR_eqO e hwf.1 hσ.1]
    obtain ⟨σ₂, t₂, e₂, h₂, ht₂⟩ := ihb hwf.2.2 σ₁ (cEx_LRep hσ hs₁)
    refine ⟨σ₂, _, .seq e₁ (.ifleF (by rw [hv]; exact hc) e₂), h₂, ?_⟩
    show _ ≤ ((cEx e 0).len + ((cOS W V a).len + (cOS W V b).len + 2) + 10) * (c + 1)
    rw [Nat.mul_comm] at ht₂
    exact time_aux (A := (cOS W V b).len + 10) (C := (cEx e 0).len + 2) (by omega) (by omega)
      (by omega)
  | @loopExit e body E hc =>
    intro hwf σ hσ
    obtain ⟨σ₁, τ₁, e₁, hs₁, hτ₁⟩ := cEx_run e σ
    have hv : σ₁.regs (rT 0) = e.evalO E.sc := by rw [hs₁.2.2.1, evalR_eqO e hwf.1 hσ.1]
    refine ⟨σ₁, _, .seq e₁ (.whileGtExit (by rw [hv]; exact hc)), cEx_LRep hσ hs₁, ?_⟩
    show _ ≤ ((cEx e 0).len + ((cOS W V body).len + (cEx e 0).len + 2) + 10) * 1
    omega
  | @loopStep e body E E₁ E₂ c₁ c₂ hc _ _ ihb ihl =>
    intro hwf σ hσ
    obtain ⟨σa, τa, ea, hsa, hτa⟩ := cEx_run e σ
    have hv : σa.regs (rT 0) = e.evalO E.sc := by rw [hsa.2.2.1, evalR_eqO e hwf.1 hσ.1]
    obtain ⟨σb, tb, eb, hb, htb⟩ := ihb hwf.2 σa (cEx_LRep hσ hsa)
    obtain ⟨σ₂, t₂, e₂, h₂, ht₂⟩ := ihl hwf σb hb
    change Exec (seq (cEx e 0) (.whileGt (rT 0) (seq (cOS W V body) (cEx e 0)))) σb σ₂ t₂ at e₂
    change t₂ ≤ ((cEx e 0).len + ((cOS W V body).len + (cEx e 0).len + 2) + 10) * c₂ at ht₂
    cases e₂ with
    | seq hx hw =>
      refine ⟨σ₂, _, .seq ea (.whileGtStep (by rw [hv]; exact hc) (.seq eb hx) hw), h₂, ?_⟩
      show _ ≤ ((cEx e 0).len + ((cOS W V body).len + (cEx e 0).len + 2) + 10) * (c₁ + c₂ + 1)
      have := Nat.mul_le_mul_right c₁ (show (cOS W V body).len + 10 ≤
        (cEx e 0).len + ((cOS W V body).len + (cEx e 0).len + 2) + 10 by omega)
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
      omega
  | @clear L E =>
    intro hwf σ hσ
    exact clear_spec hwf E σ hσ
  | @scan Y Z body E =>
    intro hwf σ hσ
    exact scan_spec hW hwf E σ hσ
  | @scanLast Y m Z body E k hk hkl =>
    intro hwf σ hσ
    exact scanLast_spec hW hwf E k hk hkl σ hσ
  | @dropLast L m E k hk hkl =>
    intro hwf σ hσ
    exact dropLast_spec hwf E k hk hkl σ hσ
  | @loadLP L d E n hn =>
    intro hwf σ hσ
    exact loadLP_spec hwf.1 E n hn σ hσ

end MegiddoLP.LL.Comp


namespace MegiddoLP.LL
open SmaleNinth Stmt MegiddoLP.LL.Comp

theorem Comp.prologue_spec (W V : ℕ) (inp : ℤ → ℝ) :
    ∃ σ' τ, Exec (prologue W V) ⟨fun _ => 0, fun _ => 0, inp⟩ σ' τ ∧
      LRep W V inp Env.init.sc Env.init.ls σ' := by
  obtain ⟨σ', τ, h, hr, hm, hp⟩ := exec_seqs_map_range V
    (fun L => .op (.pset (pEnd L) (-((W * V : ℕ) : ℤ))))
    (fun k x => x.regs = (fun _ => 0) ∧ x.mem = inp ∧
      ∀ L < k, x.ptrs (pEnd L) = -((W * V : ℕ) : ℤ))
    (by
      intro k _ x ⟨hr, hm, hp⟩
      refine ⟨_, _, exec_op' (i := .pset (pEnd k) (-((W * V : ℕ) : ℤ))) trivial x, hr, hm, ?_⟩
      intro L hL
      by_cases e : L = k
      · subst e; simp
      · simp only [opEff_pset]
        rw [Function.update_of_ne (by simpa using e)]; exact hp L (by omega))
    ⟨fun _ => 0, fun _ => 0, inp⟩ ⟨rfl, rfl, fun L hL => absurd hL (Nat.not_lt_zero _)⟩
  refine ⟨σ', τ, h, fun s => by rw [hr]; rfl, fun L hL => by rw [hp L hL]; simp [Env.init],
    fun L _ r hr' => by simp [Env.init] at hr', fun a _ => by rw [hm]⟩

theorem compile_correct' (W V : ℕ) (P : OS) (hW : 0 < W) (hwf : P.wf W V) :
    ∃ M : ℕ, ∀ (inp : ℤ → ℝ) (E' : Env) (c : ℕ), LExec inp P Env.init E' c →
      SmaleNinth.RAMDecidesInTime (mainProgram W V P) inp (M * (c + 1)) (decide (0 < E'.sc 0)) := by
  refine ⟨(prologue W V).len + ((cOS W V P).len + 10) + 1, fun inp E' c hex => ?_⟩
  obtain ⟨σ₁, τ₁, e₁, h₁⟩ := Comp.prologue_spec W V inp
  obtain ⟨σ₂, τ₂, e₂, h₂, hτ₂⟩ := cOS_spec hW hex hwf σ₁ h₁
  have hτ₁ : τ₁ ≤ (prologue W V).len := Exec.le_len e₁ (LF_seqs _ (fun s hs => by
    simp only [List.mem_map] at hs
    obtain ⟨j, -, rfl⟩ := hs; trivial))
  set s := seq (prologue W V) (cOS W V P) with hs
  have hrun := run_main s [RAMInstr.jle (rS 0) (s.len + 2), RAMInstr.accept, RAMInstr.reject]
    (Exec.seq e₁ e₂)
  have hmain : mainProgram W V P =
      s.compile 0 ++ [RAMInstr.jle (rS 0) (s.len + 2), RAMInstr.accept, RAMInstr.reject] := rfl
  have hlen := len_compile s 0
  have hj : (mainProgram W V P)[s.len]? = some (RAMInstr.jle (rS 0) (s.len + 2)) := by
    rw [hmain, List.getElem?_append_right (by omega)]; simp [hlen]
  have ha : (mainProgram W V P)[s.len + 1]? = some RAMInstr.accept := by
    rw [hmain, List.getElem?_append_right (by omega)]; simp [hlen]
  have hr : (mainProgram W V P)[s.len + 2]? = some RAMInstr.reject := by
    rw [hmain, List.getElem?_append_right (by omega)]; simp [hlen]
  refine ⟨τ₁ + τ₂ + 1, ?_, ?_⟩
  · have hl : s.len = (prologue W V).len + (cOS W V P).len := rfl
    have : ((prologue W V).len + ((cOS W V P).len + 10) + 1) * (c + 1) =
        ((prologue W V).len + 1) * (c + 1) + ((cOS W V P).len + 10) * c + ((cOS W V P).len + 10) := by
      ring
    have h2 : (prologue W V).len ≤ ((prologue W V).len + 1) * (c + 1) := by nlinarith
    omega
  · unfold RAMHaltedWith RAMRun
    rw [Function.iterate_succ_apply']
    rw [← hmain] at hrun
    have h0 : (⟨0, fun _ => 0, fun _ => 0, inp⟩ : RAMConfig) =
        St.cfg ⟨fun _ => 0, fun _ => 0, inp⟩ 0 := rfl
    rw [h0, hrun, step_jle hj, h₂.1 0]
    by_cases hc : 0 < E'.sc 0
    · rw [if_neg (not_le.2 hc)]; simpa [St.cfg, hc] using ha
    · rw [if_pos (not_lt.1 hc)]; simpa [St.cfg, hc] using hr

end MegiddoLP.LL


open MegiddoLP.LL in
theorem solution (W V : ℕ) (P : OS) (hW : 0 < W) (hwf : P.wf W V) :
    ∃ M : ℕ, ∀ (inp : ℤ → ℝ) (E' : Env) (c : ℕ), LExec inp P Env.init E' c →
      SmaleNinth.RAMDecidesInTime (mainProgram W V P) inp (M * (c + 1)) (decide (0 < E'.sc 0)) :=
  compile_correct' W V P hW hwf
