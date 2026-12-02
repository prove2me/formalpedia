-- Prove2me | solution 1 for LawlerCompress.TardyJobs.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @ohnesorgefelix
-- created : 2026-12-02T10:57:21.640506+00:00
-- url     : https://prove2.me/submissions/136bab2b-8fbf-4722-942c-2a7637f68fb6

import Definitions.hex_a0.hex_ff.Def_LawlerCompress_TardyJobs_Programs
import Definitions.hex_2e.hex_14.Def_LawlerCompress_TardyJobs_Backlinks
import Mathlib
import Definitions.hex_6c.hex_dc.Def_LawlerCompress_TardyJobs_Canonical
import Theorems.hex_76.hex_46.Thm_LawlerCompress_TardyJobs_lemma_2_1
import Theorems.hex_37.hex_a0.Thm_LawlerCompress_TardyJobs_lemma_2_3
import Theorems.hex_56.hex_a9.Thm_LawlerCompress_TardyJobs_lemma_3_1

section -- Solutions.WIP_LM32_Phases
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

/-- Phase 1 of `intervalBody`: registers, endpoint/permutation initialisation, dmax, header,
parent table. -/
def initPhase : List Stmt := [
  .set 1 (M (k 0)), .set 2 (M (k 1)),
  .set 3 (k 2 +' k 3 *' v 2), .set 4 (v 3 +' k 16),
  .set 5 (v 4 +' v 2), .set 6 (v 5 +' v 2),
  .set 7 (v 6 +' v 2), .set 8 (v 7 +' v 2 +' k 1),
  .set 9 (k 0), .set 10 (k 0),
  .while (v 10 <' v 2) (statements [
    .store (v 5 +' v 10) (v 10),
    .store (v 4 +' v 10) (jobField 0 (v 10)),
    .ite (v 9 <' jobField 1 (v 10)) (.set 9 (jobField 1 (v 10))) .skip,
    increment 10]),
  .store (v 3) (v 9), .store (v 3 +' k 1) (v 4),
  -- Parent[i]=floor(i/2), initialized without a division instruction.
  .set 10 (k 1), .set 11 (k 0), .set 12 (k 1),
  .while (v 10 ≤' v 2) (statements [
    .store (v 8 +' v 10) (v 11), increment 10,
    .ite (v 12 =' k 1) (statements [.set 12 (k 0), increment 11]) (.set 12 (k 1))])]

/-- Phase 2 of `intervalBody`: bottom-up stable merge sort of the permutation by p. -/
def sortPhase : List Stmt := [
  .set 10 (k 1),
  .while (v 10 <' v 2) (statements [
    .set 11 (k 0),
    .while (v 11 <' v 2) (statements [
      .set 12 (v 11 +' v 10),
      .ite (v 2 <' v 12) (.set 12 (v 2)) .skip,
      .set 13 (v 11 +' k 2 *' v 10),
      .ite (v 2 <' v 13) (.set 13 (v 2)) .skip,
      .set 14 (v 11), .set 15 (v 12), .set 16 (v 11),
      .while (v 16 <' v 13) (statements [
        .set 17 (k 0),
        .ite (v 14 <' v 12)
          (.ite (v 15 <' v 13)
            (.ite (jobField 0 (M (v 5 +' v 15)) <' jobField 0 (M (v 5 +' v 14)))
              .skip (.set 17 (k 1))) (.set 17 (k 1))) .skip,
        .ite (v 17 =' k 1)
          (statements [.store (v 6 +' v 16) (M (v 5 +' v 14)), increment 14])
          (statements [.store (v 6 +' v 16) (M (v 5 +' v 15)), increment 15]),
        increment 16]),
      .set 11 (v 13)]),
    .set 11 (k 0),
    .while (v 11 <' v 2) (statements [
      .store (v 5 +' v 11) (M (v 6 +' v 11)), increment 11]),
    .set 10 (k 2 *' v 10)])]

/-- Phase 3 of `intervalBody`: per processing-time block, reverse heap traversal. -/
def heapPhase : List Stmt := [
  .set 10 (k 0),
  .while (v 10 <' v 2) (statements [
    .set 11 (jobField 0 (M (v 5 +' v 10))),
    .set 12 (v 10 +' k 1), .set 13 (k 1),
    .while (v 13 =' k 1)
      (.ite (v 12 <' v 2)
        (.ite (jobField 0 (M (v 5 +' v 12)) =' v 11) (increment 12) (.set 13 (k 0)))
        (.set 13 (k 0))),
    .set 13 (k 0), .set 14 (k 0), .set 15 (k 0), -- size, quotient, remainder
    .set 16 (v 12),
    .while (v 10 <' v 16) (statements [
      .set 16 (v 16 -' k 1), .set 17 (M (v 5 +' v 16)),
      increment 13, increment 15,
      .ite (v 15 =' v 1) (statements [increment 14, .set 15 (k 0)]) .skip,
      .store (v 7 +' v 13) (v 17), .set 18 (v 13),
      .set 19 (k 1),
      .while (v 19 =' k 1)
        (.ite (k 1 <' v 18) (statements [
          .set 20 (M (v 8 +' v 18)),
          ifLower (M (v 7 +' v 18)) (M (v 7 +' v 20))
            (statements [.set 21 (M (v 7 +' v 20)),
              .store (v 7 +' v 20) (M (v 7 +' v 18)),
              .store (v 7 +' v 18) (v 21), .set 18 (v 20)])
            (.set 19 (k 0))]) (.set 19 (k 0))),
      .set 18 (v 14),
      .ite (k 0 <' v 15) (increment 18) .skip,
      .ite (v 9 <' v 18 *' v 11) (statements [
        .set 18 (M (v 7 +' k 1)),
        .store (v 4 +' v 18) (jobField 1 (v 17) +' k 1),
        .store (v 7 +' k 1) (M (v 7 +' v 13)),
        .set 13 (v 13 -' k 1),
        .ite (v 15 =' k 0)
          (statements [.set 14 (v 14 -' k 1), .set 15 (v 1 -' k 1)])
          (.set 15 (v 15 -' k 1)),
        .set 18 (k 1), .set 19 (k 1),
        .while (v 19 =' k 1) (statements [
          .set 20 (k 2 *' v 18),
          .ite (v 20 ≤' v 13) (statements [
            .ite (v 20 <' v 13)
              (ifLower (M (v 7 +' v 20 +' k 1)) (M (v 7 +' v 20)) (increment 20) .skip) .skip,
            ifLower (M (v 7 +' v 20)) (M (v 7 +' v 18))
              (statements [.set 21 (M (v 7 +' v 18)),
                .store (v 7 +' v 18) (M (v 7 +' v 20)),
                .store (v 7 +' v 20) (v 21), .set 18 (v 20)])
              (.set 19 (k 0))]) (.set 19 (k 0))])]) .skip]),
    .set 10 (v 12)]),
  .set 0 (v 4)]

theorem intervalBody_eq : intervalBody = statements (initPhase ++ sortPhase ++ heapPhase) := rfl

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Phases

section -- Solutions.WIP_LM32_Rules
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ends_mono {s : Stmt} {σ : State} {T T' : ℕ} {Q Q' : State → Prop}
    (h : Ends lim P d s σ T Q) (hT : T ≤ T') (hQ : ∀ σ', Q σ' → Q' σ') :
    Ends lim P d s σ T' Q' := by
  obtain ⟨σ', c, hE, hc, hq⟩ := h
  exact ⟨σ', c, hE, le_trans hc hT, hQ _ hq⟩

theorem ends_skip {σ : State} {T : ℕ} {Q : State → Prop} (h : Q σ) :
    Ends lim P d .skip σ T Q := ⟨σ, 0, Exec.skip, Nat.zero_le _, h⟩

theorem ends_skip_inv {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d .skip σ T Q) : Q σ := by
  obtain ⟨σ', c, hE, -, hq⟩ := h
  cases hE; exact hq

theorem ends_seq {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ : ℕ} {Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q := by
  obtain ⟨σ', c, hE, hc, σ'', c', hE', hc', hq⟩ := h
  exact ⟨σ'', c + c', Exec.seq hE hE', by omega, hq⟩

theorem ends_seq_inv {s₁ s₂ : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d (.seq s₁ s₂) σ T Q) :
    ∃ T₁ T₂, T₁ + T₂ ≤ T ∧ Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q := by
  obtain ⟨σ'', c, hE, hc, hq⟩ := h
  cases hE with
  | seq h1 h2 => exact ⟨_, _, hc, _, _, h1, le_rfl, _, _, h2, le_rfl, hq⟩

theorem ends_statements_append (L₁ L₂ : List Stmt) {σ : State} {T₁ T₂ : ℕ}
    {Q : State → Prop}
    (h : Ends lim P d (statements L₁) σ T₁ fun σ' => Ends lim P d (statements L₂) σ' T₂ Q) :
    Ends lim P d (statements (L₁ ++ L₂)) σ (T₁ + T₂) Q := by
  induction L₁ generalizing σ T₁ with
  | nil =>
    have := ends_skip_inv h
    simp only [List.nil_append]
    exact ends_mono this (by omega) (fun _ h => h)
  | cons a L ih =>
    simp only [statements, List.cons_append, List.foldr_cons] at h ⊢
    obtain ⟨Ta, TL, hle, h'⟩ := ends_seq_inv h
    have : Ends lim P d (.seq a (statements (L ++ L₂))) σ (Ta + (TL + T₂)) Q :=
      ends_seq (ends_mono h' le_rfl fun σ' h'' => ih h'')
    exact ends_mono this (by omega) (fun _ h => h)

theorem ends_set {σ : State} {T x : ℕ} {e : Expr} {Q : State → Prop} (hs : e.Safe lim σ)
    (hT : e.cost + 1 ≤ T) (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) :
    Ends lim P d (.set x e) σ T Q := ⟨_, _, Exec.set hs, hT, h⟩

theorem ends_store {σ : State} {T : ℕ} {a e : Expr} {Q : State → Prop} (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hA : lim.Addr (a.val σ)) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ T Q := ⟨_, _, Exec.store ha he hA, hT, h⟩

theorem ends_ite {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop}
    (hc : c.Safe lim σ) (T' : ℕ) (hT : c.cost + 1 + T' ≤ T)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q) :
    Ends lim P d (.ite c s₁ s₂) σ T Q := by
  by_cases hh : c.Holds σ
  · obtain ⟨σ', k, hE, hk, hq⟩ := h₁ hh
    exact ⟨σ', _, Exec.iteTrue hc hh hE, by omega, hq⟩
  · obtain ⟨σ', k, hE, hk, hq⟩ := h₂ hh
    exact ⟨σ', _, Exec.iteFalse hc hh hE, by omega, hq⟩

/-- Loop rule with a decreasing natural variant and a uniform per-round budget. -/
theorem ends_while {c : Cond} {s : Stmt} {Q : State → Prop} (Inv : ℕ → State → Prop) (b : ℕ)
    (hstep : ∀ r σ, Inv r σ → c.Safe lim σ ∧
      (c.Holds σ → 0 < r ∧ Ends lim P d s σ b (Inv (r - 1))) ∧ (¬ c.Holds σ → Q σ)) :
    ∀ r σ, Inv r σ → Ends lim P d (.while c s) σ (r * (c.cost + 1 + b) + c.cost + 1) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro σ hI
    obtain ⟨hs, ht, hf⟩ := hstep r σ hI
    by_cases hh : c.Holds σ
    · obtain ⟨hr, σ', k, hE, hk, hI'⟩ := ht hh
      obtain ⟨σ'', k', hE', hk', hq⟩ := ih (r - 1) (by omega) σ' hI'
      refine ⟨σ'', _, Exec.whileTrue hs hh hE hE', ?_, hq⟩
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hk'
      have : (r' + 1) * (c.cost + 1 + b) = r' * (c.cost + 1 + b) + (c.cost + 1 + b) := by ring
      omega
    · exact ⟨σ, _, Exec.whileFalse hs hh, by nlinarith, hf hh⟩

theorem ends_call {σ : State} {T p x : ℕ} {args : List Expr} {body : Stmt} {Q : State → Prop}
    (T' : ℕ) (ha : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body) (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T'
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T) : Ends lim P d (.call p args x) σ T Q := by
  obtain ⟨σ', k, hE, hk, hq⟩ := h
  exact ⟨_, _, Exec.call ha hp hd hE, by omega, hq⟩

theorem ends_seqThen {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ : ℕ} {R Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ R) (h' : ∀ σ', R σ' → Ends lim P d s₂ σ' T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q :=
  ends_seq (ends_mono h le_rfl h')

theorem ends_setThen {σ : State} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim σ)
    (h : Ends lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } T Q) :
    Ends lim P d (.seq (.set x e) s) σ (e.cost + 1 + T) Q :=
  ends_seq (ends_set hs le_rfl h)

theorem ends_storeThen {σ : State} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (h : Ends lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) } T Q) :
    Ends lim P d (.seq (.store a e) s) σ (a.cost + e.cost + 1 + T) Q :=
  ends_seq (ends_store ha he hA le_rfl h)

theorem ends_set' {σ : State} {x : ℕ} {e : Expr} {Q : State → Prop} (hs : e.Safe lim σ)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) :
    Ends lim P d (.set x e) σ (e.cost + 1) Q := ends_set hs le_rfl h

theorem ends_store' {σ : State} {a e : Expr} {Q : State → Prop} (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ (a.cost + e.cost + 1) Q := ends_store ha he hA le_rfl h

theorem ends_ite' {σ : State} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop} {T : ℕ}
    (hc : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T Q) :
    Ends lim P d (.ite c s₁ s₂) σ (c.cost + 1 + T) Q := ends_ite hc T le_rfl h₁ h₂

theorem statements_cons (a : Stmt) (L : List Stmt) :
    statements (a :: L) = .seq a (statements L) := rfl

theorem statements_nil : statements [] = .skip := rfl

theorem ends_setB {σ : State} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  ends_mono (ends_setThen hs h) (by omega) (fun _ h => h)

theorem ends_storeB {σ : State} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) σ T Q :=
  ends_mono (ends_storeThen ha he hA h) (by omega) (fun _ h => h)

theorem ends_seqB {s₁ s₂ : Stmt} {σ : State} {T : ℕ} (T₁ : ℕ) {R Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ R) (h' : ∀ σ', R σ' → Ends lim P d s₂ σ' (T - T₁) Q)
    (hT : T₁ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q :=
  ends_mono (ends_seqThen h h') (by omega) (fun _ h => h)

theorem ends_iteB {σ : State} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop} {T : ℕ}
    (hc : c.Safe lim σ) (hT : c.cost + 1 ≤ T)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ (T - (c.cost + 1)) Q) :
    Ends lim P d (.ite c s₁ s₂) σ T Q := ends_ite hc _ (by omega) h₁ h₂

theorem ends_storeV {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim ⟨loc, μ⟩) (he : e.Safe lim ⟨loc, μ⟩) (hA : lim.Addr (a.val ⟨loc, μ⟩))
    (hT : a.cost + e.cost + 1 ≤ T)
    (h : ∀ μ', μ' = Function.update μ (a.val ⟨loc, μ⟩).toNat (e.val ⟨loc, μ⟩) →
      Ends lim P d s ⟨loc, μ'⟩ (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) ⟨loc, μ⟩ T Q :=
  ends_storeB ha he hA hT (h _ rfl)

theorem ends_setV {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim ⟨loc, μ⟩) (hT : e.cost + 1 ≤ T)
    (h : ∀ loc', loc' = Function.update loc x (e.val ⟨loc, μ⟩) →
      Ends lim P d s ⟨loc', μ⟩ (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) ⟨loc, μ⟩ T Q :=
  ends_setB hs hT (h _ rfl)

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Rules

section -- Solutions.WIP_LM32_Encode
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

theorem flatMap3 {α : Type} (L : List α) (g : α → List ℕ) (hg : ∀ x, (g x).length = 3)
    (j f : ℕ) (hj : j < L.length) (hf : f < 3) :
    (L.flatMap g)[3 * j + f]? = (g L[j])[f]? := by
  induction L generalizing j with
  | nil => simp at hj
  | cons x L ih =>
    rw [List.flatMap_cons]
    rcases j with _ | j
    · rw [List.getElem?_append_left (by rw [hg]; omega)]; simp
    · rw [List.getElem?_append_right (by rw [hg]; omega), hg]
      simp only [List.length_cons] at hj
      rw [show 3 * (j + 1) + f - 3 = 3 * j + f by omega, ih j (by omega)]
      simp

theorem encode_eq {m : ℕ} (I : TardyJobs.Instance m) : encode I =
    (([m, I.n] ++ (List.finRange I.n).flatMap (fun j => [I.p j, I.d j, I.w j])).map
      (fun x : ℕ => (x : ℤ))) := by
  unfold encode
  simp [List.map_eq_flatMap]

theorem encode_length {m : ℕ} (I : TardyJobs.Instance m) : (encode I).length = header I := by
  rw [encode_eq]; simp [header, List.length_flatMap]; ring

theorem memOf_encode_0 {m : ℕ} (I : TardyJobs.Instance m) : memOf (encode I) 0 = m := by
  simp [memOf, encode_eq]

theorem memOf_encode_1 {m : ℕ} (I : TardyJobs.Instance m) : memOf (encode I) 1 = I.n := by
  simp [memOf, encode_eq]

theorem memOf_encode_job {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) (f : ℕ) (hf : f < 3) :
    memOf (encode I) (2 + 3 * j + f) = (([I.p j, I.d j, I.w j][f]?.getD 0 : ℕ) : ℤ) := by
  unfold memOf
  rw [encode_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
    show 2 + 3 * (j : ℕ) + f = 3 * j + f + 2 by omega,
    List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.add_sub_cancel]
  rw [flatMap3 _ _ (fun _ => rfl) j f (by simp) hf]
  simp only [List.getElem_finRange]
  rcases f with _ | _ | _ | f <;> simp

theorem memOf_encode_p {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) :
    memOf (encode I) (2 + 3 * j + 0) = I.p j := by
  rw [memOf_encode_job I j 0 (by omega)]; rfl

theorem memOf_encode_d {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) :
    memOf (encode I) (2 + 3 * j + 1) = I.d j := by
  rw [memOf_encode_job I j 1 (by omega)]; rfl

theorem memOf_encode_w {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) :
    memOf (encode I) (2 + 3 * j + 2) = I.w j := by
  rw [memOf_encode_job I j 2 (by omega)]; rfl

theorem dmax_ge {m : ℕ} (I : TardyJobs.Instance m) (j : Fin I.n) : I.d j ≤ dmax I :=
  Finset.le_sup (f := I.d) (Finset.mem_univ j)

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Encode

section -- Solutions.WIP_LM32_Init
set_option autoImplicit false

namespace LawlerCompress.LM32
open Light LawlerCompress.TardyJobs

/-- running maximum of due dates of jobs with index < i -/
def dPre {m : ℕ} (I : TardyJobs.Instance m) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin I.n => (j : ℕ) < i)).sup I.d

theorem dPre_zero {m : ℕ} (I : TardyJobs.Instance m) : dPre I 0 = 0 := by
  simp [dPre]

theorem dPre_succ {m : ℕ} (I : TardyJobs.Instance m) (i : ℕ) (hi : i < I.n) :
    dPre I (i + 1) = max (dPre I i) (I.d ⟨i, hi⟩) := by
  unfold dPre
  have : (Finset.univ.filter (fun j : Fin I.n => (j : ℕ) < i + 1)) =
      insert ⟨i, hi⟩ (Finset.univ.filter (fun j : Fin I.n => (j : ℕ) < i)) := by
    ext j; simp [Fin.ext_iff]; omega
  rw [this, Finset.sup_insert]
  exact max_comm _ _

theorem dPre_n {m : ℕ} (I : TardyJobs.Instance m) : dPre I I.n = dmax I := by
  unfold dPre dmax; congr 1; ext j; simp

section
variable {m : ℕ} (I : TardyJobs.Instance m)

/-- register file after the first ten assignments, with loop counter `i` and running max. -/
def Regs1 (loc : ℕ → ℤ) : Prop :=
  loc 1 = m ∧ loc 2 = I.n ∧ loc 3 = header I ∧ loc 4 = header I + 16 ∧
  loc 5 = header I + 16 + I.n ∧ loc 6 = header I + 16 + 2 * I.n ∧
  loc 7 = header I + 16 + 3 * I.n ∧ loc 8 = header I + 16 + 4 * I.n + 1

def Inv1 (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = I.n - i ∧ i ≤ I.n ∧ Regs1 I σ.loc ∧ σ.loc 10 = i ∧ σ.loc 9 = dPre I i ∧
    (∀ a < header I, σ.mem a = memOf (encode I) a) ∧
    (∀ j : Fin I.n, (j : ℕ) < i → σ.mem (header I + 16 + j) = I.p j ∧
      σ.mem (header I + 16 + I.n + j) = (j : ℕ))

end

theorem init_loop1 {m : ℕ} (I : TardyJobs.Instance m) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : header I + 16 + 5 * I.n + 2 ≤ lim.space) :
    ∀ r σ, Inv1 I r σ → Ends lim P d
      (.while (v 10 <' v 2) (statements [
        .store (v 5 +' v 10) (v 10),
        .store (v 4 +' v 10) (jobField 0 (v 10)),
        .ite (v 9 <' jobField 1 (v 10)) (.set 9 (jobField 1 (v 10))) .skip,
        increment 10]))
      σ (r * (3 + 1 + 50) + 3 + 1) (Inv1 I 0) := by
  have hh : header I = 2 + 3 * I.n := rfl
  apply ends_while (Inv1 I) 50
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l10, l9, hin, hA⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have hi' : i < I.n := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hsw : (lim.space : ℤ) ≥ 3 * I.n + 2 + 16 + 5 * I.n + 2 := by
      rw [hh] at hsp; omega
    simp only [statements_cons, statements_nil, increment, jobField]
    have hj := memOf_encode_p I ⟨i, hi'⟩
    have hjd := memOf_encode_d I ⟨i, hi'⟩
    simp only at hj hjd
    have hin0 := hin (2 + 3 * i + 0) (by rw [hh]; omega)
    have hin1 := hin (2 + 3 * i + 1) (by rw [hh]; omega)
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l5, l10, abs_le]; omega
    · simp
    · simp [l5, l10, Limits.Addr]; omega
    intro μ1 hμ1
    refine ends_storeV ?_ ?_ ?_ (by simp [jobField]) ?_
    · simp [l4, l10, abs_le]; omega
    · simp [jobField, l10, abs_le, Limits.Addr]; omega
    · simp [l4, l10, Limits.Addr]; omega
    intro μ2 hμ2
    have hμ2a : ∀ a, μ2 a = if a = header I + 16 + i then (I.p ⟨i, hi'⟩ : ℤ) else
        if a = header I + 16 + I.n + i then (i : ℤ) else μ a := by
      intro a
      simp only [hμ2, hμ1, Function.update_apply, Expr.val, Op.eval, l4, l5, l10, jobField]
      have e1 : (((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (i : ℤ) + ((0 : ℕ) : ℤ)).toNat = 2 + 3 * i + 0 := by
        omega
      rw [e1, hin0, hj]
      split_ifs <;> first | rfl | omega
    have hd1 : μ2 (2 + 3 * i + 1) = I.d ⟨i, hi'⟩ := by
      rw [hμ2a, if_neg (by omega), if_neg (by omega), hin1, hjd]
    have e2 : (((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (i : ℤ) + ((1 : ℕ) : ℤ)).toNat = 2 + 3 * i + 1 := by
      omega
    refine ends_seqB 20 (R := fun σ => σ.mem = μ2 ∧ σ.loc 9 = dPre I (i + 1) ∧
        ∀ x, x ≠ 9 → σ.loc x = loc x) ?_ ?_ (by simp [jobField])
    · refine ends_iteB ?_ (by simp [jobField]) ?_ ?_
      · simp [jobField, l10, abs_le, Limits.Addr]; omega
      · intro hc
        simp only [Cond.Holds, Expr.val, Op.eval, jobField, l9, l10, e2, hd1] at hc
        refine ends_set ?_ (by simp [jobField]) ?_
        · simp [jobField, l10, abs_le, Limits.Addr]; omega
        · refine ⟨rfl, ?_, ?_⟩
          · simp only [Function.update_self, Expr.val, Op.eval, jobField, l10, e2, hd1,
              dPre_succ I i hi']
            push_cast; omega
          · intro x hx; simp [Function.update_apply, hx]
      · intro hc
        simp only [Cond.Holds, Expr.val, Op.eval, jobField, l9, l10, e2, hd1] at hc
        refine ends_skip ⟨rfl, ?_, fun _ _ => rfl⟩
        simp only [l9, dPre_succ I i hi']
        push_cast; omega
    · rintro ⟨loc', μ'⟩ ⟨hm', l9', hl'⟩
      dsimp only at hm' l9' hl'
      subst hm'
      refine ends_setB ?_ (by simp) ?_
      · simp [hl' 10 (by omega), l10, abs_le]; omega
      refine ends_skip ⟨i + 1, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Regs1, Function.update_apply]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hl', l1, l2, l3, l4, l5, l6, l7, l8]
      · simp [hl' 10 (by omega), l10]
      · simp [l9']
      · intro a ha
        dsimp only
        rw [hμ2a, if_neg (by omega), if_neg (by omega), hin a ha]
      · intro j hj
        dsimp only
        rw [hμ2a, hμ2a]
        rcases Nat.lt_or_ge (j : ℕ) i with hji | hji
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hA j hji
        · have : j = ⟨i, hi'⟩ := Fin.ext (by simp; omega)
          subst this
          simp; omega
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have hi' : i = I.n := by push_cast at hc; omega
    subst hi'
    exact ⟨I.n, by omega, le_rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l10, l9, hin, hA⟩

end LawlerCompress.LM32

end -- Solutions.WIP_LM32_Init

section -- Solutions.WIP_LM32I_Loop2
set_option autoImplicit false

namespace LawlerCompress.LM32I
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- Invariant of the parent-table loop (counter `i` in register 10). -/
def Inv2 (n B : ℕ) (L0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i : ℕ, r = n + 1 - i ∧ 1 ≤ i ∧ i ≤ n + 1 ∧ σ.loc 10 = i ∧ σ.loc 11 = ((i / 2 : ℕ) : ℤ) ∧
    σ.loc 12 = ((i % 2 : ℕ) : ℤ) ∧ (∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → σ.loc x = L0 x) ∧
    (∀ a, a ≤ B → σ.mem a = μ0 a) ∧
    (∀ j, 1 ≤ j → j < i → σ.mem (B + j) = ((j / 2 : ℕ) : ℤ))

set_option maxHeartbeats 1000000 in
theorem init_loop2 (n B : ℕ) (L0 μ0 : ℕ → ℤ) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hsp : B + n + 1 ≤ lim.space)
    (hL2 : L0 2 = n) (hL8 : L0 8 = B) :
    ∀ r σ, Inv2 n B L0 μ0 r σ → Ends lim P d
      (.while (v 10 ≤' v 2) (statements [
        .store (v 8 +' v 10) (v 11), increment 10,
        .ite (v 12 =' k 1) (statements [.set 12 (k 0), increment 11]) (.set 12 (k 1))]))
      σ (r * (5 + 1 + 30) + 5 + 1) (Inv2 n B L0 μ0 0) := by
  apply ends_while (Inv2 n B L0 μ0) 30
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi1, hi, l10, l11, l12, hloc, hmem, hpar⟩
  dsimp only at *
  have l2 : loc 2 = n := by rw [hloc 2 (by omega) (by omega) (by omega), hL2]
  have l8 : loc 8 = B := by rw [hloc 8 (by omega) (by omega) (by omega), hL8]
  refine ⟨?_, ?_, ?_⟩
  · simp [l2, abs_le]; omega
  · intro hc
    simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, l10, l2] at hc
    have hi' : i ≤ n := by omega
    refine ⟨by omega, ?_⟩
    simp only [statements_cons, statements_nil, increment]
    refine ends_storeV ?_ ?_ ?_ (by simp) ?_
    · simp [l8, l10, abs_le]; omega
    · simp
    · simp [l8, l10, Limits.Addr]; omega
    intro μ1 hμ1
    have e1 : (Expr.val ⟨loc, μ⟩ (v 8 +' v 10)).toNat = B + i := by
      simp [l8, l10]; omega
    rw [e1] at hμ1
    refine ends_setV ?_ (by simp) ?_
    · simp [l10, abs_le]; omega
    intro loc1 hloc1
    have m10 : loc1 10 = i + 1 := by simp [hloc1, l10]
    have mo : ∀ x, x ≠ 10 → loc1 x = loc x := by
      intro x hx; simp [hloc1, Function.update_apply, hx]
    have m12 : loc1 12 = ((i % 2 : ℕ) : ℤ) := by rw [mo 12 (by omega), l12]
    have m11 : loc1 11 = ((i / 2 : ℕ) : ℤ) := by rw [mo 11 (by omega), l11]
    have hmem1 : ∀ a, a ≤ B → μ1 a = μ0 a := by
      intro a ha; rw [hμ1, Function.update_apply, if_neg (by omega), hmem a ha]
    have hpar1 : ∀ j, 1 ≤ j → j < i + 1 → μ1 (B + j) = ((j / 2 : ℕ) : ℤ) := by
      intro j hj1 hj
      rw [hμ1, Function.update_apply]
      by_cases hji : j = i
      · subst hji; simp [l11]
      · rw [if_neg (by omega), hpar j hj1 (by omega)]
    refine ends_seqB 20 (R := Inv2 n B L0 μ0 (n + 1 - i - 1)) ?_ ?_ (by simp)
    · refine ends_iteB (by simp; omega) (by simp) ?_ ?_
      · intro hc
        simp only [Cond.Holds, Expr.val, m12] at hc
        have hodd : i % 2 = 1 := by omega
        refine ends_setV (by simp; omega) (by simp) ?_
        intro loc2 hloc2
        refine ends_setV ?_ (by simp) ?_
        · simp [hloc2, Function.update_apply, m11, abs_le]; omega
        intro loc3 hloc3
        refine ends_skip ⟨i + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hmem1, hpar1⟩
        · simp [hloc3, hloc2, Function.update_apply, m10]
        · simp [hloc3, hloc2, Function.update_apply, m11]; omega
        · simp [hloc3, hloc2, Function.update_apply]; omega
        · intro x h1 h2 h3
          simp [hloc3, hloc2, Function.update_apply, h1, h2, h3, mo x h1, hloc x h1 h2 h3]
      · intro hc
        simp only [Cond.Holds, Expr.val, m12] at hc
        have heven : i % 2 = 0 := by omega
        refine ends_set (by simp; omega) (by simp) ?_
        refine ⟨i + 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, hmem1, hpar1⟩
        · simp [Function.update_apply, m10]
        · simp [Function.update_apply, m11]; omega
        · simp [Function.update_apply]; omega
        · intro x h1 h2 h3
          simp [Function.update_apply, h3, mo x h1, hloc x h1 h2 h3]
    · intro σ' h'
      exact ends_skip h'
  · intro hc
    simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, l10, l2] at hc
    have : i = n + 1 := by push_cast at hc; omega
    subst this
    exact ⟨n + 1, by omega, hi1, hi, l10, l11, l12, hloc, hmem, hpar⟩

end LawlerCompress.LM32I

end -- Solutions.WIP_LM32I_Loop2

section -- Solutions.WIP_LM32I_Spec
set_option autoImplicit false

namespace LawlerCompress.LM32I
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

set_option maxHeartbeats 1000000 in
/-- Child 1: the linear initialisation phase. -/
theorem init_spec : ∃ K : ℕ, ∀ (m : ℕ) (I : TardyJobs.Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (P : Program) (d : ℕ),
    (lim.space : ℤ) ≤ lim.word → ((wordBase I : ℤ) ^ 2) ≤ lim.word →
    header I + 16 + 5 * I.n + 2 ≤ lim.space →
    Ends lim P d (statements initPhase) ⟨frame [], memOf (encode I)⟩ (K * I.n) fun σ =>
      σ.loc 1 = m ∧ σ.loc 2 = I.n ∧ σ.loc 3 = header I ∧ σ.loc 4 = header I + 16 ∧
      σ.loc 5 = header I + 16 + I.n ∧ σ.loc 6 = header I + 16 + 2 * I.n ∧
      σ.loc 7 = header I + 16 + 3 * I.n ∧ σ.loc 8 = header I + 16 + 4 * I.n + 1 ∧
      σ.loc 9 = dmax I ∧
      (∀ a < header I, σ.mem a = memOf (encode I) a) ∧
      σ.mem (header I) = dmax I ∧ σ.mem (header I + 1) = header I + 16 ∧
      (∀ i : Fin I.n, σ.mem (header I + 16 + i) = I.p i ∧
        σ.mem (header I + 16 + I.n + i) = i) ∧
      (∀ i, 1 ≤ i → i ≤ I.n → σ.mem (header I + 16 + 4 * I.n + 1 + i) = (i / 2 : ℕ)) := by
  refine ⟨400, ?_⟩
  intro m I hn lim P d hw _ hsp
  have hh : header I = 2 + 3 * I.n := rfl
  have hsw : (lim.space : ℤ) ≥ 2 + 3 * I.n + 16 + 5 * I.n + 2 := by rw [hh] at hsp; omega
  have e0 := memOf_encode_0 I
  have e1 := memOf_encode_1 I
  simp only [initPhase, statements_cons]
  refine ends_setV (by simp [Limits.Addr]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [Limits.Addr]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp [e1, abs_le]; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_setV (by simp; omega) (by simp; omega) ?_; rintro _ rfl
  refine ends_seqB (I.n * (3 + 1 + 50) + 3 + 1) (R := Inv1 I 0)
    (init_loop1 I lim P d hw hsp I.n _ ?_) ?_ (by simp; omega)
  · refine ⟨0, by omega, by omega, ?_, ?_, ?_, fun a _ => rfl, fun j hj => absurd hj (by omega)⟩
    · simp only [Regs1, Function.update_apply]
      simp [e0, e1, hh]; push_cast; ring_nf; simp
    · simp
    · simp [dPre_zero]
  rintro ⟨loc, μ⟩ ⟨i, hi0, hi, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l10, l9, hin, hA⟩
  have hin' : i = I.n := by omega
  subst hin'
  rw [dPre_n] at l9
  dsimp only at *
  refine ends_storeV (by simp) (by simp) (by simp [l3, Limits.Addr]; omega) (by simp; omega) ?_
  intro μ1 hμ1
  refine ends_storeV (by simp [l3, abs_le]; omega) (by simp) (by simp [l3, Limits.Addr]; omega)
    (by simp; omega) ?_
  intro μ2 hμ2
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc1 hloc1
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc2 hloc2
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc3 hloc3
  have lo : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → loc3 x = loc x := by
    intro x h1 h2 h3; simp [hloc3, hloc2, hloc1, Function.update_apply, h1, h2, h3]
  have hB : 2 + 3 * I.n + 16 + 4 * I.n + 1 + I.n + 1 ≤ lim.space := by rw [hh] at hsp; omega
  refine ends_seqB (I.n * (5 + 1 + 30) + 5 + 1)
    (R := Inv2 I.n (2 + 3 * I.n + 16 + 4 * I.n + 1) loc3 μ2 0)
    (init_loop2 I.n (2 + 3 * I.n + 16 + 4 * I.n + 1) loc3 μ2 lim P d hw hB
      (by rw [lo 2 (by omega) (by omega) (by omega), l2])
      (by rw [lo 8 (by omega) (by omega) (by omega), l8, hh]; push_cast; ring)
      I.n _ ⟨1, by omega, le_rfl, by omega, ?_, ?_, ?_, fun x _ _ _ => rfl, fun a _ => rfl,
        fun j h1 h2 => absurd h2 (by omega)⟩) ?_ (by simp; omega)
  · simp [hloc3, hloc2, hloc1]
  · simp [hloc3, hloc2]
  · simp [hloc3]
  rintro ⟨loc', μ'⟩ ⟨j, hj0, hj1, hj, -, -, -, hloc', hmem', hpar'⟩
  have : j = I.n + 1 := by omega
  subst this
  dsimp only at *
  have L : ∀ x, x ≠ 10 → x ≠ 11 → x ≠ 12 → loc' x = loc x := fun x h1 h2 h3 => by
    rw [hloc' x h1 h2 h3, lo x h1 h2 h3]
  have hμ2a : ∀ a, μ2 a = if a = header I + 1 then ((header I + 16 : ℕ) : ℤ) else
      if a = header I then (dmax I : ℤ) else μ a := by
    intro a
    simp only [hμ2, hμ1, Function.update_apply, Expr.val, Op.eval, l3, l4, l9]
    have t1 : ((header I : ℤ) + ((1 : ℕ) : ℤ)).toNat = header I + 1 := by omega
    have t0 : ((header I : ℕ) : ℤ).toNat = header I := by omega
    simp only [t1, t0]
    split_ifs <;> first | rfl | (push_cast; ring) | omega
  refine ends_skip ?_
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [L 1 (by omega) (by omega) (by omega), l1]
  · rw [L 2 (by omega) (by omega) (by omega), l2]
  · rw [L 3 (by omega) (by omega) (by omega), l3]
  · rw [L 4 (by omega) (by omega) (by omega), l4]
  · rw [L 5 (by omega) (by omega) (by omega), l5]
  · rw [L 6 (by omega) (by omega) (by omega), l6]
  · rw [L 7 (by omega) (by omega) (by omega), l7]
  · rw [L 8 (by omega) (by omega) (by omega), l8]
  · rw [L 9 (by omega) (by omega) (by omega), l9]
  · intro a ha
    rw [hmem' a (by rw [hh] at ha; omega), hμ2a, if_neg (by omega), if_neg (by omega), hin a ha]
  · rw [hmem' _ (by rw [hh]; omega), hμ2a, if_neg (by omega), if_pos rfl]
  · rw [hmem' _ (by rw [hh]; omega), hμ2a, if_pos rfl]; push_cast; ring
  · intro j
    rw [hmem' _ (by rw [hh]; omega), hμ2a, if_neg (by omega), if_neg (by omega),
      hmem' _ (by rw [hh]; omega), hμ2a, if_neg (by omega), if_neg (by omega)]
    exact hA j j.2
  · intro j h1 h2
    have := hpar' j h1 (by omega)
    rw [hh]
    convert this using 2

end LawlerCompress.LM32I

end -- Solutions.WIP_LM32I_Spec

section -- Solutions.WIP_LM32S_Model
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs

/-- Lexicographic order on (key, index). -/
def R (kf : ℤ → ℤ) (x y : ℤ) : Prop := kf x < kf y ∨ (kf x = kf y ∧ x < y)

/-- The merge performed by the program: take from the right only if its key is strictly
smaller. -/
def mergeK (kf : ℤ → ℤ) : List ℤ → List ℤ → List ℤ
  | [], l2 => l2
  | a :: l1, [] => a :: l1
  | a :: l1, b :: l2 =>
    if kf b < kf a then b :: mergeK kf (a :: l1) l2 else a :: mergeK kf l1 (b :: l2)
termination_by l1 l2 => l1.length + l2.length

theorem mergeK_nil_right (kf : ℤ → ℤ) (l : List ℤ) : mergeK kf l [] = l := by
  cases l <;> simp [mergeK]

theorem mergeK_length (kf : ℤ → ℤ) : ∀ (l1 l2 : List ℤ),
    (mergeK kf l1 l2).length = l1.length + l2.length
  | [], l2 => by simp [mergeK]
  | a :: l1, [] => by simp [mergeK]
  | a :: l1, b :: l2 => by
    rw [mergeK]
    split_ifs
    · simp [mergeK_length kf (a :: l1) l2]; omega
    · simp [mergeK_length kf l1 (b :: l2)]; omega
termination_by l1 l2 => l1.length + l2.length

theorem mem_mergeK (kf : ℤ → ℤ) : ∀ (l1 l2 : List ℤ) (z : ℤ),
    z ∈ mergeK kf l1 l2 ↔ z ∈ l1 ∨ z ∈ l2
  | [], l2, z => by simp [mergeK]
  | a :: l1, [], z => by simp [mergeK]
  | a :: l1, b :: l2, z => by
    rw [mergeK]
    split_ifs
    · simp only [List.mem_cons, mem_mergeK kf (a :: l1) l2 z]; tauto
    · simp only [List.mem_cons, mem_mergeK kf l1 (b :: l2) z]; tauto
termination_by l1 l2 => l1.length + l2.length

theorem pairwise_mergeK (kf : ℤ → ℤ) : ∀ (l1 l2 : List ℤ),
    l1.Pairwise (R kf) → l2.Pairwise (R kf) → (∀ x ∈ l1, ∀ y ∈ l2, x < y) →
    (mergeK kf l1 l2).Pairwise (R kf)
  | [], l2, _, h2, _ => by simpa [mergeK] using h2
  | a :: l1, [], h1, _, _ => by simpa [mergeK] using h1
  | a :: l1, b :: l2, h1, h2, hx => by
    rw [mergeK]
    rw [List.pairwise_cons] at h1 h2
    split_ifs with hab
    · rw [List.pairwise_cons]
      refine ⟨?_, pairwise_mergeK kf (a :: l1) l2 (List.pairwise_cons.2 h1) h2.2
        (fun x hx1 y hy => hx x hx1 y (List.mem_cons_of_mem _ hy))⟩
      intro z hz
      rw [mem_mergeK] at hz
      rcases hz with hz | hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact Or.inl hab
        · have := h1.1 z hz
          unfold R at this ⊢; left; rcases this with h | ⟨h, -⟩ <;> omega
      · exact h2.1 z hz
    · rw [List.pairwise_cons]
      refine ⟨?_, pairwise_mergeK kf l1 (b :: l2) h1.2 (List.pairwise_cons.2 h2)
        (fun x hx1 y hy => hx x (List.mem_cons_of_mem _ hx1) y hy)⟩
      intro z hz
      rw [mem_mergeK] at hz
      have hab' : a < b := hx a (by simp) b (by simp)
      rcases hz with hz | hz
      · exact h1.1 z hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · unfold R; omega
        · have := h2.1 z hz
          unfold R at this ⊢; omega
termination_by l1 l2 => l1.length + l2.length

theorem mergeK_drop_left (kf : ℤ → ℤ) (l1 l2 : List ℤ) (i j : ℕ) (hi : i < l1.length)
    (hc : l2.length ≤ j ∨ ∀ (hj : j < l2.length), ¬ kf l2[j] < kf l1[i]) :
    mergeK kf (l1.drop i) (l2.drop j) = l1[i] :: mergeK kf (l1.drop (i + 1)) (l2.drop j) := by
  rw [List.drop_eq_getElem_cons hi]
  rcases Nat.lt_or_ge j l2.length with hj | hj
  · rw [List.drop_eq_getElem_cons hj, mergeK]
    have := hc.resolve_left (by omega) hj
    rw [if_neg this]
  · rw [List.drop_eq_nil_of_le hj, mergeK_nil_right, mergeK_nil_right]

theorem mergeK_drop_right (kf : ℤ → ℤ) (l1 l2 : List ℤ) (i j : ℕ) (hj : j < l2.length)
    (hc : l1.length ≤ i ∨ ∀ (hi : i < l1.length), kf l2[j] < kf l1[i]) :
    mergeK kf (l1.drop i) (l2.drop j) = l2[j] :: mergeK kf (l1.drop i) (l2.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj]
  rcases Nat.lt_or_ge i l1.length with hi | hi
  · rw [List.drop_eq_getElem_cons hi, mergeK]
    have := hc.resolve_left (by omega) hi
    rw [if_pos this]
  · rw [List.drop_eq_nil_of_le hi]; simp [mergeK]

theorem drop_cons_info {l r : List ℤ} {t : ℕ} {x : ℤ} (h : l.drop t = x :: r) :
    l.getD t 0 = x ∧ l.drop (t + 1) = r := by
  constructor
  · have := congrArg List.head? h
    rw [List.head?_drop] at this
    simp [List.getD_eq_getElem?_getD, this]
  · rw [← List.drop_drop, h]; simp

/-- A sorted block holding exactly the indices `[s, s+len)`. -/
def Blk (kf : ℤ → ℤ) (A : List ℤ) (s len : ℕ) : Prop :=
  A.length = len ∧ A.Pairwise (R kf) ∧ ∀ x ∈ A, (s : ℤ) ≤ x ∧ x < s + len

theorem blk_nil (kf : ℤ → ℤ) (s : ℕ) : Blk kf [] s 0 := by simp [Blk]

theorem merge_blk (kf : ℤ → ℤ) (A B : List ℤ) (s a b : ℕ) (hA : Blk kf A s a)
    (hB : Blk kf B (s + a) b) : Blk kf (mergeK kf A B) s (a + b) := by
  obtain ⟨hA1, hA2, hA3⟩ := hA
  obtain ⟨hB1, hB2, hB3⟩ := hB
  refine ⟨by rw [mergeK_length]; omega, pairwise_mergeK kf A B hA2 hB2 ?_, ?_⟩
  · intro x hx y hy
    have := hA3 x hx; have := hB3 y hy; push_cast at *; omega
  · intro z hz
    rw [mem_mergeK] at hz
    rcases hz with hz | hz
    · have := hA3 z hz; push_cast; omega
    · have := hB3 z hz; push_cast at *; omega

/-- The slice of memory `[base, base+len)` as a list. -/
def slice (μ : ℕ → ℤ) (base len : ℕ) : List ℤ := (List.range len).map (fun t => μ (base + t))

@[simp] theorem slice_length (μ : ℕ → ℤ) (base len : ℕ) : (slice μ base len).length = len := by
  simp [slice]

theorem slice_getElem (μ : ℕ → ℤ) (base len t : ℕ) (h : t < (slice μ base len).length) :
    (slice μ base len)[t] = μ (base + t) := by
  simp [slice]

theorem slice_congr (μ μ' : ℕ → ℤ) (base len : ℕ)
    (h : ∀ t < len, μ (base + t) = μ' (base + t)) : slice μ base len = slice μ' base len := by
  unfold slice
  apply List.map_congr_left
  intro t ht; exact h t (List.mem_range.1 ht)

theorem slice_eq (μ : ℕ → ℤ) (base len : ℕ) (l : List ℤ) (hl : l.length = len)
    (h : ∀ t < len, μ (base + t) = l.getD t 0) : slice μ base len = l := by
  apply List.ext_getElem (by simp [hl])
  intro t h1 h2
  rw [slice_getElem, h t (by simpa using h1)]
  simp [List.getD_eq_getElem?_getD, h2]

/-- Every width-`w` block of the array at `base` is sorted and holds its own index range. -/
def GoodW (kf : ℤ → ℤ) (μ : ℕ → ℤ) (base n w : ℕ) : Prop :=
  ∀ b, b * w < n → Blk kf (slice μ (base + b * w) (min w (n - b * w))) (b * w) (min w (n - b * w))

theorem goodW_one (kf : ℤ → ℤ) (μ : ℕ → ℤ) (base n : ℕ)
    (h : ∀ i < n, μ (base + i) = i) : GoodW kf μ base n 1 := by
  intro b hb
  have e : min 1 (n - b * 1) = 1 := by omega
  rw [e]
  have : slice μ (base + b * 1) 1 = [(b : ℤ)] := by
    simp [slice, List.range_one]; rw [h b (by omega)]
  rw [this]
  refine ⟨rfl, by simp, ?_⟩
  simp

/-- The block merged at block start `s` in a pass of width `w`. -/
theorem pass_blk (kf : ℤ → ℤ) (μ : ℕ → ℤ) (base n w s : ℕ) (hw : 1 ≤ w)
    (hG : GoodW kf μ base n w) (b : ℕ) (hs : s = b * (2 * w)) (hsn : s < n) :
    Blk kf (mergeK kf (slice μ (base + s) (min (s + w) n - s))
      (slice μ (base + min (s + w) n) (min (s + 2 * w) n - min (s + w) n)))
      s (min (s + 2 * w) n - s) := by
  have h1 := hG (2 * b) (by rw [hs] at hsn; nlinarith)
  have e1 : 2 * b * w = s := by rw [hs]; ring
  rw [e1] at h1
  have e2 : min w (n - s) = min (s + w) n - s := by omega
  rw [e2] at h1
  have e3 : min (s + 2 * w) n - s = (min (s + w) n - s) + (min (s + 2 * w) n - min (s + w) n) := by
    omega
  rw [e3]
  apply merge_blk kf _ _ s _ _ h1
  rcases Nat.lt_or_ge (s + w) n with h | h
  · have h2 := hG (2 * b + 1) (by rw [show (2 * b + 1) * w = s + w by rw [hs]; ring]; exact h)
    rw [show (2 * b + 1) * w = s + w by rw [hs]; ring] at h2
    have e4 : min (s + w) n = s + w := by omega
    rw [e4, show s + (s + w - s) = s + w by omega]
    rw [show min (s + 2 * w) n - (s + w) = min w (n - (s + w)) by omega]
    exact h2
  · have e4 : min (s + 2 * w) n - min (s + w) n = 0 := by omega
    rw [e4]
    simp [slice, Blk]

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Model

section -- Solutions.WIP_LM32S_Merge
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- The inner merge loop of `sortPhase`. -/
def mergeLoop : Stmt :=
  .while (v 16 <' v 13) (statements [
    .set 17 (k 0),
    .ite (v 14 <' v 12)
      (.ite (v 15 <' v 13)
        (.ite (jobField 0 (M (v 5 +' v 15)) <' jobField 0 (M (v 5 +' v 14)))
          .skip (.set 17 (k 1))) (.set 17 (k 1))) .skip,
    .ite (v 17 =' k 1)
      (statements [.store (v 6 +' v 16) (M (v 5 +' v 14)), increment 14])
      (statements [.store (v 6 +' v 16) (M (v 5 +' v 15)), increment 15]),
    increment 16])

/-- Invariant of the merge loop. -/
def MInv (kf : ℤ → ℤ) (S0 s mid e : ℕ) (loc0 μb : ℕ → ℤ) (L1 L2 : List ℤ) (r : ℕ)
    (σ : State) : Prop :=
  ∃ i j : ℕ, r = e - s - (i + j) ∧ i ≤ mid - s ∧ j ≤ e - mid ∧
    σ.loc 14 = ((s + i : ℕ) : ℤ) ∧ σ.loc 15 = ((mid + j : ℕ) : ℤ) ∧
    σ.loc 16 = ((s + i + j : ℕ) : ℤ) ∧
    (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → σ.loc x = loc0 x) ∧
    (∀ a, (a < S0 + s ∨ S0 + e ≤ a) → σ.mem a = μb a) ∧
    (∀ t < i + j, σ.mem (S0 + s + t) = (mergeK kf L1 L2).getD t 0) ∧
    (mergeK kf L1 L2).drop (i + j) = mergeK kf (L1.drop i) (L2.drop j)

theorem getD_slice (μ : ℕ → ℤ) (base len t : ℕ) (ht : t < len) :
    (slice μ base len).getD t 0 = μ (base + t) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using ht)]
  simp [slice_getElem]

theorem key_expr (lim : Limits) (σ : State) (rg : ℕ) (n P0 q : ℕ) (x : ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hK : 2 + 3 * n ≤ lim.space) (hq : P0 + q < lim.space)
    (l5 : σ.loc 5 = P0) (lr : σ.loc rg = ((q : ℕ) : ℤ)) (hx : σ.mem (P0 + q) = x)
    (h0 : 0 ≤ x) (h1 : x < n) :
    (jobField 0 (M (v 5 +' v rg))).Safe lim σ ∧
      (jobField 0 (M (v 5 +' v rg))).val σ = σ.mem (2 + 3 * x).toNat ∧
      (jobField 0 (M (v 5 +' v rg))).cost = 11 := by
  have a : ((P0 : ℤ) + (q : ℤ)).toNat = P0 + q := by omega
  simp [jobField, l5, lr, a, hx, Limits.Addr, abs_le]
  simp only [abs_of_nonneg h0]
  omega
set_option maxHeartbeats 1000000 in
theorem merge_loop (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 s mid e : ℕ) (loc0 μb : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0) (hsm : s ≤ mid) (hme : mid ≤ e) (hen : e ≤ n)
    (l5 : loc0 5 = P0) (l6 : loc0 6 = S0) (l12 : loc0 12 = mid) (l13 : loc0 13 = e)
    (hrng1 : ∀ x ∈ slice μb (P0 + s) (mid - s), 0 ≤ x ∧ x < n)
    (hrng2 : ∀ x ∈ slice μb (P0 + mid) (e - mid), 0 ≤ x ∧ x < n)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μb (2 + 3 * x).toNat = kf x) :
    ∀ r σ, MInv kf S0 s mid e loc0 μb (slice μb (P0 + s) (mid - s))
        (slice μb (P0 + mid) (e - mid)) r σ →
      Ends lim P d mergeLoop σ (r * (3 + 1 + 100) + 3 + 1)
        (MInv kf S0 s mid e loc0 μb (slice μb (P0 + s) (mid - s))
          (slice μb (P0 + mid) (e - mid)) 0) := by
  set L1 := slice μb (P0 + s) (mid - s) with hL1
  set L2 := slice μb (P0 + mid) (e - mid) with hL2
  have hlen1 : L1.length = mid - s := by simp [L1]
  have hlen2 : L2.length = e - mid := by simp [L2]
  apply ends_while _ 100
  rintro r ⟨loc, μ⟩ ⟨i, j, rfl, hi, hj, l14, l15, l16, hloc, hmem, hout, hdrop⟩
  dsimp only at *
  have L5 : loc 5 = P0 := by rw [hloc 5 (by omega) (by omega) (by omega) (by omega), l5]
  have L6 : loc 6 = S0 := by rw [hloc 6 (by omega) (by omega) (by omega) (by omega), l6]
  have L12 : loc 12 = mid := by rw [hloc 12 (by omega) (by omega) (by omega) (by omega), l12]
  have L13 : loc 13 = e := by rw [hloc 13 (by omega) (by omega) (by omega) (by omega), l13]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l16, L13] at hc
    have h1 : i = mid - s := by omega
    have h2 : j = e - mid := by omega
    exact ⟨i, j, by omega, hi, hj, l14, l15, l16, hloc, hmem, hout, hdrop⟩
  intro hc
  simp only [Cond.Holds, Expr.val, l16, L13] at hc
  have hc' : s + i + j < e := by exact_mod_cast hc
  refine ⟨by omega, ?_⟩
  -- memory facts: the perm buffer and the keys are untouched
  have hμP : ∀ a, a < S0 → μ a = μb a := fun a ha => hmem a (Or.inl (by omega))
  have hval1 : ∀ (hi' : i < mid - s), μ (P0 + s + i) = L1.getD i 0 := by
    intro hi'; rw [hμP _ (by omega), hL1, getD_slice _ _ _ _ hi']
  have hval2 : ∀ (hj' : j < e - mid), μ (P0 + mid + j) = L2.getD j 0 := by
    intro hj'; rw [hμP _ (by omega), hL2, getD_slice _ _ _ _ hj']
  have hmem1 : ∀ x ∈ L1, 0 ≤ x ∧ x < n := hrng1
  have hmem2 : ∀ x ∈ L2, 0 ≤ x ∧ x < n := hrng2
  have hg1 : ∀ (hi' : i < mid - s), 0 ≤ L1.getD i 0 ∧ L1.getD i 0 < n := by
    intro hi'; apply hmem1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have hg2 : ∀ (hj' : j < e - mid), 0 ≤ L2.getD j 0 ∧ L2.getD j 0 < n := by
    intro hj'; apply hmem2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  have hkey : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x := by
    intro x h0 h1
    rw [hμP _ (by omega)]; exact hkf x h0 h1
  -- the decision
  set TL : Prop := i < mid - s ∧ (j < e - mid → ¬ kf (L2.getD j 0) < kf (L1.getD i 0)) with hTL
  simp only [statements_cons, statements_nil, increment]
  refine ends_setV (by simp; omega) (by simp) ?_
  intro loc1 hloc1
  have m1 : ∀ x, x ≠ 17 → loc1 x = loc x := by
    intro x hx; simp [hloc1, Function.update_apply, hx]
  refine ends_seqB 40 (R := fun σ' => σ'.mem = μ ∧
      ∃ c : ℤ, σ'.loc = Function.update loc1 17 c ∧ (c = 1 ↔ TL)) ?_ ?_ (by simp)
  · refine ends_iteB (by simp) (by simp) ?_ ?_
    · intro h1
      simp only [Cond.Holds, Expr.val, m1 14 (by omega), m1 12 (by omega), l14, L12] at h1
      have hi' : i < mid - s := by omega
      refine ends_iteB (by simp) (by simp) ?_ ?_
      · intro h2
        simp only [Cond.Holds, Expr.val, m1 15 (by omega), m1 13 (by omega), l15, L13] at h2
        have hj' : j < e - mid := by omega
        obtain ⟨g1, g1'⟩ := hg1 hi'
        obtain ⟨g2, g2'⟩ := hg2 hj'
        obtain ⟨s1, v1, c1⟩ := key_expr lim ⟨loc1, μ⟩ 14 n P0 (s + i) (L1.getD i 0) hw
          (by omega) (by omega) (by rw [← L5]; exact m1 5 (by omega))
          (by rw [← l14]; exact m1 14 (by omega))
          (by show μ (P0 + (s + i)) = _; rw [← add_assoc]; exact hval1 hi') g1 g1'
        obtain ⟨s2, v2, c2⟩ := key_expr lim ⟨loc1, μ⟩ 15 n P0 (mid + j) (L2.getD j 0) hw
          (by omega) (by omega) (by rw [← L5]; exact m1 5 (by omega))
          (by rw [← l15]; exact m1 15 (by omega))
          (by show μ (P0 + (mid + j)) = _; rw [← add_assoc]; exact hval2 hj') g2 g2'
        refine ends_iteB ⟨s2, s1⟩ (by simp [jobField]) ?_ ?_
        · intro h3
          simp only [Cond.Holds, v1, v2] at h3
          rw [hkey _ g1 g1', hkey _ g2 g2'] at h3
          refine ends_skip ⟨rfl, 0, ?_, ?_⟩
          · rw [hloc1]; simp [Function.update_idem]
          · simp only [hTL]; constructor
            · intro h; omega
            · intro h; exact absurd h3 (h.2 hj')
        · intro h3
          simp only [Cond.Holds, v1, v2] at h3
          rw [hkey _ g1 g1', hkey _ g2 g2'] at h3
          refine ends_set (by simp; omega) (by simp [jobField]) ⟨rfl, 1, ?_, ?_⟩
          · simp
          · exact ⟨fun _ => ⟨hi', fun _ => h3⟩, fun _ => rfl⟩
      · intro h2
        simp only [Cond.Holds, Expr.val, m1 15 (by omega), m1 13 (by omega), l15, L13] at h2
        have hj' : ¬ j < e - mid := by omega
        refine ends_set (by simp; omega) (by simp) ⟨rfl, 1, ?_, ?_⟩
        · simp
        · exact ⟨fun _ => ⟨hi', fun h => absurd h hj'⟩, fun _ => rfl⟩
    · intro h1
      simp only [Cond.Holds, Expr.val, m1 14 (by omega), m1 12 (by omega), l14, L12] at h1
      have hi' : ¬ i < mid - s := by omega
      refine ends_skip ⟨rfl, 0, ?_, ?_⟩
      · rw [hloc1]; simp [Function.update_idem]
      · simp only [hTL]; constructor
        · intro h; omega
        · intro h; exact absurd h.1 hi'
  rintro ⟨loc2, μ2⟩ ⟨hμ2, c, hloc2, hcTL⟩
  dsimp only at hμ2 hloc2
  subst hμ2
  have m2 : ∀ x, x ≠ 17 → loc2 x = loc x := by
    intro x hx; rw [hloc2, Function.update_apply, if_neg hx, m1 x hx]
  have m17 : loc2 17 = c := by rw [hloc2]; simp
  -- the common finishing step: increment 16
  have fin : ∀ (i' j' : ℕ) (loc3 μ3 : ℕ → ℤ), i' + j' = i + j + 1 → i' ≤ mid - s →
      j' ≤ e - mid → loc3 14 = ((s + i' : ℕ) : ℤ) → loc3 15 = ((mid + j' : ℕ) : ℤ) →
      loc3 16 = ((s + i + j : ℕ) : ℤ) →
      (∀ x, x ≠ 14 → x ≠ 15 → x ≠ 16 → x ≠ 17 → loc3 x = loc0 x) →
      (∀ a, (a < S0 + s ∨ S0 + e ≤ a) → μ3 a = μb a) →
      (∀ t < i' + j', μ3 (S0 + s + t) = (mergeK kf L1 L2).getD t 0) →
      (mergeK kf L1 L2).drop (i' + j') = mergeK kf (L1.drop i') (L2.drop j') →
      Ends lim P d (.seq (.set 16 (v 16 +' k 1)) .skip) ⟨loc3, μ3⟩ 10
        (MInv kf S0 s mid e loc0 μb L1 L2 (e - s - (i + j) - 1)) := by
    intro i' j' loc3 μ3 hij hi3 hj3 k14 k15 k16 kloc kmem kout kdrop
    refine ends_setV ?_ (by simp) ?_
    · simp [k16, abs_le]; omega
    intro loc4 hloc4
    refine ends_skip ⟨i', j', by omega, hi3, hj3, ?_, ?_, ?_, ?_, kmem, kout, kdrop⟩
    · simp [hloc4, k14]
    · simp [hloc4, k15]
    · simp [hloc4, k16]; omega
    · intro x h1 h2 h3 h4; simp [hloc4, Function.update_apply, h3, kloc x h1 h2 h3 h4]
  have hS16 : ((S0 : ℤ) + ((s + i + j : ℕ) : ℤ)).toNat = S0 + s + i + j := by omega
  refine ends_seqB 30 (R := fun σ => Ends lim P d (.seq (.set 16 (v 16 +' k 1)) .skip) σ 10
      (MInv kf S0 s mid e loc0 μb L1 L2 (e - s - (i + j) - 1))) ?_
    (fun σ h => ends_mono h (by simp) (fun _ h => h)) (by simp)
  refine ends_iteB (by simp; omega) (by simp) ?_ ?_
  · intro h17
    simp only [Cond.Holds, Expr.val, m17] at h17
    have hT : TL := hcTL.1 (by exact_mod_cast h17)
    obtain ⟨hi', hcmp⟩ := hT
    have hstep := mergeK_drop_left kf L1 L2 i j (by omega) (by
      rcases Nat.lt_or_ge j L2.length with h | h
      · right; intro hj2
        have := hcmp (by omega)
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2,
          List.getElem?_eq_getElem (show i < L1.length by omega)] using this
      · left; exact h)
    rw [← hdrop] at hstep
    obtain ⟨hx, hdrop'⟩ := drop_cons_info hstep
    have a1 : ((P0 : ℤ) + ((s + i : ℕ) : ℤ)).toNat = P0 + s + i := by omega
    have hvi : L1[i]'(by omega) = L1.getD i 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < L1.length by omega)]
    refine ends_storeV ?_ (by simp [Limits.Addr, m2 5 (by omega), m2 14 (by omega), L5, l14, abs_le]; omega)
      ?_ (by simp) ?_
    · simp [m2 6 (by omega), m2 16 (by omega), L6, l16, abs_le]; omega
    · simp [Limits.Addr, m2 6 (by omega), m2 16 (by omega), L6, l16]; omega
    intro μ3 hμ3
    simp only [Expr.val, Op.eval, m2 6 (by omega), m2 16 (by omega), L6, l16, hS16,
      m2 5 (by omega), m2 14 (by omega), L5, l14, a1] at hμ3
    refine ends_setV ?_ (by simp) ?_
    · simp [m2 14 (by omega), l14, abs_le]; omega
    intro loc3 hloc3
    refine ends_skip (fin (i + 1) j loc3 μ3 (by omega) (by omega) hj ?_ ?_ ?_ ?_ ?_ ?_
      (by rw [show i + 1 + j = i + j + 1 by omega]; exact hdrop'))
    · simp [hloc3, m2 14 (by omega), l14]; omega
    · simp [hloc3, m2 15 (by omega), l15]
    · simp [hloc3, m2 16 (by omega), l16]
    · intro x h1 h2 h3 h4
      simp [hloc3, Function.update_apply, h1, m2 x h4, hloc x h1 h2 h3 h4]
    · intro a ha
      rw [hμ3, Function.update_apply, if_neg (by omega), hmem a ha]
    · intro t ht
      rw [hμ3, Function.update_apply]
      by_cases htt : t = i + j
      · subst htt
        rw [if_pos (by omega), hval1 hi', hx, hvi]
      · rw [if_neg (by omega), hout t (by omega)]
  · intro h17
    simp only [Cond.Holds, Expr.val, m17] at h17
    have hT : ¬ TL := fun h => h17 (by exact_mod_cast hcTL.2 h)
    have hj' : j < e - mid := by
      by_contra hh
      apply hT
      refine ⟨by omega, fun h => absurd h hh⟩
    have hstep := mergeK_drop_right kf L1 L2 i j (by omega) (by
      rcases Nat.lt_or_ge i L1.length with h | h
      · right; intro hi2
        by_contra hcon
        apply hT
        refine ⟨by omega, fun _ => ?_⟩
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2,
          List.getElem?_eq_getElem (show j < L2.length by omega)] using hcon
      · left; exact h)
    rw [← hdrop] at hstep
    obtain ⟨hx, hdrop'⟩ := drop_cons_info hstep
    have a2 : ((P0 : ℤ) + ((mid + j : ℕ) : ℤ)).toNat = P0 + mid + j := by omega
    have hvj : L2[j]'(by omega) = L2.getD j 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < L2.length by omega)]
    refine ends_storeV ?_ (by simp [Limits.Addr, m2 5 (by omega), m2 15 (by omega), L5, l15, abs_le]; omega)
      ?_ (by simp) ?_
    · simp [m2 6 (by omega), m2 16 (by omega), L6, l16, abs_le]; omega
    · simp [Limits.Addr, m2 6 (by omega), m2 16 (by omega), L6, l16]; omega
    intro μ3 hμ3
    simp only [Expr.val, Op.eval, m2 6 (by omega), m2 16 (by omega), L6, l16, hS16,
      m2 5 (by omega), m2 15 (by omega), L5, l15, a2] at hμ3
    refine ends_setV ?_ (by simp) ?_
    · simp [m2 15 (by omega), l15, abs_le]; omega
    intro loc3 hloc3
    refine ends_skip (fin i (j + 1) loc3 μ3 (by omega) hi (by omega) ?_ ?_ ?_ ?_ ?_ ?_ hdrop')
    · simp [hloc3, m2 14 (by omega), l14]
    · simp [hloc3, m2 15 (by omega), l15]; omega
    · simp [hloc3, m2 16 (by omega), l16]
    · intro x h1 h2 h3 h4
      simp [hloc3, Function.update_apply, h2, m2 x h4, hloc x h1 h2 h3 h4]
    · intro a ha
      rw [hμ3, Function.update_apply, if_neg (by omega), hmem a ha]
    · intro t ht
      rw [hμ3, Function.update_apply]
      by_cases htt : t = i + j
      · subst htt
        rw [if_pos (by omega), hval2 hj', hx, hvj]
      · rw [if_neg (by omega), hout t (by omega)]

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Merge

section -- Solutions.WIP_LM32S_Block
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- Loop rule with a potential: each round pays for itself out of the potential. -/
theorem ends_whileP {lim : Limits} {P : Program} {d : ℕ} {c : Cond} {s : Stmt}
    {Q : State → Prop} (Inv : ℕ → State → Prop)
    (hstep : ∀ r σ, Inv r σ → c.Safe lim σ ∧
      (c.Holds σ → ∃ B r', r' + B + c.cost + 1 ≤ r ∧ Ends lim P d s σ B (Inv r')) ∧
      (¬ c.Holds σ → Q σ)) :
    ∀ r σ, Inv r σ → Ends lim P d (.while c s) σ (r + c.cost + 1) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro σ hI
    obtain ⟨hs, ht, hf⟩ := hstep r σ hI
    by_cases hh : c.Holds σ
    · obtain ⟨B, r', hr, σ', k, hE, hk, hI'⟩ := ht hh
      obtain ⟨σ'', k', hE', hk', hq⟩ := ih r' (by omega) σ' hI'
      exact ⟨σ'', _, Exec.whileTrue hs hh hE hE', by omega, hq⟩
    · exact ⟨σ, _, Exec.whileFalse hs hh, by omega, hf hh⟩

/-- The loop over the blocks of one merge pass. -/
def blockLoop : Stmt :=
  .while (v 11 <' v 2) (statements [
      .set 12 (v 11 +' v 10),
      .ite (v 2 <' v 12) (.set 12 (v 2)) .skip,
      .set 13 (v 11 +' k 2 *' v 10),
      .ite (v 2 <' v 13) (.set 13 (v 2)) .skip,
      .set 14 (v 11), .set 15 (v 12), .set 16 (v 11),
      mergeLoop,
      .set 11 (v 13)])

/-- Invariant of the block loop. -/
def BInv (kf : ℤ → ℤ) (n S0 w : ℕ) (loc0 μp : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ b s : ℕ, s = min (b * (2 * w)) n ∧ r = (n - s) * 160 ∧ σ.loc 11 = (s : ℤ) ∧
    (∀ x, (x < 11 ∨ 17 < x) → σ.loc x = loc0 x) ∧
    (∀ a, (a < S0 ∨ S0 + n ≤ a) → σ.mem a = μp a) ∧
    ∀ b' < b, b' * (2 * w) < n →
      Blk kf (slice σ.mem (S0 + b' * (2 * w)) (min (2 * w) (n - b' * (2 * w))))
        (b' * (2 * w)) (min (2 * w) (n - b' * (2 * w)))

/-- Postcondition of the block loop. -/
def BPost (kf : ℤ → ℤ) (n S0 w : ℕ) (loc0 μp : ℕ → ℤ) (σ : State) : Prop :=
  (∀ x, (x < 11 ∨ 17 < x) → σ.loc x = loc0 x) ∧
    (∀ a, (a < S0 ∨ S0 + n ≤ a) → σ.mem a = μp a) ∧ GoodW kf σ.mem S0 n (2 * w)

set_option maxHeartbeats 1000000 in
theorem block_loop (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 w : ℕ) (loc0 μp : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0) (hw1 : 1 ≤ w) (hwn : w < n)
    (l2 : loc0 2 = n) (l5 : loc0 5 = P0) (l6 : loc0 6 = S0) (l10 : loc0 10 = w)
    (hG : GoodW kf μp P0 n w)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μp (2 + 3 * x).toNat = kf x) :
    ∀ r σ, BInv kf n S0 w loc0 μp r σ →
      Ends lim P d blockLoop σ (r + 3 + 1) (BPost kf n S0 w loc0 μp) := by
  apply ends_whileP
  rintro r ⟨loc, μ⟩ ⟨b, s, hs, rfl, l11, hloc, hmem, hblk⟩
  dsimp only at *
  have L2 : loc 2 = n := by rw [hloc 2 (by omega), l2]
  have L5 : loc 5 = P0 := by rw [hloc 5 (by omega), l5]
  have L6 : loc 6 = S0 := by rw [hloc 6 (by omega), l6]
  have L10 : loc 10 = w := by rw [hloc 10 (by omega), l10]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l11, L2, not_lt] at hc
    have hsn : s = n := by omega
    refine ⟨hloc, hmem, ?_⟩
    intro b' hb'
    refine hblk b' ?_ hb'
    by_contra hh
    have : b * (2 * w) ≤ b' * (2 * w) := Nat.mul_le_mul_right _ (by omega)
    omega
  intro hc
  simp only [Cond.Holds, Expr.val, l11, L2] at hc
  have hsn : s < n := by exact_mod_cast hc
  have hs' : s = b * (2 * w) := by omega
  set mid := min (s + w) n with hmid
  set e := min (s + 2 * w) n with he
  refine ⟨(e - s) * 160 - 4, (n - e) * 160, by simp; omega, ?_⟩
  simp only [statements_cons, statements_nil]
  have hW : (3 * n : ℤ) ≤ lim.word := by omega
  refine ends_setV (by simp [l11, L10, abs_le]; omega) (by simp; omega) ?_
  intro loc1 hloc1
  refine ends_seqB 10 (R := fun σ => σ.mem = μ ∧ σ.loc = Function.update loc1 12 (mid : ℤ))
    ?_ ?_ (by simp; omega)
  · refine ends_iteB (by simp) (by simp) ?_ ?_
    · intro h
      simp only [Cond.Holds, Expr.val, hloc1, Function.update_apply, L2, l11, L10] at h
      simp at h
      refine ends_set (by simp) (by simp) ⟨rfl, ?_⟩
      simp only [hloc1, Function.update_idem]
      congr 1
      simp [L2]; omega
    · intro h
      simp only [Cond.Holds, Expr.val, hloc1, Function.update_apply, L2, l11, L10] at h
      simp at h
      refine ends_skip ⟨rfl, ?_⟩
      simp only [hloc1, Function.update_idem]
      congr 1
      simp [l11, L10]; omega
  rintro ⟨loc2, μ2⟩ ⟨hμ2, hloc2⟩
  dsimp only at hμ2 hloc2
  subst μ2
  refine ends_setV (by simp [hloc2, hloc1, l11, L10, abs_le]; omega) (by simp; omega) ?_
  intro loc3 hloc3
  refine ends_seqB 10 (R := fun σ => σ.mem = μ ∧ σ.loc = Function.update loc3 13 (e : ℤ))
    ?_ ?_ (by simp; omega)
  · refine ends_iteB (by simp) (by simp) ?_ ?_
    · intro h
      simp only [Cond.Holds, Expr.val, hloc3, hloc2, hloc1, Function.update_apply, L2, l11,
        L10] at h
      simp at h
      refine ends_set (by simp) (by simp) ⟨rfl, ?_⟩
      simp only [hloc3, Function.update_idem]
      congr 1
      simp [hloc2, hloc1, L2]; omega
    · intro h
      simp only [Cond.Holds, Expr.val, hloc3, hloc2, hloc1, Function.update_apply, L2, l11,
        L10] at h
      simp at h
      refine ends_skip ⟨rfl, ?_⟩
      simp only [hloc3, Function.update_idem]
      congr 1
      simp [hloc2, hloc1, l11, L10]; omega
  rintro ⟨loc4, μ4⟩ ⟨hμ4, hloc4⟩
  dsimp only at hμ4 hloc4
  subst μ4
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc5 hloc5
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc6 hloc6
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc7 hloc7
  -- register facts before the merge loop
  have R : ∀ x, loc7 x = if x = 16 then (s : ℤ) else if x = 15 then (mid : ℤ) else
      if x = 14 then (s : ℤ) else if x = 13 then (e : ℤ) else if x = 12 then (mid : ℤ) else
      if x = 11 then (s : ℤ) else loc x := by
    intro x
    simp only [hloc7, hloc6, hloc5, hloc4, hloc3, hloc2, hloc1, Function.update_apply,
      Expr.val, l11]
    split_ifs <;> first | rfl | omega | (rename_i h; subst h; exact l11)
  -- the merge
  have hblkm := pass_blk kf μp P0 n w s hw1 hG b hs' hsn
  have hsl : ∀ len, ∀ base, P0 ≤ base → base + len ≤ P0 + n → slice μ base len = slice μp base len :=
    fun len base h1 h2 => slice_congr _ _ _ _ (fun t ht => hmem _ (Or.inl (by omega)))
  have hsm : s ≤ mid := by omega
  have hme : mid ≤ e := by omega
  have hen : e ≤ n := by omega
  rw [← hsl (mid - s) (P0 + s) (by omega) (by omega),
    ← hsl (e - mid) (P0 + mid) (by omega) (by omega)] at hblkm
  have hrng : ∀ x, (x ∈ slice μ (P0 + s) (mid - s) ∨ x ∈ slice μ (P0 + mid) (e - mid)) →
      0 ≤ x ∧ x < n := by
    intro x hx
    have := hblkm.2.2 x ((mem_mergeK _ _ _ _).2 hx)
    omega
  have hkf' : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x := by
    intro x h0 h1; rw [hmem _ (Or.inl (by omega))]; exact hkf x h0 h1
  have hm := merge_loop lim P d kf n P0 S0 s mid e loc7 μ hw hS hP hK hsm hme hen
    (by rw [R]; simp [L5]) (by rw [R]; simp [L6]) (by rw [R]; simp) (by rw [R]; simp)
    (fun x hx => hrng x (Or.inl hx)) (fun x hx => hrng x (Or.inr hx)) hkf'
    (e - s) ⟨loc7, μ⟩ ⟨0, 0, by omega, by omega, by omega, by show loc7 14 = _; rw [R]; simp,
      by show loc7 15 = _; rw [R]; simp, by show loc7 16 = _; rw [R]; simp, fun _ _ _ _ _ => rfl, fun _ _ => rfl, fun t ht => absurd ht (by omega),
      by simp⟩
  refine ends_seqB _ hm ?_ (by simp; omega)
  rintro ⟨loc8, μ8⟩ ⟨i, j, hij, hi, hj, -, -, -, hloc8, hmem8, hout8, -⟩
  dsimp only at hloc8 hmem8 hout8
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc9 hloc9
  subst loc9
  refine ends_skip ⟨b + 1, e, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · have : (b + 1) * (2 * w) = s + 2 * w := by rw [hs']; ring
    rw [this]
  · simp only [Expr.val, Function.update_apply, if_true]
    rw [hloc8 13 (by omega) (by omega) (by omega) (by omega), R]; simp
  · intro x hx
    simp only [Function.update_apply]
    rw [if_neg (by omega), hloc8 x (by omega) (by omega) (by omega) (by omega), R]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), hloc x hx]
  · intro a ha
    show μ8 a = μp a
    rw [hmem8 a (by omega), hmem a ha]
  · intro b' hb' hb'n
    show Blk kf (slice μ8 _ _) _ _
    have hmlen : (mergeK kf (slice μ (P0 + s) (mid - s)) (slice μ (P0 + mid) (e - mid))).length
        = e - s := by rw [mergeK_length]; simp; omega
    rcases Nat.lt_or_ge b' b with hlt | hge
    · have hb2 : b' * (2 * w) + 2 * w ≤ s := by
        have := Nat.mul_le_mul_right (2 * w) (show b' + 1 ≤ b by omega)
        rw [add_mul, one_mul] at this; omega
      rw [slice_congr μ8 μ _ _ (fun t ht => hmem8 _ (Or.inl (by omega)))]
      exact hblk b' hlt hb'n
    · have hbb : b' = b := by omega
      subst hbb
      rw [← hs']
      have e1 : min (2 * w) (n - s) = e - s := by omega
      rw [e1]
      rw [slice_eq μ8 (S0 + s) (e - s) _ hmlen (fun t ht => by
        rw [hout8 t (by omega)])]
      exact hblkm

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Block

section -- Solutions.WIP_LM32S_Pass
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- The copy-back loop of a merge pass. -/
def copyLoop : Stmt :=
  .while (v 11 <' v 2) (statements [
      .store (v 5 +' v 11) (M (v 6 +' v 11)), increment 11])

def CInv (n P0 S0 : ℕ) (loc0 μc : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i : ℕ, r = n - i ∧ i ≤ n ∧ σ.loc 11 = (i : ℤ) ∧ (∀ x, x ≠ 11 → σ.loc x = loc0 x) ∧
    (∀ a, (a < P0 ∨ P0 + i ≤ a) → σ.mem a = μc a) ∧
    (∀ t < i, σ.mem (P0 + t) = μc (S0 + t))

theorem copy_loop (lim : Limits) (P : Program) (d : ℕ) (n P0 S0 : ℕ) (loc0 μc : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (l2 : loc0 2 = n) (l5 : loc0 5 = P0) (l6 : loc0 6 = S0) :
    ∀ r σ, CInv n P0 S0 loc0 μc r σ →
      Ends lim P d copyLoop σ (r * (3 + 1 + 20) + 3 + 1) (CInv n P0 S0 loc0 μc 0) := by
  apply ends_while _ 20
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, l11, hloc, hmem, hcp⟩
  dsimp only at *
  have L2 : loc 2 = n := by rw [hloc 2 (by omega), l2]
  have L5 : loc 5 = P0 := by rw [hloc 5 (by omega), l5]
  have L6 : loc 6 = S0 := by rw [hloc 6 (by omega), l6]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l11, L2, not_lt] at hc
    have : i = n := by omega
    exact ⟨i, by omega, hi, l11, hloc, hmem, hcp⟩
  intro hc
  simp only [Cond.Holds, Expr.val, l11, L2] at hc
  have hin : i < n := by exact_mod_cast hc
  refine ⟨by omega, ?_⟩
  simp only [statements_cons, statements_nil, increment]
  have a1 : ((P0 : ℤ) + (i : ℤ)).toNat = P0 + i := by omega
  have a2 : ((S0 : ℤ) + (i : ℤ)).toNat = S0 + i := by omega
  refine ends_storeV (by simp [L5, l11, abs_le]; omega)
    (by simp [L6, l11, abs_le, Limits.Addr]; omega)
    (by simp [L5, l11, Limits.Addr]; omega) (by simp) ?_
  intro μ1 hμ1
  simp only [Expr.val, Op.eval, L5, L6, l11, a1, a2] at hμ1
  refine ends_setV (by simp [l11, abs_le]; omega) (by simp) ?_
  intro loc1 hloc1
  refine ends_skip ⟨i + 1, by omega, by omega, by simp [hloc1, l11], ?_, ?_, ?_⟩
  · intro x hx; simp [hloc1, Function.update_apply, hx, hloc x hx]
  · intro a ha
    dsimp only
    rw [hμ1, Function.update_apply, if_neg (by omega), hmem a (by omega)]
  · intro t ht
    dsimp only
    rw [hμ1, Function.update_apply]
    by_cases htt : t = i
    · subst htt; rw [if_pos rfl, hmem _ (Or.inr (by omega))]
    · rw [if_neg (by omega), hcp t (by omega)]

theorem slice_shift (μ μ' : ℕ → ℤ) (a b len : ℕ) (h : ∀ t < len, μ (a + t) = μ' (b + t)) :
    slice μ a len = slice μ' b len := by
  unfold slice
  apply List.map_congr_left
  intro t ht; exact h t (List.mem_range.1 ht)

/-- One merge pass of width `w`: the body of the outer loop. -/
def passBody : Stmt :=
  statements [.set 11 (k 0), blockLoop, .set 11 (k 0), copyLoop, .set 10 (k 2 *' v 10)]

theorem pass_body (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 w : ℕ) (loc μ : ℕ → ℤ)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0) (hw1 : 1 ≤ w) (hwn : w < n)
    (l2 : loc 2 = n) (l5 : loc 5 = P0) (l6 : loc 6 = S0) (l10 : loc 10 = w)
    (hG : GoodW kf μ P0 n w)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x) :
    Ends lim P d passBody ⟨loc, μ⟩ (n * 200 + 20) fun σ =>
      σ.loc 10 = ((2 * w : ℕ) : ℤ) ∧ (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
      (∀ a, (a < P0 ∨ S0 + n ≤ a) → σ.mem a = μ a) ∧ GoodW kf σ.mem P0 n (2 * w) := by
  unfold passBody
  simp only [statements_cons]
  refine ends_setV (by simp; omega) (by simp) ?_
  intro loc1 hloc1
  have m1 : ∀ x, x ≠ 11 → loc1 x = loc x := by
    intro x hx; simp [hloc1, Function.update_apply, hx]
  refine ends_seqB (n * 160 + 3 + 1) (R := BPost kf n S0 w loc1 μ)
    (block_loop lim P d kf n P0 S0 w loc1 μ hw hS hP hK hw1 hwn
      (by rw [m1 2 (by omega), l2]) (by rw [m1 5 (by omega), l5]) (by rw [m1 6 (by omega), l6])
      (by rw [m1 10 (by omega), l10]) hG hkf (n * 160) ⟨loc1, μ⟩
      ⟨0, 0, by simp, by simp, by simp [hloc1], fun _ _ => rfl, fun _ _ => rfl,
        fun b' hb' => absurd hb' (by omega)⟩) ?_ (by simp <;> omega)
  rintro ⟨loc2, μ2⟩ ⟨hloc2, hmem2, hG2⟩
  dsimp only at hloc2 hmem2 hG2
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc3 hloc3
  have m3 : ∀ x, x ≠ 11 → loc3 x = loc2 x := by
    intro x hx; simp [hloc3, Function.update_apply, hx]
  refine ends_seqB (n * (3 + 1 + 20) + 3 + 1) (R := CInv n P0 S0 loc3 μ2 0)
    (copy_loop lim P d n P0 S0 loc3 μ2 hw hS hP
      (by rw [m3 2 (by omega), hloc2 2 (by omega), m1 2 (by omega), l2])
      (by rw [m3 5 (by omega), hloc2 5 (by omega), m1 5 (by omega), l5])
      (by rw [m3 6 (by omega), hloc2 6 (by omega), m1 6 (by omega), l6]) n ⟨loc3, μ2⟩
      ⟨0, by simp, by omega, by simp [hloc3], fun _ _ => rfl, fun _ _ => rfl,
        fun t ht => absurd ht (by omega)⟩) ?_ (by simp; omega)
  rintro ⟨loc4, μ4⟩ ⟨i, hi, hi2, -, hloc4, hmem4, hcp4⟩
  dsimp only at hloc4 hmem4 hcp4
  have hin : i = n := by omega
  subst hin
  have L10 : loc4 10 = w := by
    rw [hloc4 10 (by omega), m3 10 (by omega), hloc2 10 (by omega), m1 10 (by omega), l10]
  refine ends_setV (by simp [L10, abs_le]; omega) (by simp; omega) ?_
  intro loc5 hloc5
  refine ends_skip ⟨by simp [hloc5, L10], ?_, ?_, ?_⟩
  · intro x hx
    simp only [hloc5, Function.update_apply]
    rw [if_neg (by omega), hloc4 x (by omega), m3 x (by omega), hloc2 x (by omega),
      m1 x (by omega)]
  · intro a ha
    show μ4 a = μ a
    rcases ha with ha | ha
    · rw [hmem4 a (Or.inl ha), hmem2 a (Or.inl (by omega))]
    · rw [hmem4 a (Or.inr (by omega)), hmem2 a (Or.inr ha)]
  · intro b hb
    show Blk kf (slice μ4 _ _) _ _
    rw [slice_shift μ4 μ2 (P0 + b * (2 * w)) (S0 + b * (2 * w)) _ (fun t ht => by
      have := hcp4 (b * (2 * w) + t) (by omega)
      rw [← add_assoc, ← add_assoc] at this; exact this)]
    exact hG2 b hb

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Pass

section -- Solutions.WIP_LM32S_Spec
set_option autoImplicit false

namespace LawlerCompress.LM32S
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

theorem sortPhase_eq : sortPhase = [.set 10 (k 1), .while (v 10 <' v 2) passBody] := rfl

/-- Invariant of the outer (width-doubling) loop. -/
def OInv (kf : ℤ → ℤ) (n P0 S0 : ℕ) (loc μ : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ q : ℕ, q ≤ Nat.clog 2 n ∧ r = Nat.clog 2 n - q ∧ σ.loc 10 = ((2 ^ q : ℕ) : ℤ) ∧
    (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
    (∀ a, (a < P0 ∨ S0 + n ≤ a) → σ.mem a = μ a) ∧ GoodW kf σ.mem P0 n (2 ^ q)

/-- Final state of the outer loop. -/
def OPost (kf : ℤ → ℤ) (n P0 S0 : ℕ) (loc μ : ℕ → ℤ) (σ : State) : Prop :=
  (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
    (∀ a, (a < P0 ∨ S0 + n ≤ a) → σ.mem a = μ a) ∧
    Blk kf (slice σ.mem P0 n) 0 n

theorem outer_loop (lim : Limits) (P : Program) (d : ℕ) (kf : ℤ → ℤ)
    (n P0 S0 : ℕ) (loc μ : ℕ → ℤ) (hn : 1 ≤ n)
    (hw : (lim.space : ℤ) ≤ lim.word) (hS : S0 + n ≤ lim.space) (hP : P0 + n ≤ S0)
    (hK : 2 + 3 * n ≤ P0)
    (l2 : loc 2 = n) (l5 : loc 5 = P0) (l6 : loc 6 = S0)
    (hkf : ∀ x : ℤ, 0 ≤ x → x < n → μ (2 + 3 * x).toNat = kf x) :
    ∀ r σ, OInv kf n P0 S0 loc μ r σ →
      Ends lim P d (.while (v 10 <' v 2) passBody) σ
        (r * (3 + 1 + (n * 200 + 20)) + 3 + 1) (OPost kf n P0 S0 loc μ) := by
  apply ends_while _ (n * 200 + 20)
  rintro r ⟨loc1, μ1⟩ ⟨q, hq, rfl, l10, hloc, hmem, hG⟩
  dsimp only at *
  have L2 : loc1 2 = n := by rw [hloc 2 (by omega), l2]
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, L2, not_lt] at hc
    have hc' : n ≤ 2 ^ q := by exact_mod_cast hc
    refine ⟨hloc, hmem, ?_⟩
    have := hG 0 (by omega)
    simp only [zero_mul, add_zero, Nat.sub_zero] at this
    rwa [min_eq_right hc'] at this
  intro hc
  simp only [Cond.Holds, Expr.val, l10, L2] at hc
  have hc' : 2 ^ q < n := by exact_mod_cast hc
  have hqc : q < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by norm_num)).2 hc'
  refine ⟨by omega, ?_⟩
  have hp := pass_body lim P d kf n P0 S0 (2 ^ q) loc1 μ1 hw hS hP hK
    (Nat.one_le_two_pow) hc' L2 (by rw [hloc 5 (by omega), l5]) (by rw [hloc 6 (by omega), l6])
    l10 hG (fun x h0 h1 => by rw [hmem _ (Or.inl (by omega))]; exact hkf x h0 h1)
  refine ends_mono hp le_rfl ?_
  rintro σ ⟨h10, hl, hm, hG'⟩
  refine ⟨q + 1, by omega, by omega, by rw [h10, pow_succ]; push_cast; ring, ?_, ?_, ?_⟩
  · intro x hx; rw [hl x hx, hloc x hx]
  · intro a ha; rw [hm a ha, hmem a ha]
  · rw [pow_succ, mul_comm]; exact hG'

theorem time_bound (n c : ℕ) (hn : 1 ≤ n) :
    6 + 1 + (c * (3 + 1 + (n * 200 + 20)) + 3 + 1) ≤ 300 * n * (c + 1) := by
  nlinarith

/-- Child 2: the bottom-up stable merge sort phase. -/
theorem sort_spec : ∃ K : ℕ, ∀ (m : ℕ) (I : TardyJobs.Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (P : Program) (d : ℕ),
    (lim.space : ℤ) ≤ lim.word → ((wordBase I : ℤ) ^ 2) ≤ lim.word →
    header I + 16 + 5 * I.n + 2 ≤ lim.space →
    ∀ (loc μ : ℕ → ℤ), loc 2 = I.n → loc 5 = header I + 16 + I.n →
      loc 6 = header I + 16 + 2 * I.n →
      (∀ a < header I, μ a = memOf (encode I) a) →
      (∀ i < I.n, μ (header I + 16 + I.n + i) = i) →
    Ends lim P d (statements sortPhase) ⟨loc, μ⟩ (K * I.n * (Nat.clog 2 I.n + 1)) fun σ =>
      (∀ x, (x < 10 ∨ 17 < x) → σ.loc x = loc x) ∧
      (∀ a, (a < header I + 16 + I.n ∨ header I + 16 + 3 * I.n ≤ a) → σ.mem a = μ a) ∧
      ∃ π : List (Fin I.n), π.length = I.n ∧ π.Nodup ∧
        π.Pairwise (fun i j => I.p i < I.p j ∨ (I.p i = I.p j ∧ i < j)) ∧
        ∀ i (hi : i < π.length), σ.mem (header I + 16 + I.n + i) = (π[i] : ℕ) := by
  refine ⟨300, ?_⟩
  intro m I hn lim P d hw _ hsp loc μ l2 l5 l6 hin hperm
  have hh : header I = 2 + 3 * I.n := rfl
  set kf : ℤ → ℤ := fun x => μ (2 + 3 * x).toNat with hkf
  have l5' : loc 5 = ((header I + 16 + I.n : ℕ) : ℤ) := by rw [l5]; push_cast; ring
  have l6' : loc 6 = ((header I + 16 + 2 * I.n : ℕ) : ℤ) := by rw [l6]; push_cast; ring
  rw [sortPhase_eq, statements_cons, statements_cons, statements_nil]
  refine ends_setV (by simp; omega) (by simp; nlinarith [Nat.zero_le (Nat.clog 2 I.n)]) ?_
  intro loc1 hloc1
  have m1 : ∀ x, x ≠ 10 → loc1 x = loc x := by
    intro x hx; simp [hloc1, hx]
  have hO := outer_loop lim P d kf I.n (header I + 16 + I.n) (header I + 16 + 2 * I.n) loc1 μ hn hw
    (by omega) (by omega) (by omega) (by rw [m1 2 (by omega), l2])
    (by rw [m1 5 (by omega), l5']) (by rw [m1 6 (by omega), l6']) (fun x _ _ => rfl)
    (Nat.clog 2 I.n) ⟨loc1, μ⟩
    ⟨0, by omega, by omega, by simp [hloc1], fun _ _ => rfl, fun _ _ => rfl,
      goodW_one kf μ _ I.n (fun i hi => hperm i hi)⟩
  refine ends_seqB _ hO ?_ (by
    have hT : Nat.clog 2 I.n * (4 + (I.n * 200 + 20)) + 6 ≤ 300 * I.n * (Nat.clog 2 I.n + 1) := by
      nlinarith [Nat.zero_le (Nat.clog 2 I.n)]
    simp; omega)
  rintro ⟨loc2, μ2⟩ ⟨hl2, hm2, hB⟩
  dsimp only at hl2 hm2 hB
  refine ends_skip ⟨?_, ?_, ?_⟩
  · intro x hx; show loc2 x = loc x; rw [hl2 x hx, m1 x (by omega)]
  · intro a ha; show μ2 a = μ a; exact hm2 a (by omega)
  -- build the permutation
  obtain ⟨hBl, hBp, hBr⟩ := hB
  set L := slice μ2 (header I + 16 + I.n) I.n with hL
  have hn0 : 0 < I.n := by omega
  let toFin : ℤ → Fin I.n := fun x => if h : x.toNat < I.n then ⟨x.toNat, h⟩ else ⟨0, hn0⟩
  have htoFin : ∀ x : ℤ, 0 ≤ x → x < I.n → ((toFin x : ℕ) : ℤ) = x := by
    intro x h0 h1
    simp only [toFin, dif_pos (show x.toNat < I.n by omega)]
    omega
  have hkp : ∀ x : ℤ, 0 ≤ x → x < I.n → kf x = (I.p (toFin x) : ℤ) := by
    intro x h0 h1
    have e : (2 + 3 * x).toNat = 2 + 3 * (toFin x : ℕ) + 0 := by
      have := htoFin x h0 h1; omega
    simp only [hkf, e]
    rw [hin _ (by rw [hh]; omega), memOf_encode_p]
  refine ⟨L.map toFin, by simp [hBl], ?_, ?_, ?_⟩
  · have hpw : (L.map toFin).Pairwise (fun i j => i ≠ j) := by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ hBp
      intro x y hx hy hxy heq
      have hx' := hBr x hx
      have hy' := hBr y hy
      have := congrArg (fun f : Fin I.n => ((f : ℕ) : ℤ)) heq
      rw [htoFin x (by omega) (by omega), htoFin y (by omega) (by omega)] at this
      subst this
      unfold R at hxy; omega
    exact hpw
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ hBp
    intro x y hx hy hxy
    have hx' := hBr x hx
    have hy' := hBr y hy
    unfold R at hxy
    rw [hkp x (by omega) (by omega), hkp y (by omega) (by omega)] at hxy
    rcases hxy with h | ⟨h1, h2⟩
    · left; exact_mod_cast h
    · right
      refine ⟨by exact_mod_cast h1, ?_⟩
      rw [Fin.lt_def]
      have := htoFin x (by omega) (by omega)
      have := htoFin y (by omega) (by omega)
      omega
  · intro i hi
    simp only [List.getElem_map]
    have hi' : i < I.n := by simpa [hBl] using hi
    have hmem : L[i]'(by simpa using hi) ∈ L := List.getElem_mem _
    have hr := hBr _ hmem
    rw [htoFin _ (by omega) (by omega)]
    exact (slice_getElem _ _ _ _ _).symm

end LawlerCompress.LM32S

end -- Solutions.WIP_LM32S_Spec

section -- Solutions.WIP_LM32H_Heap
set_option autoImplicit false

namespace LawlerCompress.LM32H

/-! Pure facts about 1-based binary min-heaps with parent `i / 2`. -/

/-- Heap order on positions `1..sz`. -/
def IsHeap (g : ℕ → ℕ) (sz : ℕ) : Prop := ∀ i, 2 ≤ i → i ≤ sz → g (i / 2) ≤ g i

/-- Exchange the values at positions `x` and `y`. -/
def swapF {α : Type} (g : ℕ → α) (x y : ℕ) : ℕ → α :=
  fun i => if i = x then g y else if i = y then g x else g i

theorem swapF_comp {α β : Type} (f : α → β) (g : ℕ → α) (x y : ℕ) :
    (fun i => f (swapF g x y i)) = swapF (fun i => f (g i)) x y := by
  funext i; unfold swapF; split_ifs <;> rfl

theorem isHeap_root (g : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz) :
    ∀ i, 1 ≤ i → i ≤ sz → g 1 ≤ g i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro h1 h2
    rcases Nat.lt_or_ge i 2 with hi | hi
    · have : i = 1 := by omega
      subst this; exact le_rfl
    · exact le_trans (ih (i / 2) (by omega) (by omega) (by omega)) (h i hi h2)

theorem isHeap_mono (g : ℕ → ℕ) (sz sz' : ℕ) (h : IsHeap g sz) (hs : sz' ≤ sz) : IsHeap g sz' :=
  fun i h1 h2 => h i h1 (by omega)

theorem isHeap_congr (g g' : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz)
    (he : ∀ i, 1 ≤ i → i ≤ sz → g' i = g i) : IsHeap g' sz := by
  intro i h1 h2
  rw [he i (by omega) h2, he (i / 2) (by omega) (by omega)]
  exact h i h1 h2

/-! ### Sift-up -/

def UpInv (g : ℕ → ℕ) (sz x : ℕ) : Prop :=
  1 ≤ x ∧ x ≤ sz ∧ (∀ i, 2 ≤ i → i ≤ sz → i ≠ x → g (i / 2) ≤ g i) ∧
  (∀ i, 2 ≤ i → i ≤ sz → i / 2 = x → 2 ≤ x → g (x / 2) ≤ g i)

theorem upInv_start (g : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz) : UpInv g (sz + 1) (sz + 1) := by
  refine ⟨by omega, le_rfl, ?_, ?_⟩
  · intro i h1 h2 h3; exact h i h1 (by omega)
  · intro i h1 h2 h3; omega

theorem upInv_step (g : ℕ → ℕ) (sz x : ℕ) (h : UpInv g sz x) (hx : 2 ≤ x)
    (hlt : g x < g (x / 2)) : UpInv (swapF g x (x / 2)) sz (x / 2) := by
  obtain ⟨h1, h2, hA, hB⟩ := h
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro i hi1 hi2 hi3
    unfold swapF
    by_cases hix : i = x
    · subst hix
      rw [if_neg (by omega), if_pos rfl, if_pos rfl]; omega
    · rw [if_neg hix, if_neg hi3]
      by_cases hcx : i / 2 = x
      · rw [if_pos hcx]; exact hB i hi1 hi2 hcx hx
      · rw [if_neg hcx]
        by_cases hcy : i / 2 = x / 2
        · rw [if_pos hcy]
          have := hA i hi1 hi2 hix
          rw [hcy] at this; omega
        · rw [if_neg hcy]; exact hA i hi1 hi2 hix
  · intro i hi1 hi2 hi3 hy
    unfold swapF
    rw [if_neg (by omega), if_neg (by omega)]
    have hyy := hA (x / 2) hy (by omega) (by omega)
    by_cases hix : i = x
    · subst hix; rw [if_pos rfl]; exact hyy
    · rw [if_neg hix, if_neg (by omega)]
      have := hA i hi1 hi2 hix
      rw [hi3] at this; omega

theorem upInv_end (g : ℕ → ℕ) (sz x : ℕ) (h : UpInv g sz x)
    (he : x = 1 ∨ g (x / 2) ≤ g x) : IsHeap g sz := by
  obtain ⟨h1, h2, hA, hB⟩ := h
  intro i hi1 hi2
  by_cases hix : i = x
  · subst hix; rcases he with he | he
    · omega
    · exact he
  · exact hA i hi1 hi2 hix

/-! ### Sift-down -/

def DownInv (g : ℕ → ℕ) (sz x : ℕ) : Prop :=
  1 ≤ x ∧ (∀ i, 2 ≤ i → i ≤ sz → i / 2 ≠ x → g (i / 2) ≤ g i) ∧
  (∀ i, 2 ≤ i → i ≤ sz → i / 2 = x → 2 ≤ x → g (x / 2) ≤ g i)

theorem downInv_start (g g' : ℕ → ℕ) (sz : ℕ) (h : IsHeap g sz)
    (he : ∀ i, 2 ≤ i → g' i = g i) : DownInv g' sz 1 := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro i hi1 hi2 hi3
    rw [he i hi1, he (i / 2) (by omega)]; exact h i hi1 hi2
  · intro i _ _ _ h; omega

/-- The child chosen by the program: the right one if it is strictly lower. -/
theorem minChild (g : ℕ → ℕ) (sz x : ℕ) (hx : 2 * x ≤ sz) :
    let c := if 2 * x < sz ∧ g (2 * x + 1) < g (2 * x) then 2 * x + 1 else 2 * x
    c / 2 = x ∧ c ≤ sz ∧ ∀ i, i ≤ sz → i / 2 = x → g c ≤ g i := by
  intro c
  by_cases hc : 2 * x < sz ∧ g (2 * x + 1) < g (2 * x)
  · simp only [c, if_pos hc]
    refine ⟨by omega, by omega, ?_⟩
    intro i hi1 hi2
    rcases (show i = 2 * x ∨ i = 2 * x + 1 by omega) with rfl | rfl
    · omega
    · exact le_rfl
  · simp only [c, if_neg hc]
    refine ⟨by omega, by omega, ?_⟩
    intro i hi1 hi2
    rcases (show i = 2 * x ∨ i = 2 * x + 1 by omega) with rfl | rfl
    · exact le_rfl
    · omega

theorem downInv_step (g : ℕ → ℕ) (sz x c : ℕ) (h : DownInv g sz x) (hc : c / 2 = x)
    (hcs : c ≤ sz) (hmin : ∀ i, i ≤ sz → i / 2 = x → g c ≤ g i) (hlt : g c < g x) :
    DownInv (swapF g x c) sz c := by
  obtain ⟨h1, hA, hB⟩ := h
  have hcx : c ≠ x := by omega
  refine ⟨by omega, ?_, ?_⟩
  · intro i hi1 hi2 hi3
    unfold swapF
    by_cases hic : i = c
    · subst hic
      rw [if_pos hc, if_neg hcx, if_pos rfl]; omega
    · by_cases hix : i = x
      · subst hix
        rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
        exact hB c (by omega) hcs hc (by omega)
      · rw [if_neg hix, if_neg hic, if_neg hi3]
        by_cases hpx : i / 2 = x
        · rw [if_pos hpx]; exact hmin i hi2 hpx
        · rw [if_neg hpx]; exact hA i hi1 hi2 hpx
  · intro i hi1 hi2 hi3 _
    unfold swapF
    rw [hc, if_pos rfl, if_neg (by omega), if_neg (by omega)]
    have := hA i hi1 hi2 (by omega)
    rw [hi3] at this; exact this

theorem downInv_end (g : ℕ → ℕ) (sz x : ℕ) (h : DownInv g sz x)
    (he : ∀ i, 2 ≤ i → i ≤ sz → i / 2 = x → g x ≤ g i) : IsHeap g sz := by
  obtain ⟨h1, hA, hB⟩ := h
  intro i hi1 hi2
  by_cases hp : i / 2 = x
  · rw [hp]; exact he i hi1 hi2 hp
  · exact hA i hi1 hi2 hp

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Heap

section -- Solutions.WIP_LM32H_Model
set_option autoImplicit false

namespace LawlerCompress.LM32H
open LawlerCompress.TardyJobs

/-! ### Merge sort with a comparator that is total only on distinct elements -/

theorem pairwise_merge' {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c) :
    ∀ (l₁ l₂ : List α), (∀ a ∈ l₁, ∀ b ∈ l₂, le a b || le b a) →
      l₁.Pairwise (fun a b => le a b) → l₂.Pairwise (fun a b => le a b) →
      (List.merge l₁ l₂ le).Pairwise (fun a b => le a b)
  | [], l₂, _, _, h₂ => by simpa using h₂
  | x :: l₁, [], _, h₁, _ => by simpa using h₁
  | x :: l₁, y :: l₂, ht, h₁, h₂ => by
    rw [List.cons_merge_cons]
    split <;> rename_i h
    · apply List.Pairwise.cons
      · intro z hz
        rw [List.mem_merge, List.mem_cons] at hz
        rcases hz with (hz | rfl | hz)
        · exact List.rel_of_pairwise_cons h₁ hz
        · exact h
        · exact trans _ _ _ h (List.rel_of_pairwise_cons h₂ hz)
      · exact pairwise_merge' le trans l₁ (y :: l₂)
          (fun a ha b hb => ht a (List.mem_cons_of_mem _ ha) b hb) h₁.tail h₂
    · apply List.Pairwise.cons
      · intro z hz
        rw [List.mem_merge, List.mem_cons] at hz
        simp only [Bool.not_eq_true] at h
        have hyx : le y x := by
          have := ht x List.mem_cons_self y List.mem_cons_self
          simpa [h] using this
        rcases hz with (rfl | hz) | hz
        · exact hyx
        · exact trans _ _ _ hyx (List.rel_of_pairwise_cons h₁ hz)
        · exact List.rel_of_pairwise_cons h₂ hz
      · exact pairwise_merge' le trans (x :: l₁) l₂
          (fun a ha b hb => ht a ha b (List.mem_cons_of_mem _ hb)) h₁ h₂.tail
termination_by l₁ l₂ => l₁.length + l₂.length

theorem pairwise_mergeSort' {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, a ≠ b → le a b || le b a) :
    ∀ l : List α, l.Nodup → (l.mergeSort le).Pairwise (fun a b => le a b)
  | [], _ => by simp
  | [a], _ => by simp
  | a :: b :: xs, hnd => by
    rw [List.mergeSort]
    have e := List.MergeSort.Internal.splitInTwo_fst_append_splitInTwo_snd (n := xs.length + 2) ⟨a :: b :: xs, rfl⟩
    have hnd' : ((List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.1 ++
        (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.1).Nodup := by
      rw [e]; exact hnd
    rw [List.nodup_append] at hnd'
    have : (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).1.1.length < xs.length + 1 + 1 := by
      simp [List.MergeSort.Internal.splitInTwo_fst]; omega
    have : (List.MergeSort.Internal.splitInTwo ⟨a :: b :: xs, rfl⟩).2.1.length < xs.length + 1 + 1 := by
      simp [List.MergeSort.Internal.splitInTwo_snd]; omega
    apply pairwise_merge' le trans
    · intro u hu w hw
      rw [List.mem_mergeSort] at hu hw
      exact total u w (hnd'.2.2 u hu w hw)
    · exact pairwise_mergeSort' le trans total _ hnd'.1
    · exact pairwise_mergeSort' le trans total _ hnd'.2.1
termination_by l => l.length

/-! ### Priority key -/

section
variable {m : ℕ} (I : TardyJobs.Instance m)

/-- Larger key = higher priority (weight, then index). -/
def keyF (j : Fin I.n) : ℕ := I.w j * I.n + j

theorem keyF_lt_iff (x y : Fin I.n) :
    keyF I x < keyF I y ↔ I.w x < I.w y ∨ (I.w x = I.w y ∧ x < y) := by
  unfold keyF
  have hx := x.2
  have hy := y.2
  rcases lt_trichotomy (I.w x) (I.w y) with h | h | h
  · simp only [h, true_or, iff_true]
    have : (I.w x + 1) * I.n ≤ I.w y * I.n := Nat.mul_le_mul_right _ h
    nlinarith
  · simp only [h, lt_irrefl, false_or, true_and, Fin.lt_def]
    omega
  · have : (I.w y + 1) * I.n ≤ I.w x * I.n := Nat.mul_le_mul_right _ h
    constructor
    · intro; nlinarith
    · rintro (h' | ⟨h', _⟩) <;> omega

theorem higher_iff (h j : Fin I.n) : higher I h j ↔ keyF I j < keyF I h := by
  rw [keyF_lt_iff]; unfold higher
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1.symm, h2⟩

theorem keyF_inj (x y : Fin I.n) (h : keyF I x = keyF I y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · have : keyF I x < keyF I y := (keyF_lt_iff I x y).2 (by
      rcases lt_trichotomy (I.w x) (I.w y) with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr ⟨h'', h'⟩
      · exfalso; unfold keyF at h
        have : (I.w y + 1) * I.n ≤ I.w x * I.n := Nat.mul_le_mul_right _ h''
        have := y.2; nlinarith)
    omega
  · exact h'
  · have : keyF I y < keyF I x := (keyF_lt_iff I y x).2 (by
      rcases lt_trichotomy (I.w y) (I.w x) with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr ⟨h'', h'⟩
      · exfalso; unfold keyF at h
        have : (I.w x + 1) * I.n ≤ I.w y * I.n := Nat.mul_le_mul_right _ h''
        have := x.2; nlinarith)
    omega

/-- The evicted job of `heapStep`. -/
def lowOf (h : Finset (Fin I.n)) (j : Fin I.n) : Fin I.n :=
  (((List.finRange I.n).filter (· ∈ h)).mergeSort (fun x y => decide (higher I y x))).headD j

theorem lowOf_spec (h : Finset (Fin I.n)) (j : Fin I.n) (hne : h.Nonempty) :
    lowOf I h j ∈ h ∧ ∀ y ∈ h, keyF I (lowOf I h j) ≤ keyF I y := by
  set L := (List.finRange I.n).filter (· ∈ h) with hL
  have hnd : L.Nodup := (List.nodup_finRange I.n).filter _
  have hmem : ∀ y, y ∈ L ↔ y ∈ h := by intro y; simp [hL]
  have hs := pairwise_mergeSort' (fun x y => decide (higher I y x))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq, higher_iff] at *; omega)
    (by
      intro a b hab
      simp only [Bool.or_eq_true, decide_eq_true_eq, higher_iff]
      rcases lt_trichotomy (keyF I a) (keyF I b) with h | h | h
      · exact Or.inl h
      · exact absurd (keyF_inj I a b h) hab
      · exact Or.inr h) L hnd
  obtain ⟨y0, hy0⟩ := hne
  have hne' : L.mergeSort (fun x y => decide (higher I y x)) ≠ [] := by
    intro he
    have : y0 ∈ L.mergeSort (fun x y => decide (higher I y x)) := by
      rw [List.mem_mergeSort, hmem]; exact hy0
    rw [he] at this; simp at this
  obtain ⟨z, zs, hz⟩ := List.exists_cons_of_ne_nil hne'
  have hlow : lowOf I h j = z := by
    unfold lowOf; rw [← hL, hz]; rfl
  rw [hlow]
  have hzL : ∀ u, u ∈ z :: zs ↔ u ∈ h := by
    intro u; rw [← hz, List.mem_mergeSort, hmem]
  refine ⟨(hzL z).1 List.mem_cons_self, ?_⟩
  intro y hy
  rw [hz] at hs
  rcases (List.mem_cons.1 ((hzL y).2 hy)) with rfl | hy'
  · exact le_rfl
  · have := List.rel_of_pairwise_cons hs hy'
    simp only [decide_eq_true_eq, higher_iff] at this
    omega

theorem lowOf_eq (h : Finset (Fin I.n)) (j x : Fin I.n) (hx : x ∈ h)
    (hmin : ∀ y ∈ h, keyF I x ≤ keyF I y) : lowOf I h j = x := by
  obtain ⟨h1, h2⟩ := lowOf_spec I h j ⟨x, hx⟩
  exact keyF_inj I _ _ (le_antisymm (h2 x hx) (hmin _ h1))

theorem heapStep_eq (p : ℕ) (s : Finset (Fin I.n) × (Fin I.n → ℕ)) (j : Fin I.n) :
    heapStep I p s j = if kappa I p < (insert j s.1).card then
      ((insert j s.1).erase (lowOf I (insert j s.1) j),
        Function.update s.2 (lowOf I (insert j s.1) j) (I.d j + 1))
    else (insert j s.1, s.2) := rfl

end

/-! ### Capacity test -/

theorem cap_iff (m p D c : ℕ) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    m * (D / p) < c ↔ D < (c / m + (if 0 < c % m then 1 else 0)) * p := by
  have hdm := Nat.div_add_mod c m
  have hmlt := Nat.mod_lt c (show 0 < m by omega)
  rw [← Nat.div_lt_iff_lt_mul (by omega)]
  set f := D / p
  set q := c / m
  set r := c % m
  split_ifs with hr
  · constructor
    · intro h
      by_contra h'
      have : q + 1 ≤ f := by omega
      have : m * (q + 1) ≤ m * f := Nat.mul_le_mul_left m this
      nlinarith
    · intro h
      have : f ≤ q := by omega
      have : m * f ≤ m * q := Nat.mul_le_mul_left m this
      omega
  · have hr0 : r = 0 := by omega
    constructor
    · intro h
      by_contra h'
      have : q ≤ f := by omega
      have : m * q ≤ m * f := Nat.mul_le_mul_left m this
      omega
    · intro h
      have : f + 1 ≤ q := by omega
      have : m * (f + 1) ≤ m * q := Nat.mul_le_mul_left m this
      nlinarith

/-! ### Blocks of the sorted permutation -/

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def SortR (i j : Fin I.n) : Prop := I.p i < I.p j ∨ (I.p i = I.p j ∧ i < j)

theorem sorted_mono (π : List (Fin I.n)) (hs : π.Pairwise (SortR I)) (i i' : ℕ)
    (hi : i < π.length) (hi' : i' < π.length) (h : i ≤ i') : I.p π[i] ≤ I.p π[i'] := by
  rcases Nat.lt_or_ge i i' with h' | h'
  · have := List.pairwise_iff_getElem.1 hs i i' hi hi' h'
    rcases this with h1 | ⟨h1, _⟩ <;> omega
  · have : i = i' := by omega
    subst this; exact le_rfl

theorem mem_of_perm (π : List (Fin I.n)) (hl : π.length = I.n) (hnd : π.Nodup) (j : Fin I.n) :
    j ∈ π := by
  have : π.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hnd, hl, Fintype.card_fin]
  rw [← List.mem_toFinset, this]; exact Finset.mem_univ j

theorem block_eq (π : List (Fin I.n)) (hl : π.length = I.n) (hnd : π.Nodup)
    (hs : π.Pairwise (SortR I)) (a b p0 : ℕ)
    (hlt : ∀ i (hi : i < π.length), i < a → I.p π[i] < p0)
    (heq : ∀ i (hi : i < π.length), a ≤ i → i < b → I.p π[i] = p0)
    (hgt : ∀ i (hi : i < π.length), b ≤ i → p0 < I.p π[i]) :
    (List.finRange I.n).filter (fun j => I.p j = p0) = (π.drop a).take (b - a) := by
  have h1 : π.filter (fun j => I.p j = p0) = (π.drop a).take (b - a) := by
    conv_lhs => rw [← List.take_append_drop a π, ← List.take_append_drop (b - a) (π.drop a)]
    rw [List.filter_append, List.filter_append]
    have e1 : (π.take a).filter (fun j => I.p j = p0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_take]
      simp only [List.length_take] at hi
      have := hlt i (by omega) (by omega)
      simp only [decide_eq_true_eq]; omega
    have e2 : ((π.drop a).take (b - a)).filter (fun j => I.p j = p0) =
        (π.drop a).take (b - a) := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_take, List.getElem_drop]
      simp only [List.length_take, List.length_drop] at hi
      simp only [decide_eq_true_eq]
      exact heq (a + i) (by omega) (by omega) (by omega)
    have e3 : ((π.drop a).drop (b - a)).filter (fun j => I.p j = p0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      rw [List.getElem_drop, List.getElem_drop]
      simp only [List.length_drop] at hi
      have := hgt (a + (b - a + i)) (by omega) (by omega)
      simp only [decide_eq_true_eq]; omega
    rw [e1, e2, e3]; simp
  rw [← h1]
  apply List.Perm.eq_of_pairwise (le := fun x y => x < y)
  · intro x y _ _ h h'; exact absurd (lt_trans h h') (lt_irrefl _)
  · exact (List.pairwise_lt_finRange I.n).filter _
  · rw [List.pairwise_filter]
    refine hs.imp ?_
    intro x y hxy hx hy
    simp only [decide_eq_true_eq] at hx hy
    rcases hxy with h | ⟨_, h⟩
    · omega
    · exact h
  · rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (hnd.filter _)]
    intro j
    simp [mem_of_perm I π hl hnd j]

theorem heapEndpoints_eq (j : Fin I.n) :
    heapEndpoints I j =
      (let s := ((List.finRange I.n).filter (fun j' => I.p j' = I.p j)).reverse.foldl
          (heapStep I (I.p j)) (∅, fun j => I.d j + 1)
       if j ∈ s.1 then I.p j else s.2 j) := rfl

end

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Model

section -- Solutions.WIP_LM32H_Rules
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

variable {lim : Limits} {P : Program} {d : ℕ}

/-- Loop rule where a round may consume several units of the variant. -/
theorem ends_whileV {c : Cond} {s : Stmt} {Q : State → Prop} (Inv : ℕ → State → Prop) (b : ℕ)
    (hstep : ∀ r σ, Inv r σ → c.Safe lim σ ∧
      (c.Holds σ → ∃ r', r' < r ∧ Ends lim P d s σ ((r - r') * b) (Inv r')) ∧
      (¬ c.Holds σ → Q σ)) :
    ∀ r σ, Inv r σ → Ends lim P d (.while c s) σ (r * (c.cost + 1 + b) + c.cost + 1) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro σ hI
    obtain ⟨hs, ht, hf⟩ := hstep r σ hI
    by_cases hh : c.Holds σ
    · obtain ⟨r', hr', σ', k, hE, hk, hI'⟩ := ht hh
      obtain ⟨σ'', k', hE', hk', hq⟩ := ih r' hr' σ' hI'
      refine ⟨σ'', _, Exec.whileTrue hs hh hE hE', ?_, hq⟩
      obtain ⟨e, rfl⟩ : ∃ e, r = r' + e + 1 := ⟨r - r' - 1, by omega⟩
      have h1 : (r' + e + 1 - r') * b = (e + 1) * b := by congr 1; omega
      rw [h1] at hk
      have : (r' + e + 1) * (c.cost + 1 + b) = r' * (c.cost + 1 + b) + (e + 1) * b +
          (e + 1) * (c.cost + 1) := by ring
      nlinarith
    · exact ⟨σ, _, Exec.whileFalse hs hh, by nlinarith, hf hh⟩

theorem ends_seqSkip {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) : Ends lim P d (.seq s .skip) σ T Q :=
  ends_seqB T h (fun _ h' => ends_skip h') le_rfl

/-- Standing hypotheses of the heap phase. -/
structure Ok {m : ℕ} (I : TardyJobs.Instance m) (lim : Limits) : Prop where
  hm : 1 ≤ m
  hn : 1 ≤ I.n
  hw : (lim.space : ℤ) ≤ lim.word
  hw2 : ((wordBase I : ℤ) ^ 2) ≤ lim.word
  hsp : header I + 16 + 5 * I.n + 2 ≤ lim.space

section
variable {m : ℕ} {I : TardyJobs.Instance m}

theorem Ok.space (h : Ok I lim) : 20 + 8 * I.n ≤ lim.space := by
  have := h.hsp; unfold header at this; omega

theorem Ok.W (h : Ok I lim) : (wordBase I : ℤ) ≤ lim.word := by
  have := h.hw2
  have h1 : (1 : ℤ) ≤ wordBase I := by unfold wordBase; omega
  nlinarith

theorem Ok.mn (h : Ok I lim) : (m : ℤ) + I.n + dmax I + 2 ≤ lim.word := by
  have := h.W; unfold wordBase at this; push_cast at this
  have : (0 : ℤ) ≤ totalWeight I := by positivity
  omega

theorem Ok.nd (h : Ok I lim) : ((I.n : ℤ) + 1) * ((dmax I : ℤ) + 1) ≤ lim.word := by
  have := h.hw2
  have h1 : ((I.n : ℤ) + 1) ≤ wordBase I := by unfold wordBase; push_cast; omega
  have h2 : ((dmax I : ℤ) + 1) ≤ wordBase I := by unfold wordBase; push_cast; omega
  nlinarith

theorem Ok.w (h : Ok I lim) (j : Fin I.n) : (I.w j : ℤ) ≤ lim.word := by
  have := h.W
  have : I.w j ≤ totalWeight I := by
    unfold totalWeight
    exact Finset.single_le_sum (f := I.w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold wordBase at *; push_cast at *; omega

theorem Ok.pd (_h : Ok I lim) (j : Fin I.n) : (I.p j : ℤ) ≤ dmax I := by
  have := le_trans (I.p_le_d j) (dmax_ge I j); exact_mod_cast this

theorem Ok.dd (_h : Ok I lim) (j : Fin I.n) : (I.d j : ℤ) ≤ dmax I := by
  exact_mod_cast dmax_ge I j

end

/-- The job records in memory. -/
def JobMem {m : ℕ} (I : TardyJobs.Instance m) (μ : ℕ → ℤ) : Prop :=
  ∀ j : Fin I.n, μ (2 + 3 * j) = I.p j ∧ μ (2 + 3 * j + 1) = I.d j ∧ μ (2 + 3 * j + 2) = I.w j

theorem jobMem_of {m : ℕ} (I : TardyJobs.Instance m) (μ : ℕ → ℤ)
    (h : ∀ a < header I, μ a = memOf (encode I) a) : JobMem I μ := by
  intro j
  have hj := j.2
  have hh : header I = 2 + 3 * I.n := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h _ (by omega)]; have := memOf_encode_p I j; simpa using this
  · rw [h _ (by omega)]; exact memOf_encode_d I j
  · rw [h _ (by omega)]; exact memOf_encode_w I j

theorem jobField_cost (f : ℕ) (e : Expr) : (jobField f e).cost = e.cost + 7 := by
  simp [jobField]; omega

theorem jobField_val (f : ℕ) (e : Expr) (σ : State) (j : ℕ) (h : e.val σ = (j : ℤ)) :
    (jobField f e).val σ = σ.mem (2 + 3 * j + f) := by
  simp only [jobField, Expr.val, Op.eval, h]
  congr 1

theorem jobField_safe {m : ℕ} {I : TardyJobs.Instance m} (hok : Ok I lim) (f : ℕ) (e : Expr)
    (σ : State) (j : ℕ) (hj : j < I.n) (hf : f < 3) (hs : e.Safe lim σ) (h : e.val σ = (j : ℤ)) :
    (jobField f e).Safe lim σ := by
  have := hok.space; have := hok.hw
  simp only [jobField, Expr.Safe, Expr.val, Op.eval, h, Limits.Addr, abs_le]
  and_intros
  all_goals first | exact hs | (push_cast; omega)

theorem ifLower_eq (x y : Expr) (yes no : Stmt) : ifLower x y yes no =
    .ite (jobField 2 x <' jobField 2 y) yes
      (.ite (jobField 2 x =' jobField 2 y) (.ite (x <' y) yes no) no) := rfl

theorem ends_ifLower {m : ℕ} {I : TardyJobs.Instance m} (hok : Ok I lim) {σ : State}
    {x y : Expr} {yes no : Stmt} {Q : State → Prop} {T : ℕ}
    (jx jy : Fin I.n) (hxs : x.Safe lim σ) (hys : y.Safe lim σ)
    (hxv : x.val σ = ((jx : ℕ) : ℤ)) (hyv : y.val σ = ((jy : ℕ) : ℤ)) (hmem : JobMem I σ.mem)
    (hT : 3 * (x.cost + y.cost) + 40 ≤ T)
    (h1 : keyF I jx < keyF I jy → Ends lim P d yes σ (T - (3 * (x.cost + y.cost) + 40)) Q)
    (h2 : ¬ keyF I jx < keyF I jy → Ends lim P d no σ (T - (3 * (x.cost + y.cost) + 40)) Q) :
    Ends lim P d (ifLower x y yes no) σ T Q := by
  have sx := jobField_safe hok 2 x σ jx jx.2 (by omega) hxs hxv
  have sy := jobField_safe hok 2 y σ jy jy.2 (by omega) hys hyv
  have vx := jobField_val 2 x σ jx hxv
  have vy := jobField_val 2 y σ jy hyv
  rw [(hmem jx).2.2] at vx
  rw [(hmem jy).2.2] at vy
  have hk := keyF_lt_iff I jx jy
  rw [ifLower_eq]
  have c1 : (jobField 2 x).cost = x.cost + 7 := jobField_cost 2 x
  have c2 : (jobField 2 y).cost = y.cost + 7 := jobField_cost 2 y
  refine ends_iteB ⟨sx, sy⟩ (by simp only [Cond.cost]; omega) ?_ ?_
  · intro hc
    simp only [Cond.Holds, vx, vy] at hc
    exact ends_mono (h1 (hk.2 (Or.inl (by exact_mod_cast hc)))) (by simp only [Cond.cost]; omega)
      (fun _ h => h)
  · intro hc
    simp only [Cond.Holds, vx, vy] at hc
    refine ends_iteB ⟨sx, sy⟩ (by simp only [Cond.cost]; omega) ?_ ?_
    · intro hc'
      simp only [Cond.Holds, vx, vy] at hc'
      refine ends_iteB ⟨hxs, hys⟩ (by simp only [Cond.cost]; omega) ?_ ?_
      · intro hc''
        simp only [Cond.Holds, hxv, hyv] at hc''
        exact ends_mono (h1 (hk.2 (Or.inr ⟨by exact_mod_cast hc',
          by rw [Fin.lt_def]; exact_mod_cast hc''⟩))) (by simp only [Cond.cost]; omega)
          (fun _ h => h)
      · intro hc''
        simp only [Cond.Holds, hxv, hyv] at hc''
        refine ends_mono (h2 (fun h => ?_)) (by simp only [Cond.cost]; omega) (fun _ h => h)
        rcases hk.1 h with h' | ⟨_, h'⟩
        · exact hc (by exact_mod_cast h')
        · exact hc'' (by rw [Fin.lt_def] at h'; exact_mod_cast h')
    · intro hc'
      simp only [Cond.Holds, vx, vy] at hc'
      refine ends_mono (h2 (fun h => ?_)) (by simp only [Cond.cost]; omega) (fun _ h => h)
      rcases hk.1 h with h' | ⟨h', _⟩
      · exact hc (by exact_mod_cast h')
      · exact hc' (by exact_mod_cast h')

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Rules

section -- Solutions.WIP_LM32H_Cells
set_option autoImplicit false

namespace LawlerCompress.LM32H
open LawlerCompress.TardyJobs

section
variable {m : ℕ} (I : TardyJobs.Instance m)

/-- Key of a job stored as an integer. -/
def keyZ (z : ℤ) : ℕ := if h : z.toNat < I.n then keyF I ⟨z.toNat, h⟩ else 0

theorem keyZ_fin (j : Fin I.n) : keyZ I ((j : ℕ) : ℤ) = keyF I j := by
  unfold keyZ
  rw [dif_pos (by simp)]
  congr 1

/-- The heap cells `1..sz` hold exactly the jobs of `S`, without repetition. -/
def HeapAt (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ sz → 0 ≤ c i ∧ c i < I.n) ∧
  (∀ i i', 1 ≤ i → i ≤ sz → 1 ≤ i' → i' ≤ sz → c i = c i' → i = i') ∧
  (∀ j : Fin I.n, j ∈ S ↔ ∃ i, 1 ≤ i ∧ i ≤ sz ∧ c i = ((j : ℕ) : ℤ)) ∧
  S.card = sz

def kc (c : ℕ → ℤ) : ℕ → ℕ := fun i => keyZ I (c i)

theorem kc_swap (c : ℕ → ℤ) (x y : ℕ) : kc I (swapF c x y) = swapF (kc I c) x y := by
  unfold kc; exact swapF_comp (keyZ I) c x y

theorem kc_update (c : ℕ → ℤ) (i : ℕ) (v : ℤ) :
    kc I (Function.update c i v) = Function.update (kc I c) i (keyZ I v) := by
  funext t; unfold kc; by_cases h : t = i
  · subst h; simp
  · simp [h]

theorem heapAt_swap (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (x y : ℕ)
    (hx1 : 1 ≤ x) (hx2 : x ≤ sz) (hy1 : 1 ≤ y) (hy2 : y ≤ sz) (h : HeapAt I sz S c) :
    HeapAt I sz S (swapF c x y) := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  refine ⟨?_, ?_, ?_, hc⟩
  · intro i h1 h2; unfold swapF
    split_ifs
    · exact hv y hy1 hy2
    · exact hv x hx1 hx2
    · exact hv i h1 h2
  · intro i i' h1 h2 h3 h4 he; unfold swapF at he
    split_ifs at he <;>
      first | omega | (have := hi _ _ (by omega) (by omega) (by omega) (by omega) he; omega)
  · intro j; rw [hr j]
    constructor
    · rintro ⟨i, h1, h2, he⟩
      by_cases hix : i = x
      · subst hix; refine ⟨y, hy1, hy2, ?_⟩; unfold swapF
        by_cases hyx : y = i
        · subst hyx; simp [he]
        · rw [if_neg hyx, if_pos rfl, he]
      · by_cases hiy : i = y
        · subst hiy; refine ⟨x, hx1, hx2, ?_⟩; unfold swapF; rw [if_pos rfl, he]
        · refine ⟨i, h1, h2, ?_⟩; unfold swapF; rw [if_neg hix, if_neg hiy, he]
    · rintro ⟨i, h1, h2, he⟩
      unfold swapF at he
      split_ifs at he
      · exact ⟨y, hy1, hy2, he⟩
      · exact ⟨x, hx1, hx2, he⟩
      · exact ⟨i, h1, h2, he⟩

theorem heapAt_insert (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (x : Fin I.n) (hx : x ∉ S)
    (h : HeapAt I sz S c) :
    HeapAt I (sz + 1) (insert x S) (Function.update c (sz + 1) ((x : ℕ) : ℤ)) := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  have hxv : ∀ i, 1 ≤ i → i ≤ sz → c i ≠ ((x : ℕ) : ℤ) := by
    intro i h1 h2 he; exact hx ((hr x).2 ⟨i, h1, h2, he⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    by_cases hi' : i = sz + 1
    · subst hi'; simp
    · rw [Function.update_of_ne hi']; exact hv i h1 (by omega)
  · intro i i' h1 h2 h3 h4 he
    by_cases a1 : i = sz + 1 <;> by_cases a2 : i' = sz + 1
    · omega
    · subst a1; rw [Function.update_self, Function.update_of_ne a2] at he
      exact absurd he.symm (hxv i' h3 (by omega))
    · subst a2; rw [Function.update_self, Function.update_of_ne a1] at he
      exact absurd he (hxv i h1 (by omega))
    · rw [Function.update_of_ne a1, Function.update_of_ne a2] at he
      exact hi i i' h1 (by omega) h3 (by omega) he
  · intro j
    rw [Finset.mem_insert, hr j]
    constructor
    · rintro (rfl | ⟨i, h1, h2, he⟩)
      · exact ⟨sz + 1, by omega, le_rfl, by simp⟩
      · exact ⟨i, h1, by omega, by rw [Function.update_of_ne (by omega)]; exact he⟩
    · rintro ⟨i, h1, h2, he⟩
      by_cases hi' : i = sz + 1
      · subst hi'; rw [Function.update_self] at he
        left; ext; exact_mod_cast he.symm
      · rw [Function.update_of_ne hi'] at he
        exact Or.inr ⟨i, h1, by omega, he⟩
  · rw [Finset.card_insert_of_notMem hx, hc]

theorem heapAt_evict (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (r : Fin I.n) (hsz : 1 ≤ sz)
    (h1r : c 1 = ((r : ℕ) : ℤ)) (h : HeapAt I sz S c) :
    HeapAt I (sz - 1) (S.erase r) (Function.update c 1 (c sz)) := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  have hrS : r ∈ S := (hr r).2 ⟨1, le_rfl, hsz, h1r⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    by_cases hi' : i = 1
    · subst hi'; rw [Function.update_self]; exact hv sz hsz le_rfl
    · rw [Function.update_of_ne hi']; exact hv i h1 (by omega)
  · intro i i' h1 h2 h3 h4 he
    by_cases a1 : i = 1 <;> by_cases a2 : i' = 1
    · omega
    · subst a1; rw [Function.update_self, Function.update_of_ne a2] at he
      have := hi _ _ hsz le_rfl h3 (by omega) he; omega
    · subst a2; rw [Function.update_self, Function.update_of_ne a1] at he
      have := hi _ _ h1 (by omega) hsz le_rfl he; omega
    · rw [Function.update_of_ne a1, Function.update_of_ne a2] at he
      exact hi i i' h1 (by omega) h3 (by omega) he
  · intro j
    rw [Finset.mem_erase, hr j]
    constructor
    · rintro ⟨hjr, i, h1, h2, he⟩
      have hi1 : i ≠ 1 := by
        rintro rfl; apply hjr; ext; rw [h1r] at he; exact_mod_cast he.symm
      by_cases his : i = sz
      · subst his
        exact ⟨1, le_rfl, by omega, by rw [Function.update_self]; exact he⟩
      · exact ⟨i, h1, by omega, by rw [Function.update_of_ne hi1]; exact he⟩
    · rintro ⟨i, h1, h2, he⟩
      by_cases hi' : i = 1
      · subst hi'; rw [Function.update_self] at he
        refine ⟨?_, sz, hsz, le_rfl, he⟩
        rintro rfl
        have := hi sz 1 hsz le_rfl le_rfl hsz (he.trans h1r.symm)
        omega
      · rw [Function.update_of_ne hi'] at he
        refine ⟨?_, i, h1, by omega, he⟩
        rintro rfl
        have := hi i 1 h1 (by omega) le_rfl hsz (he.trans h1r.symm)
        omega
  · rw [Finset.card_erase_of_mem hrS, hc]

theorem root_low (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (r : Fin I.n) (hsz : 1 ≤ sz)
    (h1r : c 1 = ((r : ℕ) : ℤ)) (h : HeapAt I sz S c) (hh : IsHeap (kc I c) sz) (j : Fin I.n) :
    lowOf I S j = r := by
  obtain ⟨hv, hi, hr, hc⟩ := h
  have hrS : r ∈ S := (hr r).2 ⟨1, le_rfl, hsz, h1r⟩
  apply lowOf_eq I S j r hrS
  intro y hy
  obtain ⟨i, h1, h2, he⟩ := (hr y).1 hy
  have := isHeap_root _ _ hh i h1 h2
  unfold kc at this
  rw [h1r, he, keyZ_fin, keyZ_fin] at this
  exact this

theorem heapAt_mem (sz : ℕ) (S : Finset (Fin I.n)) (c : ℕ → ℤ) (h : HeapAt I sz S c)
    (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ sz) : ∃ j : Fin I.n, c i = ((j : ℕ) : ℤ) := by
  obtain ⟨hv, -⟩ := h
  obtain ⟨a, b⟩ := hv i h1 h2
  exact ⟨⟨(c i).toNat, by omega⟩, by simp; omega⟩

end

/-! ### Cells in memory -/

def cellsOf (H : ℕ) (μ : ℕ → ℤ) : ℕ → ℤ := fun i => μ (H + i)

theorem cells_update_heap (H i : ℕ) (μ : ℕ → ℤ) (v : ℤ) :
    cellsOf H (Function.update μ (H + i) v) = Function.update (cellsOf H μ) i v := by
  funext t; unfold cellsOf
  by_cases h : t = i
  · subst h; simp
  · rw [Function.update_of_ne (by omega), Function.update_of_ne h]

theorem cells_update_low (H a : ℕ) (μ : ℕ → ℤ) (v : ℤ) (ha : a < H) :
    cellsOf H (Function.update μ a v) = cellsOf H μ := by
  funext t; unfold cellsOf; rw [Function.update_of_ne (by omega)]

theorem cells_swap (H x y : ℕ) (μ : ℕ → ℤ) :
    cellsOf H (Function.update (Function.update μ (H + y) (μ (H + x))) (H + x) (μ (H + y))) =
      swapF (cellsOf H μ) x y := by
  funext t; unfold cellsOf swapF
  by_cases h1 : t = x
  · subst h1; simp
  · rw [Function.update_of_ne (by omega), if_neg h1]
    by_cases h2 : t = y
    · subst h2; simp
    · rw [Function.update_of_ne (by omega), if_neg h2]

theorem cells_swap' (H x y : ℕ) (μ : ℕ → ℤ) :
    cellsOf H (Function.update (Function.update μ (H + x) (μ (H + y))) (H + y) (μ (H + x))) =
      swapF (cellsOf H μ) x y := by
  funext t; unfold cellsOf swapF
  by_cases h2 : t = y
  · subst h2
    by_cases h1 : t = x
    · subst h1; simp
    · simp [h1]
  · rw [Function.update_of_ne (by omega)]
    by_cases h1 : t = x
    · subst h1; simp
    · rw [Function.update_of_ne (by omega), if_neg h1, if_neg h2]

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Cells

section -- Solutions.WIP_LM32H_Up
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

@[simp] theorem toNat_natAdd (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

def siftUp : Stmt :=
  .while (v 19 =' k 1)
      (.ite (k 1 <' v 18) (statements [
          .set 20 (M (v 8 +' v 18)),
          ifLower (M (v 7 +' v 18)) (M (v 7 +' v 20))
            (statements [.set 21 (M (v 7 +' v 20)),
              .store (v 7 +' v 20) (M (v 7 +' v 18)),
              .store (v 7 +' v 18) (v 21), .set 18 (v 20)])
            (.set 19 (k 0))]) (.set 19 (k 0)))

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def UpLoop (H sz : ℕ) (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ x : ℕ, σ.loc 18 = x ∧ (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = L0 y) ∧
    (∀ a, (a ≤ H ∨ H + sz < a) → σ.mem a = μ0 a) ∧ HeapAt I sz S (cellsOf H σ.mem) ∧
    ((σ.loc 19 = 1 ∧ UpInv (kc I (cellsOf H σ.mem)) sz x ∧ Nat.log 2 x + 1 ≤ r) ∨
     (σ.loc 19 = 0 ∧ IsHeap (kc I (cellsOf H σ.mem)) sz))

def UpPost (H sz : ℕ) (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ) (σ : State) : Prop :=
  (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = L0 y) ∧
    (∀ a, (a ≤ H ∨ H + sz < a) → σ.mem a = μ0 a) ∧ HeapAt I sz S (cellsOf H σ.mem) ∧
    IsHeap (kc I (cellsOf H σ.mem)) sz

end

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem siftUp_spec {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (H Par sz : ℕ)
    (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ)
    (hPar : Par = H + I.n + 1) (hHsp : Par + I.n < lim.space) (hsz : sz ≤ I.n)
    (hHj : 2 + 3 * I.n ≤ H)
    (h7 : L0 7 = H) (h8 : L0 8 = Par) (hjm : JobMem I μ0)
    (hpar : ∀ i, 1 ≤ i → i ≤ I.n → μ0 (Par + i) = ((i / 2 : ℕ) : ℤ)) :
    ∀ r σ, UpLoop I H sz S L0 μ0 r σ →
      Ends lim P d siftUp σ (r * (3 + 1 + 100) + 3 + 1) (UpPost I H sz S L0 μ0) := by
  have hw := hok.hw
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.space; have := hok.hn; omega
  apply ends_while (UpLoop I H sz S L0 μ0) 100
  rintro r ⟨loc, μ⟩ ⟨x, l18, hloc, hfr, hheap, hcase⟩
  dsimp only at *
  have l7 : loc 7 = H := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega), h7]
  have l8 : loc 8 = Par := by rw [hloc 8 (by omega) (by omega) (by omega) (by omega), h8]
  have hjmμ : JobMem I μ := by
    intro j
    have := hjm j
    have hj := j.2
    rw [hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega))]
    exact this
  refine ⟨by simp <;> omega, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, hup, hr⟩ | ⟨l19, _⟩
    swap
    · rw [l19] at hc; simp at hc
    refine ⟨by omega, ?_⟩
    obtain ⟨hx1, hxs, -, -⟩ := id hup
    refine ends_iteB (by simp <;> omega) (by simp <;> omega) ?_ ?_
    · intro hc1
      simp only [Cond.Holds, Expr.val, l18] at hc1
      have hx2 : 2 ≤ x := by exact_mod_cast hc1
      simp only [statements_cons, statements_nil]
      have e1 : (Expr.val ⟨loc, μ⟩ (v 8 +' v 18)).toNat = Par + x := by
        simp [l8, l18]
      obtain ⟨y, hy⟩ : ∃ y, y = x / 2 := ⟨_, rfl⟩
      have hpx : μ (Par + x) = (y : ℤ) := by
        rw [hfr _ (Or.inr (by omega)), hy]; exact hpar x (by omega) (by omega)
      refine ends_setV ?_ (by simp <;> omega) ?_
      · simp [l8, l18, Limits.Addr, abs_le]; omega
      intro loc1 hloc1
      have m20 : loc1 20 = (y : ℤ) := by
        rw [hloc1, Function.update_self]; simp only [Expr.val] at e1 ⊢; rw [e1, hpx]
      have m18 : loc1 18 = x := by rw [hloc1, Function.update_of_ne (by omega), l18]
      have m7 : loc1 7 = H := by rw [hloc1, Function.update_of_ne (by omega), l7]
      obtain ⟨jx, hjx⟩ := heapAt_mem I sz S _ hheap x hx1 hxs
      obtain ⟨jy, hjy⟩ := heapAt_mem I sz S _ hheap y (by omega) (by omega)
      unfold cellsOf at hjx hjy
      refine ends_seqSkip <| ends_ifLower (σ := ⟨loc1, μ⟩) hok jx jy ?_ ?_ ?_ ?_ hjmμ ?_ ?_ ?_
      · simp [m7, m18, Limits.Addr, abs_le]; omega
      · simp [m7, m20, Limits.Addr, abs_le]; omega
      · simp only [Expr.val, Op.eval, m7, m18, toNat_natAdd]; exact hjx
      · simp only [Expr.val, Op.eval, m7, m20, toNat_natAdd]; exact hjy
      · simp
      · intro hlt
        refine ends_setV ?_ (by simp <;> omega) ?_
        · simp [m7, m20, Limits.Addr, abs_le]; omega
        intro loc2 hloc2
        have n20 : loc2 20 = (y : ℤ) := by
          rw [hloc2, Function.update_of_ne (by omega), m20]
        have n18 : loc2 18 = x := by rw [hloc2, Function.update_of_ne (by omega), m18]
        have n7 : loc2 7 = H := by rw [hloc2, Function.update_of_ne (by omega), m7]
        have n21 : loc2 21 = μ (H + y) := by
          rw [hloc2, Function.update_self]; simp [m7, m20]
        refine ends_storeV ?_ ?_ ?_ (by simp <;> omega) ?_
        · simp [n7, n20, abs_le]; omega
        · simp [n7, n18, Limits.Addr, abs_le]; omega
        · simp [n7, n20, Limits.Addr]; omega
        intro μ1 hμ1
        refine ends_storeV ?_ (by simp <;> omega) ?_ (by simp <;> omega) ?_
        · simp [n7, n18, abs_le]; omega
        · simp [n7, n18, Limits.Addr]; omega
        intro μ2 hμ2
        refine ends_setB (by simp <;> omega) (by simp <;> omega) ?_
        refine ends_skip ⟨y, ?_, ?_, ?_, ?_, ?_⟩
        · simp [n20]
        · intro z h1 h2 h3 h4
          dsimp only
          rw [Function.update_of_ne h1, hloc2, Function.update_of_ne h4, hloc1,
            Function.update_of_ne h3]
          exact hloc z h1 h2 h3 h4
        · have hμ2' : μ2 = Function.update (Function.update μ (H + y) (μ (H + x)))
              (H + x) (μ (H + y)) := by
            rw [hμ2, hμ1]; simp [n7, n18, n20, n21]
          intro a ha
          dsimp only
          rw [hμ2', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hfr a ha
        · have : cellsOf H μ2 = swapF (cellsOf H μ) x y := by
            rw [← cells_swap, hμ2, hμ1]; simp [n7, n18, n20, n21]
          dsimp only
          rw [this]
          exact heapAt_swap I sz S _ x y hx1 hxs (by omega) (by omega) hheap
        · left
          have : cellsOf H μ2 = swapF (cellsOf H μ) x y := by
            rw [← cells_swap, hμ2, hμ1]; simp [n7, n18, n20, n21]
          dsimp only
          rw [this, kc_swap, hy]
          refine ⟨by simp [hloc2, hloc1, l19], upInv_step _ sz x hup hx2 ?_, ?_⟩
          · unfold kc cellsOf; rw [hjx, ← hy, hjy, keyZ_fin, keyZ_fin]; exact hlt
          · rw [Nat.log_div_base]
            have : 1 ≤ Nat.log 2 x := Nat.log_pos (by norm_num) hx2
            omega
      · intro hge
        refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
        refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
        · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact m18
        · intro y h1 h2 h3 h4
          simp only [Function.update_of_ne h2]
          rw [hloc1, Function.update_of_ne h3]
          exact hloc y h1 h2 h3 h4
        · refine upInv_end _ sz x hup (Or.inr ?_)
          unfold kc cellsOf; dsimp only; rw [← hy, hjx, hjy, keyZ_fin, keyZ_fin]; omega
    · intro hc1
      simp only [Cond.Holds, Expr.val, l18] at hc1
      have hx : x = 1 := by push_cast at hc1; omega
      refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
      refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
      · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact l18
      · intro y h1 h2 h3 h4
        simp only [Function.update_of_ne h2]
        exact hloc y h1 h2 h3 h4
      · exact upInv_end _ sz x hup (Or.inl hx)
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, -⟩ | ⟨l19, hh⟩
    · exact absurd l19 (by simpa using hc)
    · exact ⟨hloc, hfr, hheap, hh⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Up

section -- Solutions.WIP_LM32H_Down
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

def siftDown : Stmt :=
  .while (v 19 =' k 1) (statements [
          .set 20 (k 2 *' v 18),
          .ite (v 20 ≤' v 13) (statements [
            .ite (v 20 <' v 13)
              (ifLower (M (v 7 +' v 20 +' k 1)) (M (v 7 +' v 20)) (increment 20) .skip) .skip,
            ifLower (M (v 7 +' v 20)) (M (v 7 +' v 18))
              (statements [.set 21 (M (v 7 +' v 18)),
                .store (v 7 +' v 18) (M (v 7 +' v 20)),
                .store (v 7 +' v 20) (v 21), .set 18 (v 20)])
              (.set 19 (k 0))]) (.set 19 (k 0))])

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def DownLoop (H sz : ℕ) (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ x : ℕ, σ.loc 18 = x ∧ (∀ y, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = L0 y) ∧
    (∀ a, (a ≤ H ∨ H + sz < a) → σ.mem a = μ0 a) ∧ HeapAt I sz S (cellsOf H σ.mem) ∧
    ((σ.loc 19 = 1 ∧ DownInv (kc I (cellsOf H σ.mem)) sz x ∧ x ≤ max sz 1 ∧
        Nat.log 2 sz + 1 ≤ r + Nat.log 2 x) ∨
     (σ.loc 19 = 0 ∧ IsHeap (kc I (cellsOf H σ.mem)) sz))

end

theorem log_child (x c : ℕ) (hx : 1 ≤ x) (hc : c / 2 = x) : Nat.log 2 c = Nat.log 2 x + 1 := by
  have h1 := Nat.log_div_base 2 c
  rw [hc] at h1
  have : 1 ≤ Nat.log 2 c := Nat.log_pos (by norm_num) (by omega)
  omega

variable {lim : Limits} {P : Program} {d : ℕ}

theorem siftDown_spec {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (H Par sz : ℕ)
    (S : Finset (Fin I.n)) (L0 μ0 : ℕ → ℤ)
    (hPar : Par = H + I.n + 1) (hHsp : Par + I.n < lim.space) (hsz : sz ≤ I.n)
    (hHj : 2 + 3 * I.n ≤ H)
    (h7 : L0 7 = H) (h13 : L0 13 = sz) (hjm : JobMem I μ0) :
    ∀ r σ, DownLoop I H sz S L0 μ0 r σ →
      Ends lim P d siftDown σ (r * (3 + 1 + 200) + 3 + 1) (UpPost I H sz S L0 μ0) := by
  have hw := hok.hw
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.space; have := hok.hn; omega
  apply ends_while (DownLoop I H sz S L0 μ0) 200
  rintro r ⟨loc, μ⟩ ⟨x, l18, hloc, hfr, hheap, hcase⟩
  dsimp only at *
  have l7 : loc 7 = H := by rw [hloc 7 (by omega) (by omega) (by omega) (by omega), h7]
  have l13 : loc 13 = sz := by rw [hloc 13 (by omega) (by omega) (by omega) (by omega), h13]
  have hjmμ : JobMem I μ := by
    intro j
    have := hjm j
    have hj := j.2
    rw [hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega)), hfr _ (Or.inl (by omega))]
    exact this
  refine ⟨by simp <;> omega, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, hdn, hxm, hr⟩ | ⟨l19, _⟩
    swap
    · rw [l19] at hc; simp at hc
    have hx1 : 1 ≤ x := hdn.1
    have hr0 : 0 < r := by
      by_contra h0
      have h1 : Nat.log 2 x ≤ Nat.log 2 (max sz 1) := Nat.log_mono_right hxm
      have h2 : Nat.log 2 (max sz 1) = Nat.log 2 sz := by
        rcases Nat.eq_zero_or_pos sz with h | h
        · subst h; simp
        · rw [max_eq_left h]
      omega
    refine ⟨hr0, ?_⟩
    simp only [statements_cons, statements_nil]
    refine ends_setV ?_ (by simp <;> omega) ?_
    · simp [l18, abs_le]; omega
    intro loc1 hloc1
    have m20 : loc1 20 = ((2 * x : ℕ) : ℤ) := by rw [hloc1]; simp [l18]
    have mo : ∀ y, y ≠ 20 → loc1 y = loc y := by
      intro y hy; rw [hloc1, Function.update_of_ne hy]
    have m18 : loc1 18 = x := by rw [mo 18 (by omega), l18]
    have m7 : loc1 7 = H := by rw [mo 7 (by omega), l7]
    have m13 : loc1 13 = sz := by rw [mo 13 (by omega), l13]
    have m19 : loc1 19 = 1 := by rw [mo 19 (by omega), l19]
    set g := kc I (cellsOf H μ) with hg
    refine ends_seqSkip <| ends_iteB (by simp [m13, m20, abs_le]; omega) (by simp) ?_ ?_
    · intro hc1
      simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, m20, m13] at hc1
      have h2x : 2 * x ≤ sz := by push_cast at hc1; omega
      obtain ⟨hcx, hcs, hmin⟩ := minChild g sz x h2x
      set c := if 2 * x < sz ∧ g (2 * x + 1) < g (2 * x) then 2 * x + 1 else 2 * x with hcdef
      obtain ⟨jx, hjx⟩ := heapAt_mem I sz S _ hheap x hx1 (by omega)
      obtain ⟨j2, hj2⟩ := heapAt_mem I sz S _ hheap (2 * x) (by omega) h2x
      unfold cellsOf at hjx hj2
      refine ends_seqB 100 (R := fun σ => σ.mem = μ ∧ σ.loc 20 = (c : ℤ) ∧
          ∀ y, y ≠ 20 → σ.loc y = loc1 y) ?_ ?_ (by simp <;> omega)
      · refine ends_iteB (by simp) (by simp <;> omega) ?_ ?_
        · intro hc2
          simp only [Cond.Holds, Expr.val, m20, m13] at hc2
          have h2x' : 2 * x < sz := by push_cast at hc2; omega
          obtain ⟨j3, hj3⟩ := heapAt_mem I sz S _ hheap (2 * x + 1) (by omega) (by omega)
          unfold cellsOf at hj3
          refine ends_ifLower (σ := ⟨loc1, μ⟩) hok j3 j2 ?_ ?_ ?_ ?_ hjmμ ?_ ?_ ?_
          · simp [m7, m20, Limits.Addr, abs_le]; omega
          · simp [m7, m20, Limits.Addr, abs_le]; omega
          · simp only [Expr.val, Op.eval, m7, m20]
            rw [show ((H : ℤ) + ((2 * x : ℕ) : ℤ) + ((1 : ℕ) : ℤ)).toNat = H + (2 * x + 1) by omega]
            exact hj3
          · simp only [Expr.val, Op.eval, m7, m20, toNat_natAdd]; exact hj2
          · simp
          · intro hlt
            have hlt' : g (2 * x + 1) < g (2 * x) := by
              rw [hg]; unfold kc cellsOf; rw [hj3, hj2, keyZ_fin, keyZ_fin]; exact hlt
            have hcv : c = 2 * x + 1 := by rw [hcdef, if_pos ⟨h2x', hlt'⟩]
            refine ends_set (by simp [m20, abs_le]; omega) (by simp <;> omega) ⟨rfl, ?_, ?_⟩
            · simp [m20, hcv]
            · intro y hy; simp [Function.update_of_ne hy]
          · intro hge
            have hcv : c = 2 * x := by
              rw [hcdef, if_neg]
              rintro ⟨-, h⟩
              rw [hg] at h; unfold kc cellsOf at h; rw [hj3, hj2, keyZ_fin, keyZ_fin] at h
              exact hge h
            exact ends_skip ⟨rfl, by dsimp only; rw [m20, hcv], fun _ _ => rfl⟩
        · intro hc2
          simp only [Cond.Holds, Expr.val, m20, m13] at hc2
          have hcv : c = 2 * x := by
            rw [hcdef, if_neg]; rintro ⟨h, -⟩; push_cast at hc2; omega
          exact ends_skip ⟨rfl, by dsimp only; rw [m20, hcv], fun _ _ => rfl⟩
      · rintro ⟨loc2, μ'⟩ ⟨hμ', n20, n_o⟩
        dsimp only at hμ' n20 n_o
        subst μ'
        have n18 : loc2 18 = x := by rw [n_o 18 (by omega), m18]
        have n7 : loc2 7 = H := by rw [n_o 7 (by omega), m7]
        obtain ⟨jc, hjc⟩ := heapAt_mem I sz S _ hheap c (by omega) hcs
        unfold cellsOf at hjc
        refine ends_seqSkip <| ends_ifLower (σ := ⟨loc2, μ⟩) hok jc jx ?_ ?_ ?_ ?_ hjmμ ?_ ?_ ?_
        · simp [n7, n20, Limits.Addr, abs_le]; omega
        · simp [n7, n18, Limits.Addr, abs_le]; omega
        · simp only [Expr.val, Op.eval, n7, n20, toNat_natAdd]; exact hjc
        · simp only [Expr.val, Op.eval, n7, n18, toNat_natAdd]; exact hjx
        · simp
        · intro hlt
          refine ends_setV ?_ (by simp <;> omega) ?_
          · simp [n7, n18, Limits.Addr, abs_le]; omega
          intro loc3 hloc3
          have p20 : loc3 20 = (c : ℤ) := by rw [hloc3, Function.update_of_ne (by omega), n20]
          have p18 : loc3 18 = x := by rw [hloc3, Function.update_of_ne (by omega), n18]
          have p7 : loc3 7 = H := by rw [hloc3, Function.update_of_ne (by omega), n7]
          have p21 : loc3 21 = μ (H + x) := by
            rw [hloc3, Function.update_self]; simp [n7, n18]
          refine ends_storeV ?_ ?_ ?_ (by simp <;> omega) ?_
          · simp [p7, p18, abs_le]; omega
          · simp [p7, p20, Limits.Addr, abs_le]; omega
          · simp [p7, p18, Limits.Addr]; omega
          intro μ1 hμ1
          refine ends_storeV ?_ (by simp <;> omega) ?_ (by simp <;> omega) ?_
          · simp [p7, p20, abs_le]; omega
          · simp [p7, p20, Limits.Addr]; omega
          intro μ2 hμ2
          have hμ2' : μ2 = Function.update (Function.update μ (H + x) (μ (H + c)))
              (H + c) (μ (H + x)) := by
            rw [hμ2, hμ1]; simp [p7, p18, p20, p21]
          have hcell : cellsOf H μ2 = swapF (cellsOf H μ) x c := by
            rw [hμ2']; exact cells_swap' H x c μ
          refine ends_setB (by simp <;> omega) (by simp <;> omega) ?_
          refine ends_skip ⟨c, ?_, ?_, ?_, ?_, ?_⟩
          · simp [p20]
          · intro z h1 h2 h3 h4
            dsimp only
            rw [Function.update_of_ne h1, hloc3, Function.update_of_ne h4, n_o z h3,
              mo z h3]
            exact hloc z h1 h2 h3 h4
          · intro a ha
            dsimp only
            rw [hμ2', Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            exact hfr a ha
          · dsimp only
            rw [hcell]
            exact heapAt_swap I sz S _ x c hx1 (by omega) (by omega) hcs hheap
          · left
            dsimp only
            rw [hcell, kc_swap, ← hg]
            refine ⟨by simp [hloc3, n_o, m19], downInv_step g sz x c hdn hcx hcs hmin ?_,
              by omega, ?_⟩
            · rw [hg]; unfold kc cellsOf; rw [hjc, hjx, keyZ_fin, keyZ_fin]; exact hlt
            · rw [log_child x c hx1 hcx]; omega
        · intro hge
          refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
          refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
          · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact n18
          · intro z h1 h2 h3 h4
            simp only [Function.update_of_ne h2]
            rw [n_o z h3, mo z h3]
            exact hloc z h1 h2 h3 h4
          · refine downInv_end g sz x hdn ?_
            intro i hi1 hi2 hi3
            refine le_trans ?_ (hmin i hi2 hi3)
            rw [hg]; unfold kc cellsOf; rw [hjc, hjx, keyZ_fin, keyZ_fin]; omega
    · intro hc1
      simp only [Cond.le, Cond.Holds, Expr.val, Op.eval, m20, m13] at hc1
      have h2x : sz < 2 * x := by push_cast at hc1; omega
      refine ends_set (by simp <;> omega) (by simp <;> omega) ?_
      refine ⟨x, ?_, ?_, hfr, hheap, Or.inr ⟨by simp, ?_⟩⟩
      · simp only [Function.update_of_ne (show (18 : ℕ) ≠ 19 by omega)]; exact m18
      · intro z h1 h2 h3 h4
        simp only [Function.update_of_ne h2]
        rw [mo z h3]
        exact hloc z h1 h2 h3 h4
      · refine downInv_end g sz x hdn ?_
        intro i hi1 hi2 hi3; omega
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l19, -⟩ | ⟨l19, hh⟩
    · exact absurd l19 (by simpa using hc)
    · exact ⟨hloc, hfr, hheap, hh⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Down

section -- Solutions.WIP_LM32H_JobDefs
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-! Program pieces of the heap phase. -/

def insL : List Stmt := [
  .set 16 (v 16 -' k 1), .set 17 (M (v 5 +' v 16)),
  increment 13, increment 15,
  .ite (v 15 =' v 1) (statements [increment 14, .set 15 (k 0)]) .skip,
  .store (v 7 +' v 13) (v 17), .set 18 (v 13),
  .set 19 (k 1), siftUp]

def evictL : List Stmt := [
  .set 18 (M (v 7 +' k 1)),
  .store (v 4 +' v 18) (jobField 1 (v 17) +' k 1),
  .store (v 7 +' k 1) (M (v 7 +' v 13)),
  .set 13 (v 13 -' k 1),
  .ite (v 15 =' k 0)
    (statements [.set 14 (v 14 -' k 1), .set 15 (v 1 -' k 1)])
    (.set 15 (v 15 -' k 1)),
  .set 18 (k 1), .set 19 (k 1), siftDown]

def capL : List Stmt := [
  .set 18 (v 14),
  .ite (k 0 <' v 15) (increment 18) .skip,
  .ite (v 9 <' v 18 *' v 11) (statements evictL) .skip]

def jobBody : Stmt := statements (insL ++ capL)

def scanLoop : Stmt :=
  .while (v 13 =' k 1)
      (.ite (v 12 <' v 2)
        (.ite (jobField 0 (M (v 5 +' v 12)) =' v 11) (increment 12) (.set 13 (k 0)))
        (.set 13 (k 0)))

def blockL : List Stmt := [
    .set 11 (jobField 0 (M (v 5 +' v 10))),
    .set 12 (v 10 +' k 1), .set 13 (k 1),
    scanLoop,
    .set 13 (k 0), .set 14 (k 0), .set 15 (k 0),
    .set 16 (v 12),
    .while (v 10 <' v 16) jobBody,
    .set 10 (v 12)]

theorem heapPhase_eq : heapPhase = [.set 10 (k 0), .while (v 10 <' v 2) (statements blockL),
    .set 0 (v 4)] := rfl

/-! State predicates. -/

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def Regs (loc : ℕ → ℤ) : Prop :=
  loc 1 = m ∧ loc 2 = I.n ∧ loc 4 = ((18 + 3 * I.n : ℕ) : ℤ) ∧
  loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) ∧ loc 7 = ((18 + 6 * I.n : ℕ) : ℤ) ∧
  loc 8 = ((19 + 7 * I.n : ℕ) : ℤ) ∧ loc 9 = dmax I

theorem regs_update (loc : ℕ → ℤ) (x : ℕ) (w : ℤ) (h : Regs I loc) (hx : 10 ≤ x) :
    Regs I (Function.update loc x w) := by
  obtain ⟨h1, h2, h4, h5, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [Function.update_of_ne (by omega)] <;> assumption

theorem regs_congr (loc loc' : ℕ → ℤ) (h : Regs I loc) (he : ∀ y, y < 10 → loc' y = loc y) :
    Regs I loc' := by
  obtain ⟨h1, h2, h4, h5, h7, h8, h9⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [he _ (by omega)] <;> assumption

/-- Memory outside the endpoint array and the heap. -/
def Fx (μB μ : ℕ → ℤ) : Prop :=
  ∀ a, (a < 18 + 3 * I.n ∨ (18 + 4 * I.n ≤ a ∧ a ≤ 18 + 6 * I.n) ∨ 18 + 7 * I.n < a) →
    μ a = μB a

def Static (π : List (Fin I.n)) (μ : ℕ → ℤ) : Prop :=
  JobMem I μ ∧ (∀ i (hi : i < π.length), μ (18 + 4 * I.n + i) = (((π[i]'hi : Fin I.n) : ℕ) : ℤ)) ∧
  (∀ i, 1 ≤ i → i ≤ I.n → μ (19 + 7 * I.n + i) = ((i / 2 : ℕ) : ℤ))

theorem static_of_fx (π : List (Fin I.n)) (hl : π.length = I.n) (μB μ : ℕ → ℤ)
    (hs : Static I π μB) (hf : Fx I μB μ) : Static I π μ := by
  obtain ⟨hj, hp, hq⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro j
    have := j.2
    rw [hf _ (Or.inl (by omega)), hf _ (Or.inl (by omega)), hf _ (Or.inl (by omega))]
    exact hj j
  · intro i hi
    rw [hf _ (Or.inr (Or.inl ⟨by omega, by omega⟩))]; exact hp i hi
  · intro i h1 h2
    rw [hf _ (Or.inr (Or.inr (by omega)))]; exact hq i h1 h2

theorem fx_trans (μ1 μ2 μ3 : ℕ → ℤ) (h1 : Fx I μ1 μ2) (h2 : Fx I μ2 μ3) : Fx I μ1 μ3 :=
  fun a ha => (h2 a ha).trans (h1 a ha)

def sOf (p0 : ℕ) (L : List (Fin I.n)) (t : ℕ) : Finset (Fin I.n) × (Fin I.n → ℕ) :=
  (L.take t).foldl (heapStep I p0) (∅, fun j => I.d j + 1)

theorem sOf_zero (p0 : ℕ) (L : List (Fin I.n)) : sOf I p0 L 0 = (∅, fun j => I.d j + 1) := by
  simp [sOf]

theorem sOf_succ (p0 : ℕ) (L : List (Fin I.n)) (t : ℕ) (ht : t < L.length) :
    sOf I p0 L (t + 1) = heapStep I p0 (sOf I p0 L t) L[t] := by
  unfold sOf
  rw [List.take_succ_eq_append_getElem ht, List.foldl_append]
  rfl

theorem sOf_full (p0 : ℕ) (L : List (Fin I.n)) :
    sOf I p0 L L.length = L.foldl (heapStep I p0) (∅, fun j => I.d j + 1) := by
  simp [sOf]

theorem notin_take (L : List (Fin I.n)) (hnd : L.Nodup) (t : ℕ) (ht : t < L.length) :
    L[t] ∉ L.take t := by
  have h := hnd.sublist (List.take_sublist (t + 1) L)
  rw [List.take_succ_eq_append_getElem ht, List.nodup_append] at h
  intro hm
  exact h.2.2 _ hm _ List.mem_cons_self rfl

theorem mem_take_succ (L : List (Fin I.n)) (t : ℕ) (ht : t < L.length) (j : Fin I.n) :
    j ∈ L.take (t + 1) ↔ j ∈ L.take t ∨ j = L[t] := by
  rw [List.take_succ_eq_append_getElem ht, List.mem_append, List.mem_singleton]

theorem card_le_n (S : Finset (Fin I.n)) : S.card ≤ I.n := by
  have := Finset.card_le_univ S; simpa using this

end

theorem dm_succ (sz m : ℕ) (hm : 1 ≤ m) :
    (sz % m + 1 = m → (sz + 1) / m = sz / m + 1 ∧ (sz + 1) % m = 0) ∧
    (sz % m + 1 ≠ m → (sz + 1) / m = sz / m ∧ (sz + 1) % m = sz % m + 1) := by
  have hdm := Nat.div_add_mod sz m
  have hlt := Nat.mod_lt sz (show 0 < m by omega)
  constructor
  · intro h
    rw [Nat.div_mod_unique (by omega)]
    constructor
    · rw [Nat.mul_add]; omega
    · omega
  · intro h
    rw [Nat.div_mod_unique (by omega)]
    constructor
    · omega
    · omega

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_JobDefs

section -- Solutions.WIP_LM32H_Insert
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem job_insert {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (loc μ : ℕ → ℤ)
    (u sz : ℕ) (S : Finset (Fin I.n)) (x : Fin I.n)
    (hR : Regs I loc) (l16 : loc 16 = u) (hu : 1 ≤ u) (hun : u ≤ I.n) (l13 : loc 13 = sz)
    (l14 : loc 14 = ((sz / m : ℕ) : ℤ)) (l15 : loc 15 = ((sz % m : ℕ) : ℤ))
    (hxμ : μ (18 + 4 * I.n + (u - 1)) = ((x : ℕ) : ℤ))
    (hheap : HeapAt I sz S (cellsOf (18 + 6 * I.n) μ))
    (hh : IsHeap (kc I (cellsOf (18 + 6 * I.n) μ)) sz)
    (hxS : x ∉ S) (hszn : sz + 1 ≤ I.n) (hjm : JobMem I μ)
    (hpar : ∀ i, 1 ≤ i → i ≤ I.n → μ (19 + 7 * I.n + i) = ((i / 2 : ℕ) : ℤ)) :
    Ends lim P d (statements insL) ⟨loc, μ⟩ (100 + (Nat.log 2 I.n + 1) * 104 + 4) (fun σ =>
      (∀ y, y < 13 ∨ 21 < y → σ.loc y = loc y) ∧ σ.loc 16 = ((u - 1 : ℕ) : ℤ) ∧
      σ.loc 17 = ((x : ℕ) : ℤ) ∧
      σ.loc 13 = ((sz + 1 : ℕ) : ℤ) ∧ σ.loc 14 = (((sz + 1) / m : ℕ) : ℤ) ∧
      σ.loc 15 = (((sz + 1) % m : ℕ) : ℤ) ∧
      HeapAt I (sz + 1) (insert x S) (cellsOf (18 + 6 * I.n) σ.mem) ∧
      IsHeap (kc I (cellsOf (18 + 6 * I.n) σ.mem)) (sz + 1) ∧
      ∀ a, (a ≤ 18 + 6 * I.n ∨ 18 + 7 * I.n < a) → σ.mem a = μ a) := by
  have hw := hok.hw
  have hsp := hok.space
  have hm := hok.hm
  have hmn := hok.mn
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  obtain ⟨l1, l2, l4, l5, l7, l8, l9⟩ := hR
  simp only [insL, statements_cons, statements_nil]
  -- set 16
  refine ends_setV (by simp [l16, abs_le]; omega) (by simp <;> omega) ?_
  intro loc1 hloc1
  have a16 : loc1 16 = ((u - 1 : ℕ) : ℤ) := by
    rw [hloc1, Function.update_self]; simp [l16]; omega
  have a_o : ∀ y, y ≠ 16 → loc1 y = loc y := fun y hy => by
    rw [hloc1, Function.update_of_ne hy]
  -- set 17
  refine ends_setV ?_ (by simp <;> omega) ?_
  · simp [a_o 5 (by omega), a16, l5, Limits.Addr, abs_le]; omega
  intro loc2 hloc2
  have b17 : loc2 17 = ((x : ℕ) : ℤ) := by
    rw [hloc2, Function.update_self]
    simp only [Expr.val, Op.eval, a_o 5 (by omega), a16, l5, toNat_natAdd]
    exact hxμ
  have b_o : ∀ y, y ≠ 16 → y ≠ 17 → loc2 y = loc y := fun y h1 h2 => by
    rw [hloc2, Function.update_of_ne h2, a_o y h1]
  have b16 : loc2 16 = ((u - 1 : ℕ) : ℤ) := by rw [hloc2, Function.update_of_ne (by omega), a16]
  -- increment 13
  unfold increment
  refine ends_setV (by simp [b_o 13 (by omega) (by omega), l13, abs_le]; omega) (by simp <;> omega) ?_
  intro loc3 hloc3
  -- increment 15
  refine ends_setV ?_ (by simp <;> omega) ?_
  · simp [hloc3, Function.update_apply, b_o 15 (by omega) (by omega), l15, abs_le]
    have := Nat.mod_lt sz (show 0 < m by omega)
    omega
  intro loc4 hloc4
  have c13 : loc4 13 = ((sz + 1 : ℕ) : ℤ) := by
    simp [hloc4, hloc3, Function.update_apply, b_o 13 (by omega) (by omega), l13]
  have c15 : loc4 15 = ((sz % m + 1 : ℕ) : ℤ) := by
    simp [hloc4, Function.update_apply, hloc3, b_o 15 (by omega) (by omega), l15]
  have c14 : loc4 14 = ((sz / m : ℕ) : ℤ) := by
    simp [hloc4, Function.update_apply, hloc3, b_o 14 (by omega) (by omega), l14]
  have c1 : loc4 1 = m := by
    simp [hloc4, Function.update_apply, hloc3, b_o 1 (by omega) (by omega), l1]
  have c_o : ∀ y, y ≠ 13 → y ≠ 15 → loc4 y = loc2 y := fun y h1 h2 => by
    simp [hloc4, Function.update_apply, hloc3, h1, h2]
  obtain ⟨dA, dB⟩ := dm_succ sz m hm
  have hmlt := Nat.mod_lt sz (show 0 < m by omega)
  refine ends_seqB 20 (R := fun σ => σ.mem = μ ∧ σ.loc 14 = (((sz + 1) / m : ℕ) : ℤ) ∧
      σ.loc 15 = (((sz + 1) % m : ℕ) : ℤ) ∧ ∀ y, y ≠ 14 → y ≠ 15 → σ.loc y = loc4 y)
    ?_ ?_ (by simp <;> omega)
  · refine ends_iteB (by simp <;> omega) (by simp <;> omega) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, c15, c1] at hc
      have he : sz % m + 1 = m := by exact_mod_cast hc
      obtain ⟨q1, q2⟩ := dA he
      obtain ⟨q, hq⟩ : ∃ q, q = sz / m := ⟨_, rfl⟩
      have hqs : q ≤ sz := hq ▸ Nat.div_le_self sz m
      rw [← hq] at c14 q1
      refine ends_setV (by simp [c14, abs_le]; omega) (by simp) ?_
      intro loc5 hloc5
      refine ends_setV (by simp <;> omega) (by simp <;> omega) ?_
      intro loc6 hloc6
      refine ends_skip ⟨rfl, ?_, ?_, ?_⟩
      · simp [hloc6, hloc5, Function.update_apply, c14, q1]
      · simp [hloc6, q2]
      · intro y h1 h2; simp [hloc6, hloc5, Function.update_apply, h1, h2]
    · intro hc
      simp only [Cond.Holds, Expr.val, c15, c1] at hc
      have he : sz % m + 1 ≠ m := by intro h; apply hc; exact_mod_cast h
      obtain ⟨q1, q2⟩ := dB he
      exact ends_skip ⟨rfl, by dsimp only; rw [c14, q1], by dsimp only; rw [c15, q2], fun _ _ _ => rfl⟩
  rintro ⟨loc5, μ5⟩ ⟨hμ5, d14, d15, d_o⟩
  dsimp only at hμ5 d14 d15 d_o
  subst μ5
  have d13 : loc5 13 = ((sz + 1 : ℕ) : ℤ) := by rw [d_o 13 (by omega) (by omega), c13]
  have d17 : loc5 17 = ((x : ℕ) : ℤ) := by
    rw [d_o 17 (by omega) (by omega), c_o 17 (by omega) (by omega), b17]
  have d7 : loc5 7 = ((18 + 6 * I.n : ℕ) : ℤ) := by
    rw [d_o 7 (by omega) (by omega), c_o 7 (by omega) (by omega), b_o 7 (by omega) (by omega), l7]
  -- store
  refine ends_storeV ?_ (by simp <;> omega) ?_ (by simp <;> omega) ?_
  · simp [d7, d13, abs_le]; omega
  · simp [d7, d13, Limits.Addr]; omega
  intro μ6 hμ6
  have hμ6' : μ6 = Function.update μ (18 + 6 * I.n + (sz + 1)) ((x : ℕ) : ℤ) := by
    rw [hμ6]; simp [d7, d13, d17]; congr 1
  refine ends_setV (by simp <;> omega) (by simp <;> omega) ?_
  intro loc7 hloc7
  refine ends_setV (by simp <;> omega) (by simp <;> omega) ?_
  intro loc8 hloc8
  have e18 : loc8 18 = ((sz + 1 : ℕ) : ℤ) := by simp [hloc8, hloc7, d13]
  have e19 : loc8 19 = 1 := by simp [hloc8]
  have e_o : ∀ y, y ≠ 18 → y ≠ 19 → loc8 y = loc5 y := fun y h1 h2 => by
    simp [hloc8, hloc7, Function.update_apply, h1, h2]
  have hcell : cellsOf (18 + 6 * I.n) μ6 =
      Function.update (cellsOf (18 + 6 * I.n) μ) (sz + 1) ((x : ℕ) : ℤ) := by
    rw [hμ6']; exact cells_update_heap _ _ _ _
  have hheap6 : HeapAt I (sz + 1) (insert x S) (cellsOf (18 + 6 * I.n) μ6) := by
    rw [hcell]; exact heapAt_insert I sz S _ x hxS hheap
  have hup : UpInv (kc I (cellsOf (18 + 6 * I.n) μ6)) (sz + 1) (sz + 1) := by
    apply upInv_start
    apply isHeap_congr _ _ sz hh
    intro i h1 h2
    rw [hcell, kc_update, Function.update_of_ne (by omega)]
  have hjm6 : JobMem I μ6 := by
    intro j; have := hjm j; have := j.2
    rw [hμ6', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
    exact hjm j
  have hpar6 : ∀ i, 1 ≤ i → i ≤ I.n → μ6 (18 + 6 * I.n + I.n + 1 + i) = ((i / 2 : ℕ) : ℤ) := by
    intro i h1 h2
    rw [hμ6', Function.update_of_ne (by omega), show 18 + 6 * I.n + I.n + 1 + i =
      19 + 7 * I.n + i by omega]
    exact hpar i h1 h2
  have hlog : Nat.log 2 (sz + 1) ≤ Nat.log 2 I.n := Nat.log_mono_right hszn
  refine ends_seqSkip (ends_mono (siftUp_spec I hok (18 + 6 * I.n) (18 + 6 * I.n + I.n + 1)
    (sz + 1) (insert x S) loc8 μ6 rfl (by omega) hszn (by omega)
    (by rw [e_o 7 (by omega) (by omega), d7]) (by
      rw [e_o 8 (by omega) (by omega), d_o 8 (by omega) (by omega), c_o 8 (by omega) (by omega),
        b_o 8 (by omega) (by omega), l8]; push_cast; ring)
    hjm6 hpar6 (Nat.log 2 (sz + 1) + 1) ⟨loc8, μ6⟩
    ⟨sz + 1, e18, fun _ _ _ _ _ => rfl, fun _ _ => rfl, hheap6, Or.inl ⟨e19, hup, le_rfl⟩⟩)
    (by simp; have := Nat.mul_le_mul_right 104 (Nat.succ_le_succ hlog); omega) ?_)
  rintro ⟨loc9, μ9⟩ ⟨f_o, f_m, f_heap, f_h⟩
  dsimp only at f_o f_m f_heap f_h
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, f_heap, f_h, ?_⟩
  · intro y hy
    rw [f_o y (by omega) (by omega) (by omega) (by omega), e_o y (by omega) (by omega),
      d_o y (by omega) (by omega), c_o y (by omega) (by omega), b_o y (by omega) (by omega)]
  · rw [f_o 16 (by omega) (by omega) (by omega) (by omega), e_o 16 (by omega) (by omega),
      d_o 16 (by omega) (by omega), c_o 16 (by omega) (by omega), b16]
  · rw [f_o 17 (by omega) (by omega) (by omega) (by omega), e_o 17 (by omega) (by omega), d17]
  · rw [f_o 13 (by omega) (by omega) (by omega) (by omega), e_o 13 (by omega) (by omega), d13]
  · rw [f_o 14 (by omega) (by omega) (by omega) (by omega), e_o 14 (by omega) (by omega), d14]
  · rw [f_o 15 (by omega) (by omega) (by omega) (by omega), e_o 15 (by omega) (by omega), d15]
  · intro a ha
    rw [f_m a (by omega), hμ6', Function.update_of_ne (by omega)]

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Insert

section -- Solutions.WIP_LM32H_Cap
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem job_cap {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (loc μ : ℕ → ℤ)
    (sz p0 : ℕ) (S : Finset (Fin I.n)) (x : Fin I.n) (s2 : Fin I.n → ℕ)
    (hp0 : 1 ≤ p0) (hp0d : p0 ≤ dmax I)
    (hR : Regs I loc) (l11 : loc 11 = p0) (l17 : loc 17 = ((x : ℕ) : ℤ))
    (l13 : loc 13 = ((sz + 1 : ℕ) : ℤ)) (l14 : loc 14 = (((sz + 1) / m : ℕ) : ℤ))
    (l15 : loc 15 = (((sz + 1) % m : ℕ) : ℤ))
    (hheap : HeapAt I (sz + 1) (insert x S) (cellsOf (18 + 6 * I.n) μ))
    (hh : IsHeap (kc I (cellsOf (18 + 6 * I.n) μ)) (sz + 1))
    (hszn : sz + 1 ≤ I.n) (hjm : JobMem I μ) :
    Ends lim P d (statements capL) ⟨loc, μ⟩ (200 + (Nat.log 2 I.n + 1) * 204 + 4) (fun σ =>
      (∀ y, y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → σ.loc y = loc y) ∧
      σ.loc 13 = (((heapStep I p0 (S, s2) x).1.card : ℕ) : ℤ) ∧
      σ.loc 14 = (((heapStep I p0 (S, s2) x).1.card / m : ℕ) : ℤ) ∧
      σ.loc 15 = (((heapStep I p0 (S, s2) x).1.card % m : ℕ) : ℤ) ∧
      HeapAt I (heapStep I p0 (S, s2) x).1.card (heapStep I p0 (S, s2) x).1
        (cellsOf (18 + 6 * I.n) σ.mem) ∧
      IsHeap (kc I (cellsOf (18 + 6 * I.n) σ.mem)) (heapStep I p0 (S, s2) x).1.card ∧
      (∀ a, (a < 18 + 3 * I.n ∨ (18 + 4 * I.n ≤ a ∧ a ≤ 18 + 6 * I.n) ∨ 18 + 7 * I.n < a) →
        σ.mem a = μ a) ∧
      (∀ j : Fin I.n, j ∈ insert x S → j ∉ (heapStep I p0 (S, s2) x).1 →
        σ.mem (18 + 3 * I.n + j) = (heapStep I p0 (S, s2) x).2 j) ∧
      (∀ j : Fin I.n, (j ∈ (heapStep I p0 (S, s2) x).1 ∨ j ∉ insert x S) →
        σ.mem (18 + 3 * I.n + j) = μ (18 + 3 * I.n + j)) ∧
      (∀ j : Fin I.n, j ∉ insert x S → (heapStep I p0 (S, s2) x).2 j = s2 j) ∧
      (heapStep I p0 (S, s2) x).1 ⊆ insert x S) := by
  have hw := hok.hw
  have hsp := hok.space
  have hm := hok.hm
  have hmn := hok.mn
  have hnd := hok.nd
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  obtain ⟨l1, l2, l4, l5, l7, l8, l9⟩ := hR
  obtain ⟨q, hq⟩ : ∃ q, q = (sz + 1) / m := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (sz + 1) % m := ⟨_, rfl⟩
  rw [← hq] at l14
  rw [← hr] at l15
  have hdm : r + m * q = sz + 1 := by rw [hq, hr]; exact Nat.mod_add_div _ _
  have hrm : r < m := by rw [hr]; exact Nat.mod_lt _ (by omega)
  have hqs : q ≤ sz + 1 := by nlinarith
  set cc := q + (if 0 < r then 1 else 0) with hcc
  have hccs : cc ≤ sz + 1 := by
    rw [hcc]; split_ifs with h
    · nlinarith
    · omega
  have hcap : kappa I p0 < (insert x S).card ↔ dmax I < cc * p0 := by
    have hc : (insert x S).card = sz + 1 := hheap.2.2.2
    rw [hc, hcc, hq, hr]; unfold kappa
    exact cap_iff m p0 (dmax I) (sz + 1) hm hp0
  simp only [capL, statements_cons, statements_nil]
  refine ends_setV (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_
  intro loc1 hloc1
  have a18 : loc1 18 = (q : ℤ) := by rw [hloc1]; simp [l14]
  have a_o : ∀ y, y ≠ 18 → loc1 y = loc y := fun y hy => by rw [hloc1, Function.update_of_ne hy]
  refine ends_seqB 10 (R := fun σ => σ.mem = μ ∧ σ.loc 18 = (cc : ℤ) ∧
      ∀ y, y ≠ 18 → σ.loc y = loc1 y) ?_ ?_ (by simp <;> omega)
  · refine ends_iteB (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_ ?_
    · intro hc
      simp only [Cond.Holds, Expr.val, a_o 15 (by omega), l15] at hc
      have hr0 : 0 < r := by exact_mod_cast hc
      unfold increment
      refine ends_set (by simp [a18, abs_le]; omega) (by simp [jobField_cost] <;> omega) ⟨rfl, ?_, ?_⟩
      · simp [a18, hcc, hr0]
      · intro y hy; simp [Function.update_of_ne hy]
    · intro hc
      simp only [Cond.Holds, Expr.val, a_o 15 (by omega), l15] at hc
      have hr0 : ¬ 0 < r := by intro h; exact hc (by exact_mod_cast h)
      exact ends_skip ⟨rfl, by dsimp only; rw [a18, hcc, if_neg hr0]; simp, fun _ _ => rfl⟩
  rintro ⟨loc2, μ2⟩ ⟨hμ2, b18, b_o⟩
  dsimp only at hμ2 b18 b_o
  subst μ2
  have b9 : loc2 9 = dmax I := by rw [b_o 9 (by omega), a_o 9 (by omega), l9]
  have b11 : loc2 11 = p0 := by rw [b_o 11 (by omega), a_o 11 (by omega), l11]
  have hprod : ((cc : ℤ) * (p0 : ℤ)) ≤ lim.word := by
    have h1 : (cc : ℤ) ≤ I.n := by exact_mod_cast (le_trans hccs hszn)
    have h2 : (p0 : ℤ) ≤ dmax I := by exact_mod_cast hp0d
    have : (cc : ℤ) * p0 ≤ ((I.n : ℤ) + 1) * ((dmax I : ℤ) + 1) := by
      apply mul_le_mul <;> omega
    omega
  have hcc0 : (0 : ℤ) ≤ (cc : ℤ) * (p0 : ℤ) := by positivity
  refine ends_seqSkip (ends_iteB (by simp [b18, b11, b9, abs_le]; omega) (by simp [jobField_cost] <;> omega) ?_ ?_)
  · -- eviction
    intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, b18, b11, b9] at hc
    have hk : kappa I p0 < (insert x S).card := hcap.2 (by exact_mod_cast hc)
    obtain ⟨root, hroot⟩ := heapAt_mem I (sz + 1) (insert x S) _ hheap 1 le_rfl (by omega)
    have hlow : lowOf I (insert x S) x = root := root_low I (sz + 1) (insert x S) _ root
      (by omega) hroot hheap hh x
    have hstep : heapStep I p0 (S, s2) x = ((insert x S).erase root,
        Function.update s2 root (I.d x + 1)) := by
      rw [heapStep_eq, if_pos hk, hlow]
    rw [hstep]
    have hrootS : root ∈ insert x S := (hheap.2.2.1 root).2 ⟨1, le_rfl, by omega, hroot⟩
    have hcard : ((insert x S).erase root).card = sz := by
      rw [Finset.card_erase_of_mem hrootS, hheap.2.2.2]; rfl
    rw [hcard]
    unfold cellsOf at hroot
    simp only [evictL, statements_cons, statements_nil]
    refine ends_setV (by simp [b_o 7 (by omega), a_o 7 (by omega), l7, Limits.Addr, abs_le]; omega)
      (by simp [jobField_cost] <;> omega) ?_
    intro loc3 hloc3
    have c18 : loc3 18 = ((root : ℕ) : ℤ) := by
      rw [hloc3, Function.update_self]
      simp only [Expr.val, Op.eval, b_o 7 (by omega), a_o 7 (by omega), l7, toNat_natAdd]
      exact hroot
    have c_o : ∀ y, y ≠ 18 → loc3 y = loc y := fun y hy => by
      rw [hloc3, Function.update_of_ne hy, b_o y hy, a_o y hy]
    have hrt := root.2
    have hxd := (hjm x).2.1
    have hdx : (I.d x : ℤ) ≤ dmax I := hok.dd x
    refine ends_storeV (by simp [c_o 4 (by omega), l4, c18, abs_le]; omega) ?_
      (by simp [c_o 4 (by omega), l4, c18, Limits.Addr]; omega) (by simp [jobField_cost] <;> omega) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval]
      refine ⟨jobField_safe hok 1 (v 17) _ x x.2 (by omega) (by simp [jobField_cost] <;> omega) (by
        simp [c_o 17 (by omega), l17]), by simp; omega, ?_⟩
      rw [jobField_val 1 (v 17) _ x (by simp [c_o 17 (by omega), l17])]
      simp only [hxd, abs_le]; push_cast; omega
    intro μ1 hμ1
    have hμ1' : μ1 = Function.update μ (18 + 3 * I.n + root) ((I.d x : ℤ) + 1) := by
      rw [hμ1]
      have := jobField_val 1 (v 17) ⟨loc3, μ⟩ x (by simp [c_o 17 (by omega), l17])
      simp only [Expr.val, Op.eval] at this ⊢
      rw [this, hxd, c_o 4 (by omega), l4, c18, toNat_natAdd]; simp
    have hc1 : cellsOf (18 + 6 * I.n) μ1 = cellsOf (18 + 6 * I.n) μ := by
      rw [hμ1']; exact cells_update_low _ _ _ _ (by omega)
    refine ends_storeV (by simp [c_o 7 (by omega), l7, abs_le]; omega)
      (by simp [c_o 7 (by omega), c_o 13 (by omega), l7, l13, Limits.Addr, abs_le]; omega)
      (by simp [c_o 7 (by omega), l7, Limits.Addr]; omega) (by simp [jobField_cost] <;> omega) ?_
    intro μ3 hμ3
    have hμ3' : μ3 = Function.update μ1 (18 + 6 * I.n + 1)
        (cellsOf (18 + 6 * I.n) μ (sz + 1)) := by
      rw [hμ3]; simp only [Expr.val, Op.eval, c_o 7 (by omega), c_o 13 (by omega), l7, l13]
      rw [toNat_natAdd, toNat_natAdd, ← hc1]; rfl
    have hc3 : cellsOf (18 + 6 * I.n) μ3 =
        Function.update (cellsOf (18 + 6 * I.n) μ) 1 (cellsOf (18 + 6 * I.n) μ (sz + 1)) := by
      rw [hμ3', cells_update_heap, hc1]
    refine ends_setV (by simp [c_o 13 (by omega), l13, abs_le]; omega) (by simp [jobField_cost] <;> omega) ?_
    intro loc4 hloc4
    have d13 : loc4 13 = (sz : ℤ) := by simp [hloc4, c_o 13 (by omega), l13]
    have d_o : ∀ y, y ≠ 13 → loc4 y = loc3 y := fun y hy => by
      rw [hloc4, Function.update_of_ne hy]
    obtain ⟨dA, dB⟩ := dm_succ sz m hm
    have hsm := Nat.mod_lt sz (show 0 < m by omega)
    refine ends_seqB 20 (R := fun σ => σ.mem = μ3 ∧ σ.loc 14 = ((sz / m : ℕ) : ℤ) ∧
        σ.loc 15 = ((sz % m : ℕ) : ℤ) ∧ ∀ y, y ≠ 14 → y ≠ 15 → σ.loc y = loc4 y)
      ?_ ?_ (by simp [jobField_cost] <;> omega)
    · refine ends_iteB (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_ ?_
      · intro hc
        simp only [Cond.Holds, Expr.val, d_o 15 (by omega), c_o 15 (by omega), l15] at hc
        have hr0 : r = 0 := by exact_mod_cast hc
        have he : sz % m + 1 = m := by
          by_contra hne; have := (dB hne).2; rw [← hr] at this; omega
        have hq1 := (dA he).1
        rw [← hq] at hq1
        refine ends_setV (by simp [d_o 14 (by omega), c_o 14 (by omega), l14, abs_le]; omega)
          (by simp [jobField_cost] <;> omega) ?_
        intro loc5 hloc5
        refine ends_setV (by simp [hloc5, d_o 1 (by omega), c_o 1 (by omega), l1, abs_le]; omega)
          (by simp [jobField_cost] <;> omega) ?_
        intro loc6 hloc6
        refine ends_skip ⟨rfl, ?_, ?_, ?_⟩
        · simp [hloc6, hloc5, d_o 14 (by omega), c_o 14 (by omega), l14]; omega
        · simp [hloc6, hloc5, Function.update_apply, d_o 1 (by omega), c_o 1 (by omega), l1]
          omega
        · intro y h1 h2; simp [hloc6, hloc5, Function.update_apply, h1, h2]
      · intro hc
        simp only [Cond.Holds, Expr.val, d_o 15 (by omega), c_o 15 (by omega), l15] at hc
        have hr0 : r ≠ 0 := by intro h; exact hc (by exact_mod_cast h)
        have he : sz % m + 1 ≠ m := by
          intro he; have := (dA he).2; rw [← hr] at this; omega
        obtain ⟨hq1, hr1⟩ := dB he
        rw [← hq] at hq1; rw [← hr] at hr1
        refine ends_set (by simp [d_o 15 (by omega), c_o 15 (by omega), l15, abs_le]; omega)
          (by simp [jobField_cost] <;> omega) ⟨rfl, ?_, ?_, ?_⟩
        · simp [d_o 14 (by omega), c_o 14 (by omega), l14, hq1]
        · simp [d_o 15 (by omega), c_o 15 (by omega), l15]; omega
        · intro y h1 h2; simp [Function.update_of_ne h2]
    rintro ⟨loc5, μ5⟩ ⟨hμ5, e14, e15, e_o⟩
    dsimp only at hμ5 e14 e15 e_o
    subst μ5
    refine ends_setV (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_
    intro loc6 hloc6
    refine ends_setV (by simp [jobField_cost] <;> omega) (by simp [jobField_cost] <;> omega) ?_
    intro loc7 hloc7
    have f_o : ∀ y, y ≠ 18 → y ≠ 19 → loc7 y = loc5 y := fun y h1 h2 => by
      simp [hloc7, hloc6, Function.update_apply, h1, h2]
    have f13 : loc7 13 = sz := by
      rw [f_o 13 (by omega) (by omega), e_o 13 (by omega) (by omega), d13]
    have f7 : loc7 7 = ((18 + 6 * I.n : ℕ) : ℤ) := by
      rw [f_o 7 (by omega) (by omega), e_o 7 (by omega) (by omega), d_o 7 (by omega),
        c_o 7 (by omega), l7]
    have hheap3 : HeapAt I sz ((insert x S).erase root) (cellsOf (18 + 6 * I.n) μ3) := by
      rw [hc3]
      have := heapAt_evict I (sz + 1) (insert x S) _ root (by omega) hroot hheap
      simpa using this
    have hdown : DownInv (kc I (cellsOf (18 + 6 * I.n) μ3)) sz 1 := by
      apply downInv_start _ _ sz (isHeap_mono _ _ _ hh (by omega))
      intro i hi
      rw [hc3, kc_update, Function.update_of_ne (by omega)]
    have hjm3 : JobMem I μ3 := by
      intro j; have := j.2
      rw [hμ3', hμ1', Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      exact hjm j
    have hlog : Nat.log 2 sz ≤ Nat.log 2 I.n := Nat.log_mono_right (by omega)
    refine ends_seqSkip (ends_mono (siftDown_spec I hok (18 + 6 * I.n) (18 + 6 * I.n + I.n + 1)
      sz ((insert x S).erase root) loc7 μ3 rfl (by omega) (by omega) (by omega) f7
      (by rw [f13]) hjm3 (Nat.log 2 sz + 1) ⟨loc7, μ3⟩
      ⟨1, by simp [hloc7, hloc6], fun _ _ _ _ _ => rfl, fun _ _ => rfl, hheap3,
        Or.inl ⟨by simp [hloc7], hdown, by omega, by simp⟩⟩)
      (by simp [jobField_cost]; have := Nat.mul_le_mul_right 204 (Nat.succ_le_succ hlog); omega) ?_)
    rintro ⟨loc8, μ8⟩ ⟨g_o, g_m, g_heap, g_h⟩
    dsimp only at g_o g_m g_heap g_h
    dsimp only
    have hroot_ne : ∀ j : Fin I.n, j ≠ root → (18 + 3 * I.n + (j : ℕ)) ≠ 18 + 3 * I.n + root := by
      intro j hj h; apply hj; ext; omega
    refine ⟨?_, ?_, ?_, ?_, g_heap, g_h, ?_, ?_, ?_, ?_, Finset.erase_subset _ _⟩
    · intro y y1 y2 y3 y4 y5 y6 y7
      rw [g_o y (by omega) (by omega) (by omega) (by omega), f_o y (by omega) (by omega),
        e_o y (by omega) (by omega), d_o y (by omega), c_o y (by omega)]
    · rw [g_o 13 (by omega) (by omega) (by omega) (by omega), f13]
    · rw [g_o 14 (by omega) (by omega) (by omega) (by omega), f_o 14 (by omega) (by omega), e14]
    · rw [g_o 15 (by omega) (by omega) (by omega) (by omega), f_o 15 (by omega) (by omega), e15]
    · intro a ha
      rw [g_m a (by omega), hμ3', hμ1', Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    · intro j hj hj'
      have : j = root := by
        by_contra hne; exact hj' (Finset.mem_erase.2 ⟨hne, hj⟩)
      subst this
      rw [g_m _ (by omega), hμ3', hμ1', Function.update_of_ne (by omega),
        Function.update_self, Function.update_self]
      push_cast; ring
    · intro j hj
      have hne : j ≠ root := by
        rcases hj with hj | hj
        · exact Finset.ne_of_mem_erase hj
        · rintro rfl; exact hj hrootS
      rw [g_m _ (by omega), hμ3', hμ1', Function.update_of_ne (by omega),
        Function.update_of_ne (hroot_ne j hne)]
    · intro j hj
      have hne : j ≠ root := by rintro rfl; exact hj hrootS
      simp [Function.update_of_ne hne]
  · -- no eviction
    intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, b18, b11, b9] at hc
    have hk : ¬ kappa I p0 < (insert x S).card := fun h => hc (by exact_mod_cast hcap.1 h)
    have hstep : heapStep I p0 (S, s2) x = (insert x S, s2) := by
      rw [heapStep_eq, if_neg hk]
    rw [hstep, hheap.2.2.2]
    refine ends_skip ?_
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, hheap, hh, fun _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ => rfl,
      subset_refl _⟩
    · intro y y1 y2 y3 y4 y5 y6 y7; rw [b_o y (by omega), a_o y (by omega)]
    · rw [b_o 13 (by omega), a_o 13 (by omega), l13]
    · rw [b_o 14 (by omega), a_o 14 (by omega), l14, hq]
    · rw [b_o 15 (by omega), a_o 15 (by omega), l15, hr]
    · intro j hj hj'; exact absurd hj hj'

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Cap

section -- Solutions.WIP_LM32H_JobLoop
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def JobInv (L : List (Fin I.n)) (a b p0 : ℕ) (μB : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ u, r = u - a ∧ a ≤ u ∧ u ≤ b ∧ σ.loc 16 = u ∧ Regs I σ.loc ∧ σ.loc 10 = a ∧
    σ.loc 11 = p0 ∧ σ.loc 12 = b ∧
    σ.loc 13 = (((sOf I p0 L (b - u)).1.card : ℕ) : ℤ) ∧
    σ.loc 14 = (((sOf I p0 L (b - u)).1.card / m : ℕ) : ℤ) ∧
    σ.loc 15 = (((sOf I p0 L (b - u)).1.card % m : ℕ) : ℤ) ∧
    HeapAt I (sOf I p0 L (b - u)).1.card (sOf I p0 L (b - u)).1 (cellsOf (18 + 6 * I.n) σ.mem) ∧
    IsHeap (kc I (cellsOf (18 + 6 * I.n) σ.mem)) (sOf I p0 L (b - u)).1.card ∧
    (∀ j ∈ (sOf I p0 L (b - u)).1, j ∈ L.take (b - u)) ∧ Fx I μB σ.mem ∧
    ∀ j : Fin I.n, σ.mem (18 + 3 * I.n + j) =
      if j ∈ L.take (b - u) ∧ j ∉ (sOf I p0 L (b - u)).1 then
        (((sOf I p0 L (b - u)).2 j : ℕ) : ℤ) else μB (18 + 3 * I.n + j)

end

variable {lim : Limits} {P : Program} {d : ℕ}

def jobCost (n : ℕ) : ℕ := (100 + (Nat.log 2 n + 1) * 104 + 4) + (200 + (Nat.log 2 n + 1) * 204 + 4)

theorem job_loop {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (π : List (Fin I.n))
    (hl : π.length = I.n) (L : List (Fin I.n)) (a b p0 : ℕ) (μB : ℕ → ℤ)
    (hst : Static I π μB) (hLlen : L.length = b - a)
    (hLπ : ∀ t (ht : t < L.length) (h' : b - 1 - t < π.length), L[t] = π[b - 1 - t])
    (hLnd : L.Nodup) (hb : b ≤ I.n) (hp0 : 1 ≤ p0) (hp0d : p0 ≤ dmax I) :
    ∀ r σ, JobInv I L a b p0 μB r σ →
      Ends lim P d (.while (v 10 <' v 16) jobBody) σ (r * (3 + 1 + jobCost I.n) + 3 + 1)
        (JobInv I L a b p0 μB 0) := by
  apply ends_while (JobInv I L a b p0 μB) (jobCost I.n)
  rintro r ⟨loc, μ⟩ ⟨u, hr, hau, hub, l16, hR, l10, l11, l12, l13, l14, l15, hheap, hh, hsub,
    hfx, hend⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l16] at hc
    have hau' : a < u := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    set t := b - u with ht
    have htL : t < L.length := by omega
    set s := sOf I p0 L t with hs
    set x := L[t] with hx
    have hstμ := static_of_fx I π hl μB μ hst hfx
    obtain ⟨hjm, hπμ, hpar⟩ := hstμ
    have hxμ : μ (18 + 4 * I.n + (u - 1)) = ((x : ℕ) : ℤ) := by
      have h1 : u - 1 < π.length := by omega
      rw [hπμ (u - 1) h1, hx, hLπ t htL (by omega)]
      congr 3; omega
    have hxS : x ∉ s.1 := fun h => notin_take I L hLnd t htL (hsub x h)
    have hcardn : s.1.card + 1 ≤ I.n := by
      have := card_le_n I (insert x s.1)
      rwa [Finset.card_insert_of_notMem hxS] at this
    unfold jobBody
    apply ends_statements_append
    refine ends_mono (job_insert I hok loc μ u s.1.card s.1 x hR l16 (by omega) (by omega) l13 l14
      l15 hxμ hheap hh hxS hcardn hjm hpar) le_rfl ?_
    rintro ⟨loc1, μ1⟩ ⟨i_o, i16, i17, i13, i14, i15, iheap, ih, imem⟩
    dsimp only at i_o i16 i17 i13 i14 i15 iheap ih imem
    have hR1 : Regs I loc1 := regs_congr I loc loc1 hR (fun y hy => i_o y (by omega))
    have hjm1 : JobMem I μ1 := by
      intro j; have := j.2
      rw [imem _ (by omega), imem _ (by omega), imem _ (by omega)]; exact hjm j
    refine ends_mono (job_cap I hok loc1 μ1 s.1.card p0 s.1 x s.2 hp0 hp0d hR1
      (by rw [i_o 11 (by omega), l11]) i17 i13 i14 i15 iheap ih hcardn hjm1) le_rfl ?_
    rintro ⟨loc2, μ2⟩ ⟨c_o, c13, c14, c15, cheap, ch, cfr, cev, ckeep, cs2, csub⟩
    dsimp only at c_o c13 c14 c15 cheap ch cfr cev ckeep cs2 csub
    have hs' : sOf I p0 L (b - (u - 1)) = heapStep I p0 (s.1, s.2) x := by
      rw [show b - (u - 1) = t + 1 by omega, sOf_succ I p0 L t htL]
    have hmt : ∀ j, j ∈ L.take (b - (u - 1)) ↔ j ∈ L.take t ∨ j = x := by
      intro j; rw [show b - (u - 1) = t + 1 by omega]; exact mem_take_succ I L t htL j
    refine ⟨u - 1, by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_⟩
    all_goals try dsimp only
    · rw [c_o 16 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), i16]
    · exact regs_congr I loc1 loc2 hR1 (fun y hy => c_o y (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    · rw [c_o 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        i_o 10 (by omega), l10]
    · rw [c_o 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        i_o 11 (by omega), l11]
    · rw [c_o 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        i_o 12 (by omega), l12]
    · rw [hs', c13]
    · rw [hs', c14]
    · rw [hs', c15]
    · rw [hs']; exact cheap
    · rw [hs']; exact ch
    · intro j hj
      rw [hs'] at hj
      rw [hmt]
      rcases Finset.mem_insert.1 (csub hj) with h | h
      · exact Or.inr h
      · exact Or.inl (hsub j h)
    · intro a' ha'
      rw [cfr a' (by omega), imem a' (by omega)]
      exact hfx a' ha'
    · intro j
      rw [hs']
      by_cases hj : j ∈ insert x s.1 ∧ j ∉ (heapStep I p0 (s.1, s.2) x).1
      · have hmem : j ∈ L.take (b - (u - 1)) := by
          rw [hmt]
          rcases Finset.mem_insert.1 hj.1 with h | h
          · exact Or.inr h
          · exact Or.inl (hsub j h)
        rw [cev j hj.1 hj.2, if_pos ⟨hmem, hj.2⟩]
      · have hj' : j ∈ (heapStep I p0 (s.1, s.2) x).1 ∨ j ∉ insert x s.1 := by tauto
        rw [ckeep j hj', imem _ (by omega), hend j]
        rcases hj' with h | h
        · have hB : ¬ (j ∈ L.take (b - (u - 1)) ∧ j ∉ (heapStep I p0 (s.1, s.2) x).1) :=
            fun h' => h'.2 h
          have hA : ¬ (j ∈ L.take t ∧ j ∉ s.1) := by
            rintro ⟨h4, h5⟩
            rcases Finset.mem_insert.1 (csub h) with h3 | h3
            · rw [h3] at h4; exact notin_take I L hLnd t htL h4
            · exact h5 h3
          rw [if_neg hA, if_neg hB]
        · have hjx : j ≠ x := fun e => h (Finset.mem_insert.2 (Or.inl e))
          have hjs : j ∉ s.1 := fun e => h (Finset.mem_insert.2 (Or.inr e))
          have hjs' : j ∉ (heapStep I p0 (s.1, s.2) x).1 := fun e => h (csub e)
          rw [cs2 j h]
          by_cases ht' : j ∈ L.take t
          · rw [if_pos ⟨ht', hjs⟩, if_pos ⟨(hmt j).2 (Or.inl ht'), hjs'⟩]
          · rw [if_neg (fun e => ht' e.1), if_neg]
            rintro ⟨e, -⟩
            rcases (hmt j).1 e with e | e
            · exact ht' e
            · exact hjx e
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l16] at hc
    have : u = a := by push_cast at hc; omega
    subst this
    refine ⟨u, by omega, hau, hub, l16, hR, l10, l11, l12, l13, l14, l15, hheap, hh, hsub, hfx,
      hend⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_JobLoop

section -- Solutions.WIP_LM32H_Scan
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def ScanInv (a b : ℕ) (L0 μ : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  σ.mem = μ ∧ (∀ y, y ≠ 12 → y ≠ 13 → σ.loc y = L0 y) ∧ ∃ c : ℕ, σ.loc 12 = c ∧ a < c ∧ c ≤ b ∧
    ((σ.loc 13 = 1 ∧ r = b - c + 1) ∨ (σ.loc 13 = 0 ∧ c = b))

end

variable {lim : Limits} {P : Program} {d : ℕ}

theorem scan_loop {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (π : List (Fin I.n))
    (hl : π.length = I.n) (a b p0 : ℕ) (L0 μ : ℕ → ℤ) (hst : Static I π μ) (hR : Regs I L0)
    (l11 : L0 11 = p0) (hab : a < b) (hbn : b ≤ I.n)
    (hin : ∀ i, a < i → i < b → ∃ h : i < π.length, I.p (π[i]'h) = p0)
    (hend : ∀ h : b < π.length, I.p (π[b]'h) ≠ p0) :
    ∀ r σ, ScanInv a b L0 μ r σ → Ends lim P d scanLoop σ (r * (3 + 1 + 40) + 3 + 1)
      (fun σ => σ.mem = μ ∧ σ.loc 12 = b ∧ σ.loc 13 = 0 ∧
        ∀ y, y ≠ 12 → y ≠ 13 → σ.loc y = L0 y) := by
  have hw := hok.hw
  have hsp := hok.space
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  obtain ⟨hjm, hπμ, -⟩ := hst
  obtain ⟨-, l2, -, l5, -, -, -⟩ := hR
  apply ends_while (ScanInv a b L0 μ) 40
  rintro r ⟨loc, μ'⟩ ⟨hμ, hloc, c, l12, hac, hcb, hcase⟩
  dsimp only at *
  subst μ'
  have m2 : loc 2 = I.n := by rw [hloc 2 (by omega) (by omega), l2]
  have m5 : loc 5 = ((18 + 4 * I.n : ℕ) : ℤ) := by rw [hloc 5 (by omega) (by omega), l5]
  have m11 : loc 11 = p0 := by rw [hloc 11 (by omega) (by omega), l11]
  refine ⟨by simp <;> omega, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l13, hr⟩ | ⟨l13, _⟩
    swap
    · rw [l13] at hc; simp at hc
    refine ⟨by omega, ?_⟩
    refine ends_iteB (by simp [l12, m2]) (by simp) ?_ ?_
    · intro hc1
      simp only [Cond.Holds, Expr.val, l12, m2] at hc1
      have hcn : c < I.n := by exact_mod_cast hc1
      have hcπ : c < π.length := by omega
      have hval : (M (v 5 +' v 12)).val ⟨loc, μ⟩ = (((π[c]'hcπ : Fin I.n) : ℕ) : ℤ) := by
        simp only [Expr.val, Op.eval, m5, l12, toNat_natAdd]; exact hπμ c hcπ
      have hjf := jobField_val 0 (M (v 5 +' v 12)) ⟨loc, μ⟩ _ hval
      dsimp only at hjf
      rw [show 2 + 3 * ((π[c]'hcπ : Fin I.n) : ℕ) + 0 = 2 + 3 * ((π[c]'hcπ : Fin I.n) : ℕ) by
        rfl, (hjm _).1] at hjf
      refine ends_iteB ⟨jobField_safe hok 0 _ _ _ (π[c]'hcπ).2 (by omega)
        (by simp [m5, l12, Limits.Addr, abs_le]; omega) hval, by simp⟩
        (by simp [jobField_cost]) ?_ ?_
      · intro hc2
        simp only [Cond.Holds, hjf, Expr.val, m11] at hc2
        have hcb' : c < b := by
          rcases Nat.lt_or_ge c b with h | h
          · exact h
          · exfalso; have : c = b := by omega
            subst this; exact hend hcπ (by exact_mod_cast hc2)
        unfold increment
        refine ends_set (by simp [l12, abs_le]; omega) (by simp [jobField_cost]) ⟨rfl, ?_, c + 1,
          ?_, by omega, by omega, Or.inl ⟨?_, by omega⟩⟩
        · intro y h1 h2; simp [Function.update_of_ne h1, hloc y h1 h2]
        · simp [l12]
        · simp [Function.update_of_ne (show (13 : ℕ) ≠ 12 by omega), l13]
      · intro hc2
        simp only [Cond.Holds, hjf, Expr.val, m11] at hc2
        have hcb' : c = b := by
          rcases Nat.lt_or_ge c b with h | h
          · exfalso; obtain ⟨h', hp⟩ := hin c hac h
            exact hc2 (by exact_mod_cast hp)
          · omega
        refine ends_set (by simp <;> omega) (by simp [jobField_cost]) ⟨rfl, ?_, c, ?_, hac, hcb,
          Or.inr ⟨by simp, hcb'⟩⟩
        · intro y h1 h2; simp [Function.update_of_ne h2, hloc y h1 h2]
        · simp [Function.update_of_ne (show (12 : ℕ) ≠ 13 by omega), l12]
    · intro hc1
      simp only [Cond.Holds, Expr.val, l12, m2] at hc1
      have hcb' : c = b := by push_cast at hc1; omega
      refine ends_set (by simp <;> omega) (by simp) ⟨rfl, ?_, c, ?_, hac, hcb, Or.inr ⟨by simp, hcb'⟩⟩
      · intro y h1 h2; simp [Function.update_of_ne h2, hloc y h1 h2]
      · simp [Function.update_of_ne (show (12 : ℕ) ≠ 13 by omega), l12]
  · intro hc
    simp only [Cond.Holds, Expr.val] at hc
    rcases hcase with ⟨l13, -⟩ | ⟨l13, hcb'⟩
    · rw [l13] at hc; simp at hc
    · subst hcb'
      exact ⟨rfl, l12, l13, hloc⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Scan

section -- Solutions.WIP_LM32H_BlockFacts
set_option autoImplicit false

namespace LawlerCompress.LM32H
open LawlerCompress.TardyJobs

section
variable {m : ℕ} (I : TardyJobs.Instance m)

theorem mem_take_iff (π : List (Fin I.n)) (k : ℕ) (j : Fin I.n) :
    j ∈ π.take k ↔ ∃ i, ∃ h : i < π.length, i < k ∧ π[i] = j := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_take] at hi
    exact ⟨i, by omega, by omega, by rw [List.getElem_take]⟩
  · rintro ⟨i, hi, hik, rfl⟩
    exact ⟨i, by simp; omega, by rw [List.getElem_take]⟩

theorem block_choice (π : List (Fin I.n)) (hl : π.length = I.n) (a p0 : ℕ) (ha : a < I.n) :
    ∃ b, a < b ∧ b ≤ I.n ∧ (∀ i, a < i → i < b → ∃ h : i < π.length, I.p (π[i]'h) = p0) ∧
      (∀ h : b < π.length, I.p (π[b]'h) ≠ p0) := by
  classical
  have H : ∃ i, a < i ∧ ∀ h : i < π.length, I.p (π[i]'h) ≠ p0 :=
    ⟨I.n, ha, fun h => absurd h (by omega)⟩
  refine ⟨Nat.find H, (Nat.find_spec H).1, Nat.find_min' H ⟨ha, fun h => absurd h (by omega)⟩,
    ?_, (Nat.find_spec H).2⟩
  intro i hai hib
  have := Nat.find_min H hib
  push_neg at this
  exact this hai

/-- The facts about one block `[a, b)` of the sorted permutation. -/
theorem block_facts (π : List (Fin I.n)) (hl : π.length = I.n) (hnd : π.Nodup)
    (hs : π.Pairwise (SortR I)) (a b : ℕ) (ha : a < π.length) (hab : a < b) (hbn : b ≤ I.n)
    (hlt : ∀ i (hi : i < π.length), i < a → I.p π[i] < I.p (π[a]'ha))
    (hin : ∀ i, a < i → i < b → ∃ h : i < π.length, I.p (π[i]'h) = I.p (π[a]'ha))
    (hend : ∀ h : b < π.length, I.p (π[b]'h) ≠ I.p (π[a]'ha)) :
    let L := ((List.finRange I.n).filter (fun j => I.p j = I.p (π[a]'ha))).reverse
    L.length = b - a ∧
    (∀ t (ht : t < L.length) (h' : b - 1 - t < π.length), L[t] = π[b - 1 - t]) ∧
    L.Nodup ∧ (∀ j, j ∈ L ↔ I.p j = I.p (π[a]'ha)) ∧
    (∀ i (hi : i < π.length), a ≤ i → i < b → I.p π[i] = I.p (π[a]'ha)) ∧
    (∀ i (hi : i < π.length), b ≤ i → I.p (π[a]'ha) < I.p π[i]) := by
  intro L
  set p0 := I.p (π[a]'ha) with hp0
  have heq : ∀ i (hi : i < π.length), a ≤ i → i < b → I.p π[i] = p0 := by
    intro i hi h1 h2
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · subst h; rfl
    · obtain ⟨_, hp⟩ := hin i h h2; exact hp
  have hgt : ∀ i (hi : i < π.length), b ≤ i → p0 < I.p π[i] := by
    intro i hi hbi
    have hbπ : b < π.length := by omega
    have h1 := sorted_mono I π hs a b ha hbπ (by omega)
    have h2 := sorted_mono I π hs b i hbπ hi hbi
    have h3 := hend hbπ
    omega
  have hblk := block_eq I π hl hnd hs a b p0 hlt heq hgt
  have hL : L = ((π.drop a).take (b - a)).reverse := by
    show ((List.finRange I.n).filter (fun j => I.p j = p0)).reverse = _
    rw [hblk]
  refine ⟨?_, ?_, ?_, ?_, heq, hgt⟩
  · rw [hL]; simp; omega
  · intro t ht h'
    have hlen : L.length = b - a := by rw [hL]; simp; omega
    simp only [hL, List.getElem_reverse, List.getElem_take, List.getElem_drop]
    congr 1
    simp only [List.length_take, List.length_drop]
    omega
  · exact List.nodup_reverse.2 ((List.nodup_finRange I.n).filter _)
  · intro j; simp [L, hp0]

end

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_BlockFacts

section -- Solutions.WIP_LM32H_Outer
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

section
variable {m : ℕ} (I : TardyJobs.Instance m)

def OutInv (π : List (Fin I.n)) (μ0 : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ a, r = I.n - a ∧ a ≤ I.n ∧ σ.loc 10 = a ∧ Regs I σ.loc ∧ Fx I μ0 σ.mem ∧
    (∀ i i' (hi : i < π.length) (hi' : i' < π.length), i < a → a ≤ i' →
      I.p (π[i]'hi) < I.p (π[i']'hi')) ∧
    ∀ j : Fin I.n, σ.mem (18 + 3 * I.n + j) =
      if j ∈ π.take a then ((heapEndpoints I j : ℕ) : ℤ) else ((I.p j : ℕ) : ℤ)

theorem heapAt_empty (c : ℕ → ℤ) : HeapAt I 0 ∅ c := by
  refine ⟨fun i h1 h2 => by omega, fun i i' h1 h2 => by omega, ?_, by simp⟩
  intro j; simp only [Finset.notMem_empty, false_iff]; rintro ⟨i, h1, h2, -⟩; omega

end

def blockCost (n : ℕ) : ℕ := jobCost n + 200

variable {lim : Limits} {P : Program} {d : ℕ}

set_option maxHeartbeats 2000000 in
theorem outer_loop {m : ℕ} (I : TardyJobs.Instance m) (hok : Ok I lim) (π : List (Fin I.n))
    (hl : π.length = I.n) (hnd : π.Nodup) (hs : π.Pairwise (SortR I)) (μ0 : ℕ → ℤ)
    (hst : Static I π μ0) :
    ∀ r σ, OutInv I π μ0 r σ →
      Ends lim P d (.while (v 10 <' v 2) (statements blockL)) σ
        (r * (3 + 1 + blockCost I.n) + 3 + 1) (OutInv I π μ0 0) := by
  have hw := hok.hw
  have hsp := hok.space
  have hmn := hok.mn
  have hw1 : (28 : ℤ) ≤ lim.word := by have := hok.hn; omega
  apply ends_whileV (OutInv I π μ0) (blockCost I.n)
  rintro r ⟨loc, μ⟩ ⟨a, hr, han, l10, hR, hfx, hbd, hend⟩
  dsimp only at *
  have hR' := hR
  obtain ⟨l1, l2, l4, l5, l7, l8, l9⟩ := hR'
  refine ⟨by simp [l10, l2], ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have ha : a < I.n := by exact_mod_cast hc
    have haπ : a < π.length := by omega
    obtain ⟨b, hab, hbn, hin, hendb⟩ := block_choice I π hl a (I.p (π[a]'haπ)) ha
    obtain ⟨hLlen, hLπ, hLnd, hLmem, heq, hgt⟩ := block_facts I π hl hnd hs a b haπ hab hbn
      (fun i hi hia => hbd i a hi haπ hia le_rfl) hin hendb
    set p0 := I.p (π[a]'haπ) with hp0
    set L := ((List.finRange I.n).filter (fun j => I.p j = p0)).reverse with hL
    have hp0pos : 1 ≤ p0 := I.p_pos _
    have hp0d : p0 ≤ dmax I := le_trans (I.p_le_d _) (dmax_ge I _)
    refine ⟨I.n - b, by omega, ?_⟩
    -- budget bookkeeping
    set J := jobCost I.n with hJ
    set k := b - a with hk
    have hk1 : 1 ≤ k := by omega
    have hcost : (r - (I.n - b)) * blockCost I.n = k * J + 200 * k := by
      rw [show r - (I.n - b) = k by omega]; unfold blockCost; ring
    rw [hcost]
    have hstμ := static_of_fx I π hl μ0 μ hst hfx
    have hstμ' := hstμ
    obtain ⟨hjm, hπμ, -⟩ := hstμ'
    simp only [blockL, statements_cons, statements_nil]
    -- set 11
    have hval : (M (v 5 +' v 10)).val ⟨loc, μ⟩ = (((π[a]'haπ : Fin I.n) : ℕ) : ℤ) := by
      simp only [Expr.val, Op.eval, l5, l10, toNat_natAdd]; exact hπμ a haπ
    refine ends_setV (jobField_safe hok 0 _ _ _ (π[a]'haπ).2 (by omega)
      (by simp [l5, l10, Limits.Addr, abs_le]; omega) hval) (by simp [jobField_cost]; omega) ?_
    intro loc1 hloc1
    have a11 : loc1 11 = p0 := by
      rw [hloc1, Function.update_self, jobField_val 0 _ _ _ hval]
      exact (hjm _).1
    refine ends_setV (by simp [hloc1, l10, abs_le]; omega) (by simp [jobField_cost]; omega) ?_
    intro loc2 hloc2
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc3 hloc3
    have hR3 : Regs I loc3 := by
      rw [hloc3, hloc2, hloc1]
      exact regs_update I _ _ _ (regs_update I _ _ _ (regs_update I _ _ _ hR (by omega))
        (by omega)) (by omega)
    have b11 : loc3 11 = p0 := by rw [hloc3, hloc2]; simp [a11]
    have b12 : loc3 12 = ((a + 1 : ℕ) : ℤ) := by rw [hloc3, hloc2]; simp [hloc1, l10]
    have b13 : loc3 13 = 1 := by rw [hloc3]; simp
    have b10 : loc3 10 = a := by rw [hloc3, hloc2, hloc1]; simp [l10]
    have e1 : (b - (a + 1) + 1) * (3 + 1 + 40) + 3 + 1 = 44 * k + 4 := by
      rw [show b - (a + 1) + 1 = k by omega]; ring
    have e2 : (b - a) * (3 + 1 + J) + 3 + 1 = k * J + 4 * k + 4 := by rw [← hk]; ring
    refine ends_seqB (44 * k + 4) (R := fun σ => σ.mem = μ ∧
        σ.loc 12 = b ∧ σ.loc 13 = 0 ∧ ∀ y, y ≠ 12 → y ≠ 13 → σ.loc y = loc3 y)
      (ends_mono (scan_loop I hok π hl a b p0 loc3 μ hstμ hR3 b11 hab hbn hin hendb _ _
        ⟨rfl, fun _ _ _ => rfl, a + 1, b12, by omega, by omega, Or.inl ⟨b13, rfl⟩⟩)
        (le_of_eq (by rw [show b - (a + 1) + 1 = k by omega]; ring)) (fun _ h => h)) ?_
      (by simp [jobField_cost]; omega)
    rintro ⟨loc4, μ4⟩ ⟨hμ4, c12, c13, c_o⟩
    dsimp only at hμ4 c12 c13 c_o
    subst μ4
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc5 hloc5
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc6 hloc6
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc7 hloc7
    refine ends_setV (by simp <;> omega) (by simp [jobField_cost]; omega) ?_
    intro loc8 hloc8
    have d_o : ∀ y, y ≠ 12 → y ≠ 13 → y ≠ 14 → y ≠ 15 → y ≠ 16 → loc8 y = loc3 y := by
      intro y h1 h2 h3 h4 h5
      simp [hloc8, hloc7, hloc6, hloc5, Function.update_apply, h2, h3, h4, h5, c_o y h1 h2]
    have hR8 : Regs I loc8 := regs_congr I loc3 loc8 hR3 (fun y hy => d_o y (by omega)
      (by omega) (by omega) (by omega) (by omega))
    have hsb : sOf I p0 L (b - b) = (∅, fun j => I.d j + 1) := by
      rw [Nat.sub_self]; exact sOf_zero I p0 L
    refine ends_seqB (k * J + 4 * k + 4) (R := JobInv I L a b p0 μ 0)
      (ends_mono (job_loop I hok π hl L a b p0 μ hstμ hLlen hLπ hLnd hbn hp0pos hp0d (b - a) _
        ⟨b, by omega, by omega, le_rfl, ?_, hR8, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          fun _ _ => rfl, ?_⟩) (le_of_eq (by ring)) (fun _ h => h)) ?_
      (by simp [jobField_cost]; omega)
    all_goals try dsimp only
    · simp [hloc8, hloc7, hloc6, hloc5, c12]
    · rw [d_o 10 (by omega) (by omega) (by omega) (by omega) (by omega), b10]
    · rw [d_o 11 (by omega) (by omega) (by omega) (by omega) (by omega), b11]
    · simp [hloc8, hloc7, hloc6, hloc5, c12]
    · rw [hsb]; simp [hloc8, hloc7, hloc6, hloc5]
    · rw [hsb]; simp [hloc8, hloc7, hloc6]
    · rw [hsb]; simp [hloc8, hloc7]
    · rw [hsb]; exact heapAt_empty I _
    · rw [hsb]; intro i h1 h2; simp at h2; omega
    · rw [hsb]; intro j hj; simp at hj
    · intro j; rw [hsb]; simp
    rintro ⟨loc9, μ9⟩ ⟨u, hu0, hau, hub, e16, hR9, e10, e11, e12, -, -, -, -, -, -, efx, eend⟩
    dsimp only at hu0 hau hub e16 hR9 e10 e11 e12 efx eend
    have hua : u = a := by omega
    subst hua
    refine ends_setV (by simp) (by simp [jobField_cost]; omega) ?_
    intro loc10 hloc10
    refine ends_skip ?_
    -- the new invariant
    have hbaL : u - u = 0 := Nat.sub_self u
    have htake : L.take (b - u) = L := by rw [show b - u = L.length by omega]; exact List.take_length
    have hsfull : sOf I p0 L (b - u) = L.foldl (heapStep I p0) (∅, fun j => I.d j + 1) := by
      rw [show b - u = L.length by omega]; exact sOf_full I p0 L
    have hposL : ∀ j : Fin I.n, I.p j = p0 → j ∈ π.take b ∧ j ∉ π.take u := by
      intro j hj
      obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.1 (mem_of_perm I π hl hnd j)
      have hia : u ≤ i := by
        by_contra h
        have := hbd i u hi haπ (by omega) le_rfl
        rw [hij] at this; omega
      have hib : i < b := by
        by_contra h
        have := hgt i hi (by omega)
        rw [hij] at this; omega
      refine ⟨(mem_take_iff I π b j).2 ⟨i, hi, hib, hij⟩, ?_⟩
      intro hm
      obtain ⟨i', hi', hi'a, hij'⟩ := (mem_take_iff I π u j).1 hm
      have := hnd.getElem_inj_iff.1 (hij.trans hij'.symm)
      omega
    have hnegL : ∀ j : Fin I.n, I.p j ≠ p0 → (j ∈ π.take b ↔ j ∈ π.take u) := by
      intro j hj
      rw [mem_take_iff, mem_take_iff]
      constructor
      · rintro ⟨i, hi, hib, rfl⟩
        refine ⟨i, hi, ?_, rfl⟩
        by_contra h
        exact hj (heq i hi (by omega) hib)
      · rintro ⟨i, hi, hia, rfl⟩
        exact ⟨i, hi, by omega, rfl⟩
    refine ⟨b, by omega, hbn, by simp [hloc10, e12], ?_, ?_, ?_, ?_⟩
    · rw [hloc10]; exact regs_update I _ _ _ hR9 (by omega)
    · exact fx_trans I μ0 μ μ9 hfx efx
    · intro i i' hi hi' hib hbi'
      by_cases hiu : i < u
      · exact hbd i i' hi hi' hiu (by omega)
      · rw [heq i hi (by omega) hib]
        exact hgt i' hi' hbi'
    · intro j
      dsimp only
      rw [eend j, htake, hsfull]
      by_cases hpj : I.p j = p0
      · obtain ⟨hjb, hju⟩ := hposL j hpj
        have hjL : j ∈ L := (hLmem j).2 hpj
        rw [if_pos hjb, hend j, if_neg hju, heapEndpoints_eq]
        dsimp only
        rw [hpj, ← hL]
        by_cases hjs : j ∈ (L.foldl (heapStep I p0) (∅, fun j => I.d j + 1)).1
        · rw [if_neg (fun h => h.2 hjs), if_pos hjs]
        · rw [if_pos ⟨hjL, hjs⟩, if_neg hjs]
      · have hjL : j ∉ L := fun h => hpj ((hLmem j).1 h)
        rw [if_neg (fun h => hjL h.1), hend j]
        by_cases hju : j ∈ π.take u
        · rw [if_pos hju, if_pos ((hnegL j hpj).2 hju)]
        · rw [if_neg hju, if_neg (fun h => hju ((hnegL j hpj).1 h))]
  · intro hc
    simp only [Cond.Holds, Expr.val, l10, l2] at hc
    have : a = I.n := by push_cast at hc; omega
    subst this
    exact ⟨I.n, by omega, le_rfl, l10, hR, hfx, hbd, hend⟩

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Outer

section -- Solutions.WIP_LM32H_Spec
set_option autoImplicit false

namespace LawlerCompress.LM32H
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

/-- Child 3: the heap phase computes the reverse-heap endpoints `heapEndpoints`. -/
theorem heap_spec : ∃ K : ℕ, ∀ (m : ℕ), 1 ≤ m → ∀ (I : TardyJobs.Instance m), 1 ≤ I.n →
    ∀ (lim : Limits) (P : Program) (d : ℕ),
    (lim.space : ℤ) ≤ lim.word → ((wordBase I : ℤ) ^ 2) ≤ lim.word →
    header I + 16 + 5 * I.n + 2 ≤ lim.space →
    ∀ (loc μ : ℕ → ℤ) (π : List (Fin I.n)), π.length = I.n → π.Nodup →
      π.Pairwise (fun i j => I.p i < I.p j ∨ (I.p i = I.p j ∧ i < j)) →
      loc 1 = m → loc 2 = I.n → loc 4 = header I + 16 → loc 5 = header I + 16 + I.n →
      loc 7 = header I + 16 + 3 * I.n → loc 8 = header I + 16 + 4 * I.n + 1 →
      loc 9 = dmax I →
      (∀ a < header I, μ a = memOf (encode I) a) →
      (∀ i : Fin I.n, μ (header I + 16 + i) = I.p i) →
      (∀ i (hi : i < π.length), μ (header I + 16 + I.n + i) = (π[i] : ℕ)) →
      (∀ i, 1 ≤ i → i ≤ I.n → μ (header I + 16 + 4 * I.n + 1 + i) = (i / 2 : ℕ)) →
    Ends lim P d (statements heapPhase) ⟨loc, μ⟩ (K * I.n * (Nat.clog 2 I.n + 1)) fun σ =>
      σ.loc 0 = header I + 16 ∧
      (∀ j : Fin I.n, σ.mem (header I + 16 + j) = heapEndpoints I j) ∧
      ∀ a < header I + 16, σ.mem a = μ a := by
  refine ⟨1000, ?_⟩
  intro m hm I hn lim P d hw hw2 hsp loc μ π hl hnd hs l1 l2 l4 l5 l7 l8 l9 hin hA hπ hpar
  have hh : header I = 2 + 3 * I.n := rfl
  have hok : Ok I lim := ⟨hm, hn, hw, hw2, hsp⟩
  have hR : Regs I loc := by
    refine ⟨l1, l2, ?_, ?_, ?_, ?_, l9⟩
    · rw [l4, hh]; push_cast; ring
    · rw [l5, hh]; push_cast; ring
    · rw [l7, hh]; push_cast; ring
    · rw [l8, hh]; push_cast; ring
  have hst : Static I π μ := by
    refine ⟨jobMem_of I μ hin, ?_, ?_⟩
    · intro i hi
      have := hπ i hi
      rw [hh] at this
      rw [show 18 + 4 * I.n + i = 2 + 3 * I.n + 16 + I.n + i by omega]; exact this
    · intro i h1 h2
      have := hpar i h1 h2
      rw [hh] at this
      rw [show 19 + 7 * I.n + i = 2 + 3 * I.n + 16 + 4 * I.n + 1 + i by omega]; exact this
  have hs' : π.Pairwise (SortR I) := hs
  rw [heapPhase_eq]
  simp only [statements_cons, statements_nil]
  set B := blockCost I.n with hB
  have hBle : B ≤ 900 * (Nat.clog 2 I.n + 1) := by
    rw [hB]; unfold blockCost jobCost
    have := Nat.log_le_clog 2 I.n
    nlinarith
  have hT : 2 + (I.n * (3 + 1 + B) + 3 + 1) + 4 ≤ 1000 * I.n * (Nat.clog 2 I.n + 1) := by
    have h1 : I.n * B ≤ I.n * (900 * (Nat.clog 2 I.n + 1)) := Nat.mul_le_mul_left _ hBle
    nlinarith
  refine ends_mono (T := 2 + (I.n * (3 + 1 + B) + 3 + 1) + 4) ?_ hT (fun _ h => h)
  refine ends_setV (by simp; omega) (by simp) ?_
  intro loc1 hloc1
  refine ends_seqB (I.n * (3 + 1 + B) + 3 + 1) (R := OutInv I π μ 0)
    (outer_loop I hok π hl hnd hs' μ hst I.n _ ⟨0, by omega, by omega, by simp [hloc1],
      by rw [hloc1]; exact regs_update I _ _ _ hR (by omega), fun _ _ => rfl,
      fun i i' _ _ h => absurd h (by omega), ?_⟩) ?_ (by simp; omega)
  · intro j
    simp only [List.take_zero, List.not_mem_nil, if_false]
    have := hA j
    rw [hh] at this
    rw [show 18 + 3 * I.n + (j : ℕ) = 2 + 3 * I.n + 16 + j by omega]; exact this
  rintro ⟨loc2, μ2⟩ ⟨a, ha0, han, -, hR2, hfx, -, hend⟩
  dsimp only at ha0 han hR2 hfx hend
  have : a = I.n := by omega
  subst this
  obtain ⟨-, -, r4, -, -, -, -⟩ := hR2
  refine ends_setV (by simp) (by simp; omega) ?_
  intro loc3 hloc3
  refine ends_skip ?_
  refine ⟨?_, ?_, ?_⟩
  · simp [hloc3, r4, hh]; ring
  · intro j
    dsimp only
    have := hend j
    rw [if_pos (by rw [List.take_of_length_le (by omega)]; exact mem_of_perm I π hl hnd j)]
      at this
    rw [hh, show 2 + 3 * I.n + 16 + (j : ℕ) = 18 + 3 * I.n + j by omega]; exact this
  · intro a ha
    exact hfx a (Or.inl (by rw [hh] at ha; omega))

end LawlerCompress.LM32H

end -- Solutions.WIP_LM32H_Spec

section -- Solutions.WIP_LM34P_Pre
set_option autoImplicit false

namespace LawlerCompress.LM34P
open Light LawlerCompress.TardyJobs LawlerCompress.LM32

theorem clog_le_log (n : ℕ) (hn : 1 ≤ n) : (Nat.clog 2 n : ℝ) ≤ 1 + 2 * Real.log n := by
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hk := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) h1
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) h1
    have : ((2 : ℝ) ^ (Nat.clog 2 n).pred) < n := by exact_mod_cast hk
    have h2 := Real.log_lt_log (by positivity) this
    rw [Real.log_pow] at h2
    have hl2 := Real.log_two_gt_d9
    have hpred : ((Nat.clog 2 n).pred : ℝ) = (Nat.clog 2 n : ℝ) - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub (by omega)]; simp
    rw [hpred] at h2
    nlinarith
  · have : n = 1 := by omega
    subst this
    simp

theorem nclog_le (n : ℕ) (hn : 1 ≤ n) :
    ((n * (Nat.clog 2 n + 1) : ℕ) : ℝ) ≤ 2 * (n * (1 + Real.log n)) := by
  have := clog_le_log n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  push_cast
  nlinarith

theorem dmax_pos' {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : 1 ≤ dmax I := by
  have j : Fin I.n := ⟨0, hn⟩
  exact le_trans (I.p_pos j) (le_trans (I.p_le_d j)
    (Finset.le_sup (f := I.d) (Finset.mem_univ j)))

theorem wordBase_facts {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) :
    2 * I.n + 4 ≤ wordBase I ∧ m + 2 ≤ wordBase I ∧ dmax I + 1 ≤ wordBase I ∧
      6 ≤ wordBase I := by
  have hW : I.n ≤ totalWeight I := by
    unfold totalWeight
    calc I.n = ∑ _j : Fin I.n, 1 := by simp
      _ ≤ ∑ j, I.w j := Finset.sum_le_sum fun j _ => I.w_pos j
  have hd := dmax_pos' I hn
  unfold wordBase
  omega

theorem recordStart_le {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) :
    recordStart I ≤ wordBase I ^ (m + 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := wordBase_facts hm I hn
  set B := wordBase I
  have hT : tableSize I ≤ B ^ m := Nat.pow_le_pow_left h3 m
  have hB2 : 3 + 3 * m ≤ B ^ 2 := by nlinarith
  have hB3 : 20 + 8 * I.n + 2 * m ≤ B ^ 2 := by nlinarith
  have hB2m : B ^ 2 ≤ B ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have e1 : 3 * tableSize I + 3 * m * tableSize I ≤ B ^ (m + 2) := by
    have : (3 + 3 * m) * tableSize I ≤ B ^ 2 * B ^ m := Nat.mul_le_mul hB2 hT
    rw [← pow_add, show 2 + m = m + 2 by omega] at this
    nlinarith
  have e2 : B ^ (m + 4) = B ^ (m + 2) * B ^ 2 := by rw [← pow_add]
  have e3 : 2 * B ^ (m + 2) ≤ B ^ (m + 2) * B ^ 2 := by
    have : 2 ≤ B ^ 2 := by nlinarith
    nlinarith
  unfold recordStart tableBase header
  omega

end LawlerCompress.LM34P

end -- Solutions.WIP_LM34P_Pre

section -- Solutions.WIP_LM35B_Defs
/-!
Shared definitions for the `lemma_3_5` (backlink program) proof.
-/

set_option autoImplicit false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs

/-- `PointerWitness` only looks at memory. -/
def PW {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (ptr b : ℕ) (x : Fin m → ℕ) (w : ℕ) : Prop :=
  PointerWitness I ⟨fun _ => 0, μ⟩ ptr b x w

/-- The first `K` records are finite canonical paths. -/
def Recs {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (K : ℕ) : Prop :=
  ∀ k < K, ∃ b x w, PW I μ (recordStart I + 3 * k) b x w

/-- Every reachable table cell carries a pointer to a path of its vector and weight. -/
def TabP {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (K b : ℕ) : Prop :=
  ∀ x ∈ loads I, μ (tableBase I + 3 * loadIndex I x) = 1 →
    ∃ w : ℕ, μ (tableBase I + 3 * loadIndex I x + 1) = w ∧
      ∃ ptr : ℕ, μ (tableBase I + 3 * loadIndex I x + 2) = ptr ∧
        (ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * K) ∧ PW I μ ptr b x w

theorem pw_congr {m : ℕ} {I : Instance m} (σ σ' : State) {ptr b : ℕ} {x : Fin m → ℕ} {w : ℕ}
    (h : PointerWitness I σ ptr b x w) (K : ℕ)
    (hp : ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * K)
    (hmem : ∀ a, recordStart I ≤ a → a < recordStart I + 3 * K → σ'.mem a = σ.mem a) :
    PointerWitness I σ' ptr b x w := by
  induction h with
  | nil bound => exact PointerWitness.nil bound
  | @cons ptr' prev bound w x j r hindex hptr hprev hjob hmachine hlink hpast hcan ih =>
    have hrs : 0 < recordStart I := by unfold recordStart tableBase header; omega
    have hlt : ptr' + 2 < recordStart I + 3 * K := by
      rcases hp with hp | hp
      · omega
      · omega
    refine PointerWitness.cons j r hindex hptr hprev ?_ ?_ ?_ (ih ?_) hcan
    · rw [hmem _ hptr.1 (by omega)]; exact hjob
    · rw [hmem _ (by omega) (by omega)]; exact hmachine
    · rw [hmem _ (by omega) (by omega)]; exact hlink
    · rcases hprev with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h.1, by omega⟩

theorem pw_transport {m : ℕ} {I : Instance m} {μ μ' : ℕ → ℤ} {ptr b : ℕ} {x : Fin m → ℕ}
    {w : ℕ} (h : PW I μ ptr b x w) (K : ℕ)
    (hp : ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * K)
    (hmem : ∀ a, recordStart I ≤ a → a < recordStart I + 3 * K → μ' a = μ a) :
    PW I μ' ptr b x w :=
  pw_congr _ _ h K hp hmem

theorem pw_of_state {m : ℕ} {I : Instance m} {σ : State} {ptr b : ℕ} {x : Fin m → ℕ} {w : ℕ}
    (K : ℕ) (hp : ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * K)
    (h : PW I σ.mem ptr b x w) : PointerWitness I σ ptr b x w :=
  pw_congr _ _ h K hp (fun _ _ _ => rfl)

theorem pw_bound_mono {m : ℕ} {I : Instance m} {σ : State} {ptr b b' : ℕ} {x : Fin m → ℕ}
    {w : ℕ} (h : PointerWitness I σ ptr b x w) (hb : b ≤ b') : PointerWitness I σ ptr b' x w := by
  cases h with
  | nil => exact PointerWitness.nil b'
  | cons j r hindex hptr hprev hjob hmachine hlink hpast hcan =>
    exact PointerWitness.cons j r (by omega) hptr hprev hjob hmachine hlink hpast hcan

theorem pw_ptr {m : ℕ} {I : Instance m} {σ : State} {ptr b : ℕ} {x : Fin m → ℕ}
    {w : ℕ} (h : PointerWitness I σ ptr b x w) :
    ptr = 0 ∨ (recordStart I ≤ ptr ∧ (ptr - recordStart I) % 3 = 0) := by
  cases h with
  | nil => exact Or.inl rfl
  | cons _ _ _ hptr => exact Or.inr hptr

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_Defs

section -- Solutions.WIP_LM35B_P_Pre
set_option autoImplicit false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM32 LawlerCompress.LM34P

set_option maxHeartbeats 1000000 in
theorem pre_bl :
    ∀ m : ℕ, 1 ≤ m → ∃ C c₀ : ℕ, 0 < C ∧ ∀ c : ℕ, c₀ ≤ c →
    ∀ I : Instance m, 1 ≤ I.n → EDD I → ∀ S : ℕ, recordStart I ≤ S → S ≤ wordBase I ^ c →
      Light.Ends (limits I c S 2) algorithm2BacklinkProgram 1 (.call 2 [] 4) (start I)
        ⌊(C : ℝ) * I.n * (1 + Real.log I.n)⌋₊ (fun σ =>
          σ.loc 4 = ((header I + 16 : ℕ) : ℤ) ∧
          σ.mem (header I) = (dmax I : ℤ) ∧
          σ.mem (header I + 1) = ((header I + 16 : ℕ) : ℤ) ∧
          (∀ j : Fin I.n, σ.mem (header I + 16 + j.val) = (heapEndpoints I j : ℤ)) ∧
          ∀ addr < (encode I).length, σ.mem addr = Light.memOf (encode I) addr) := by
  intro m hm
  obtain ⟨K1, h1⟩ := LM32I.init_spec
  obtain ⟨K2, h2⟩ := LM32S.sort_spec
  obtain ⟨K3, h3⟩ := LM32H.heap_spec
  refine ⟨K1 + 2 * K2 + 2 * K3 + 30, 2, by omega, ?_⟩
  intro c hc I hn _hedd S hS hSw
  set n := I.n with hn_def
  set lim := limits I c S 2 with hlim
  obtain ⟨hB1, -, -, hB6⟩ := wordBase_facts hm I hn
  have hw : (lim.space : ℤ) ≤ lim.word := by
    simp only [hlim, limits]
    exact_mod_cast hSw
  have hw2 : ((wordBase I : ℤ) ^ 2) ≤ lim.word := by
    simp only [hlim, limits]
    have : wordBase I ^ 2 ≤ wordBase I ^ c := Nat.pow_le_pow_right (by omega) (by omega)
    exact_mod_cast this
  have hsp : header I + 16 + 5 * n + 2 ≤ lim.space := by
    simp only [hlim, limits]; unfold recordStart tableBase at hS; omega
  have hlen : (encode I).length = header I := by
    simp [encode, header]; ring
  set cl := Nat.clog 2 n
  set T := K1 * n + K2 * n * (cl + 1) + K3 * n * (cl + 1) with hT
  have hTle : 2 + T ≤ ⌊((K1 + 2 * K2 + 2 * K3 + 30 : ℕ) : ℝ) * n * (1 + Real.log n)⌋₊ := by
    apply Nat.le_floor
    have hb := nclog_le n hn
    have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have e1 : ((K2 * n * (cl + 1) : ℕ) : ℝ) = K2 * ((n * (cl + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have e2 : ((K3 * n * (cl + 1) : ℕ) : ℝ) = K3 * ((n * (cl + 1) : ℕ) : ℝ) := by
      push_cast; ring
    have hK2 : (0 : ℝ) ≤ K2 := by positivity
    have hK3 : (0 : ℝ) ≤ K3 := by positivity
    have hK1 : (0 : ℝ) ≤ K1 := by positivity
    have : ((2 + T : ℕ) : ℝ) = 2 + K1 * n + ((K2 * n * (cl + 1) : ℕ) : ℝ)
        + ((K3 * n * (cl + 1) : ℕ) : ℝ) := by
      rw [hT]; push_cast; ring
    rw [this, e1, e2]
    have hx : (n : ℝ) ≤ n * (1 + Real.log n) := by nlinarith
    have h2le := mul_le_mul_of_nonneg_left hb hK2
    have h3le := mul_le_mul_of_nonneg_left hb hK3
    have h1le := mul_le_mul_of_nonneg_left hx hK1
    have hY : 1 ≤ (n : ℝ) * (1 + Real.log n) := by nlinarith
    have hR : (((K1 + 2 * K2 + 2 * K3 + 30 : ℕ) : ℝ) * n * (1 + Real.log n)) =
        K1 * (n * (1 + Real.log n)) + 2 * (K2 * (n * (1 + Real.log n)))
        + 2 * (K3 * (n * (1 + Real.log n))) + 30 * (n * (1 + Real.log n)) := by push_cast; ring
    rw [hR]
    nlinarith
  refine ends_call T (by simp) rfl (by simp [hlim, limits]) ?_ (by simpa using hTle)
  simp only [List.map_nil, start]
  have hsplit : intervalBody = statements (initPhase ++ (sortPhase ++ heapPhase)) :=
    intervalBody_eq
  rw [hsplit, hT, Nat.add_assoc]
  apply ends_statements_append
  refine ends_mono (h1 m I hn lim algorithm2BacklinkProgram 2 hw hw2 hsp) le_rfl ?_
  rintro ⟨loc, μ⟩ ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, hin, hd0, hd1, hAP, hpar⟩
  apply ends_statements_append
  refine ends_mono (h2 m I hn lim algorithm2BacklinkProgram 2 hw hw2 hsp loc μ l2 l5 l6 hin
    (fun i hi => (hAP ⟨i, hi⟩).2)) le_rfl ?_
  rintro ⟨loc', μ'⟩ ⟨hloc', hmem', π, hπl, hπn, hπs, hπ⟩
  dsimp only at hloc' hmem' hπ
  have hlt : ∀ a, a < header I + 16 + n → μ' a = μ a := fun a ha => hmem' a (Or.inl ha)
  refine ends_mono (h3 m hm I hn lim algorithm2BacklinkProgram 2 hw hw2 hsp loc' μ' π hπl hπn hπs
    ((hloc' 1 (by omega)).trans l1) ((hloc' 2 (by omega)).trans l2)
    ((hloc' 4 (by omega)).trans l4) ((hloc' 5 (by omega)).trans l5)
    ((hloc' 7 (by omega)).trans l7) ((hloc' 8 (by omega)).trans l8)
    ((hloc' 9 (by omega)).trans l9)
    (fun a ha => (hlt a (by omega)).trans (hin a ha))
    (fun i => (hlt _ (by omega)).trans (hAP i).1) hπ
    (fun i hi1 hi2 => (hmem' _ (Or.inr (by omega))).trans (hpar i hi1 hi2))) le_rfl ?_
  rintro ⟨loc'', μ''⟩ ⟨h0, hend, hlow⟩
  dsimp only at h0 hend hlow
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Function.update_self, h0]; push_cast; ring
  · show μ'' (header I) = _
    rw [hlow _ (by omega), hlt _ (by omega)]; exact hd0
  · show μ'' (header I + 1) = _
    rw [hlow _ (by omega), hlt _ (by omega)]; exact hd1.trans (by push_cast; ring)
  · intro j; exact hend j
  · intro addr ha
    rw [hlen] at ha
    show μ'' addr = _
    rw [hlow _ (by omega), hlt _ (by omega)]; exact hin addr ha

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_P_Pre

section -- Solutions.WIP_LM34U_Facts
/-!
Arithmetic facts for the setup phase of `algorithm2Program` (child `child_setup` of
`lemma_3_4`): layout, the word bound, and `loadIndex`.
-/

set_option autoImplicit false

namespace LawlerCompress.LM34U
open Light LawlerCompress.TardyJobs

lemma dmax_pos {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : 1 ≤ dmax I := by
  have h1 : I.d ⟨0, hn⟩ ≤ dmax I := Finset.le_sup (f := I.d) (Finset.mem_univ _)
  have := I.p_pos ⟨0, hn⟩; have := I.p_le_d ⟨0, hn⟩; omega

lemma tableSize_pos {m : ℕ} (I : Instance m) : 1 ≤ tableSize I :=
  Nat.one_le_pow _ _ (Nat.succ_pos _)

lemma tableSize_ge {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : m + 1 ≤ tableSize I := by
  have h2 : 2 ^ m ≤ tableSize I :=
    Nat.pow_le_pow_left (by have := dmax_pos I hn; omega) m
  have : m < 2 ^ m := Nat.lt_two_pow_self
  omega

lemma pow_le_tableSize {m : ℕ} (I : Instance m) {i : ℕ} (hi : i ≤ m) :
    (dmax I + 1) ^ i ≤ tableSize I :=
  Nat.pow_le_pow_right (Nat.succ_pos _) hi

lemma digits_lt (b : ℕ) : ∀ (m : ℕ) (x : Fin m → ℕ), (∀ r, x r < b) →
    ∑ r, x r * b ^ r.val < b ^ m
  | 0, x, _ => by simp
  | m + 1, x, hx => by
    rw [Fin.sum_univ_castSucc]
    have ih := digits_lt b m (fun r => x r.castSucc) (fun r => hx _)
    simp only [Fin.val_castSucc, Fin.val_last] at ih ⊢
    have hl : x (Fin.last m) + 1 ≤ b := hx _
    have : (x (Fin.last m) + 1) * b ^ m ≤ b * b ^ m := Nat.mul_le_mul_right _ hl
    rw [pow_succ]; nlinarith

lemma loadIndex_lt {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ∈ loads I) :
    loadIndex I x < tableSize I := by
  unfold loadIndex tableSize
  apply digits_lt
  intro r
  have := Fintype.mem_piFinset.1 hx r
  simpa [Nat.lt_succ_iff] using this

lemma loadIndex_zero {m : ℕ} (I : Instance m) : loadIndex I 0 = 0 := by
  simp [loadIndex]

lemma loadIndex_pos {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ≠ 0) :
    1 ≤ loadIndex I x := by
  by_contra h
  apply hx
  have h0 : loadIndex I x = 0 := by omega
  unfold loadIndex at h0
  rw [Finset.sum_eq_zero_iff] at h0
  funext r
  have := h0 r (Finset.mem_univ _)
  have hp : 0 < (dmax I + 1) ^ r.val := Nat.pow_pos (Nat.succ_pos _)
  simp only [Pi.zero_apply]
  rcases Nat.mul_eq_zero.1 this with h | h
  · exact h
  · omega

end LawlerCompress.LM34U

end -- Solutions.WIP_LM34U_Facts

section -- Solutions.WIP_LM35B_U_Setup
set_option autoImplicit false

namespace LawlerCompress.LM35B.SU
open Light LawlerCompress.TardyJobs LawlerCompress.LM32 LawlerCompress.LM34U

section
variable {m : ℕ} (I : Instance m)

/-- Registers after the first nine assignments of the setup phase. -/
def RegsA (loc : ℕ → ℤ) : Prop :=
  loc 1 = (m : ℤ) ∧ loc 2 = (I.n : ℤ) ∧ loc 3 = (header I : ℤ) ∧
  loc 4 = ((header I + 16 : ℕ) : ℤ) ∧ loc 5 = (dmax I : ℤ) ∧
  loc 6 = ((header I + 18 + 5 * I.n : ℕ) : ℤ) ∧
  loc 7 = ((header I + 18 + 5 * I.n + m : ℕ) : ℤ) ∧ loc 8 = (tableBase I : ℤ)

def listA : List Stmt := [
  .set 1 (M (k 0)), .set 2 (M (k 1)),
  .set 3 (k 2 +' k 3 *' v 2), .set 5 (M (v 3)),
  .set 6 (v 3 +' k 18 +' k 5 *' v 2),
  .set 7 (v 6 +' v 1), .set 8 (v 7 +' v 1),
  .set 9 (k 1), .set 25 (k 0)]

end

variable {lim : Limits} {P : Program} {d : ℕ}

theorem phaseA {m : ℕ} (I : Instance m) (hS : recordStart I ≤ lim.space)
    (hW : (recordStart I : ℤ) ≤ lim.word) (loc μ : ℕ → ℤ)
    (h4 : loc 4 = ((header I + 16 : ℕ) : ℤ)) (hB : μ (header I) = (dmax I : ℤ))
    (hin : ∀ addr < (encode I).length, μ addr = Light.memOf (encode I) addr) :
    Ends lim P d (statements (listA)) ⟨loc, μ⟩ 100
      (fun τ => τ.mem = μ ∧ RegsA I τ.loc ∧ τ.loc 9 = 1 ∧ τ.loc 25 = 0) := by
  have hR : ((2 + 3 * I.n + 18 + 5 * I.n + 2 * m + 3 * tableSize I : ℕ) : ℤ) ≤ recordStart I := by
    have : recordStart I = 2 + 3 * I.n + 18 + 5 * I.n + 2 * m + 3 * tableSize I +
      3 * m * tableSize I := rfl
    omega
  have hN := tableSize_pos I
  push_cast at hR
  generalize recordStart I = R at hR hS hW
  have hh : header I = 2 + 3 * I.n := rfl
  have hlen := encode_length I
  have h0 : μ 0 = m := by rw [hin 0 (by rw [hlen, hh]; omega), memOf_encode_0]
  have h1 : μ 1 = I.n := by rw [hin 1 (by rw [hlen, hh]; omega), memOf_encode_1]
  have hB' : μ (2 + 3 * I.n) = dmax I := hB
  simp only [listA, statements_cons, statements_nil]
  refine ends_setV ?_ (by simp) ?_
  · simp [Limits.Addr]; omega
  rintro l1 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp [Limits.Addr]; omega
  rintro l2 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp [h1, abs_le]; omega
  rintro l3 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp [Limits.Addr, h1]; omega
  rintro l5 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp [h1, abs_le]; omega
  rintro l6 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp [h1, h0, abs_le]; omega
  rintro l7 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp [h1, h0, abs_le]; omega
  rintro l8 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp; omega
  rintro l9 rfl
  refine ends_setV ?_ (by simp) ?_
  · simp; omega
  rintro l25 rfl
  refine ends_skip ⟨rfl, ?_, by simp, by simp⟩
  have e3 : ((2 : ℤ) + 3 * (I.n : ℤ)).toNat = 2 + 3 * I.n := by omega
  simp [RegsA, h0, h1, e3, hB', h4, hh, tableBase]
  ring_nf

/-- A store at a natural address. -/
theorem ends_storeA {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (A : ℕ) (hAv : a.val ⟨loc, μ⟩ = (A : ℤ)) (hAlt : A < lim.space)
    (ha : a.Safe lim ⟨loc, μ⟩) (he : e.Safe lim ⟨loc, μ⟩) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s ⟨loc, Function.update μ A (e.val ⟨loc, μ⟩)⟩
      (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) ⟨loc, μ⟩ T Q := by
  refine ends_storeB ha he ?_ hT ?_
  · rw [hAv]; exact ⟨by omega, by exact_mod_cast hAlt⟩
  · rw [hAv, Int.toNat_natCast]; exact h

section
variable {m : ℕ} (I : Instance m)

/-- Memory facts kept through the setup phase; `i` power cells are written. -/
def Keep (i : ℕ) (μ : ℕ → ℤ) : Prop :=
  (μ (header I) = (dmax I : ℤ) ∧ μ (header I + 1) = ((header I + 16 : ℕ) : ℤ)) ∧
  (∀ addr < (encode I).length, μ addr = Light.memOf (encode I) addr) ∧
  (∀ j : Fin I.n, μ (header I + 16 + j.val) = (a I j : ℤ)) ∧
  (∀ r < i, μ (header I + 18 + 5 * I.n + r) = ((dmax I + 1) ^ r : ℕ))

lemma keep_update {i : ℕ} {μ : ℕ → ℤ} (A : ℕ) (w : ℤ)
    (hA : (header I + 2 ≤ A ∧ A < header I + 16) ∨ header I + 18 + 5 * I.n + i ≤ A)
    (h : Keep I i μ) : Keep I i (Function.update μ A w) := by
  have hlen := encode_length I
  obtain ⟨⟨h01, h02⟩, h1, h2, h3⟩ := h
  refine ⟨⟨?_, ?_⟩, fun addr ha => ?_, fun j => ?_, fun r hr => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h01
  · rw [Function.update_of_ne (by omega)]; exact h02
  · rw [Function.update_of_ne (by omega)]; exact h1 addr ha
  · rw [Function.update_of_ne (by have := j.2; omega)]; exact h2 j
  · rw [Function.update_of_ne (by omega)]; exact h3 r hr

lemma keep_step {i : ℕ} {μ : ℕ → ℤ} (h : Keep I i μ) :
    Keep I (i + 1) (Function.update μ (header I + 18 + 5 * I.n + i) ((dmax I + 1) ^ i : ℕ)) := by
  have hlen := encode_length I
  obtain ⟨⟨h01, h02⟩, h1, h2, h3⟩ := h
  refine ⟨⟨?_, ?_⟩, fun addr ha => ?_, fun j => ?_, fun r hr => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h01
  · rw [Function.update_of_ne (by omega)]; exact h02
  · rw [Function.update_of_ne (by omega)]; exact h1 addr ha
  · rw [Function.update_of_ne (by have := j.2; omega)]; exact h2 j
  · rcases Nat.lt_or_ge r i with hri | hri
    · rw [Function.update_of_ne (by omega)]; exact h3 r hri
    · have : r = i := by omega
      subst this; simp

/-- Invariant of the power loop, `r` rounds left. -/
def Inv1 (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = m - i ∧ i ≤ m ∧ RegsA I σ.loc ∧ σ.loc 9 = ((dmax I + 1) ^ i : ℕ) ∧
    σ.loc 25 = (i : ℤ) ∧ Keep I i σ.mem

end

theorem loop1 {m : ℕ} (I : Instance m) (hS : recordStart I ≤ lim.space)
    (hW : (recordStart I : ℤ) ≤ lim.word) :
    ∀ r σ, Inv1 I r σ → Ends lim P d
      (.while (v 25 <' v 1) (statements [
            .store (v 6 +' v 25) (v 9), .set 9 (v 9 *' (v 5 +' k 1)), increment 25]))
      σ (r * (3 + 1 + 20) + 3 + 1) (Inv1 I 0) := by
  have hR : ((2 + 3 * I.n + 18 + 5 * I.n + 2 * m + 3 * tableSize I : ℕ) : ℤ) ≤ recordStart I := by
    have : recordStart I = 2 + 3 * I.n + 18 + 5 * I.n + 2 * m + 3 * tableSize I +
      3 * m * tableSize I := rfl
    omega
  have hh : header I = 2 + 3 * I.n := rfl
  apply ends_while (Inv1 I) 20
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l9, l25, hK⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, l1] at hc
    have hi' : i < m := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hpow : (dmax I + 1) ^ (i + 1) ≤ tableSize I := pow_le_tableSize I (by omega)
    have hpow' : (((dmax I + 1) ^ i : ℕ) : ℤ) * ((dmax I : ℤ) + 1) =
        (((dmax I + 1) ^ (i + 1) : ℕ) : ℤ) := by push_cast; ring
    generalize recordStart I = R at hR hS hW
    push_cast at hR
    simp only [statements_cons, statements_nil, increment]
    refine ends_storeA (header I + 18 + 5 * I.n + i) ?_ ?_ ?_ (by simp) (by simp) ?_
    · simp [l6, l25]
    · omega
    · simp [l6, l25, abs_le]; omega
    refine ends_setV ?_ (by simp) ?_
    · have hZ : ((dmax I : ℤ) + 1) ^ i * ((dmax I : ℤ) + 1) ≤ (tableSize I : ℤ) := by
        rw [← pow_succ]; exact_mod_cast hpow
      simp only [Expr.Safe, Expr.val, Op.eval, l9, l5, abs_le]
      push_cast
      have hd1 : (dmax I : ℤ) + 1 ≤ tableSize I := by
        have := pow_le_tableSize I (i := 1) (by omega); simp at this; exact_mod_cast this
      have : (0 : ℤ) ≤ ((dmax I : ℤ) + 1) ^ i * ((dmax I : ℤ) + 1) := by positivity
      exact ⟨trivial, ⟨trivial, by omega, by omega, by omega⟩, by omega, by omega⟩
    rintro l' rfl
    refine ends_setV ?_ (by simp) ?_
    · simp [abs_le, l25]; omega
    rintro l'' rfl
    refine ends_skip ⟨i + 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
    · simp only [RegsA, Function.update_apply]
      simp [l1, l2, l3, l4, l5, l6, l7, l8]
    · simp only [Function.update_apply]; simp [l9, l5]; ring
    · simp [l25]
    · simp only [Expr.val, l9]
      exact keep_step I hK
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, l1] at hc
    have hi' : i = m := by omega
    subst hi'
    exact ⟨_, by omega, le_rfl, ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l9, l25, hK⟩

section
variable {m : ℕ} (I : Instance m)

def RegsB (loc : ℕ → ℤ) : Prop :=
  RegsA I loc ∧ loc 9 = (tableSize I : ℤ) ∧ loc 10 = ((tableBase I + 3 * tableSize I : ℕ) : ℤ) ∧
    loc 12 = (recordStart I : ℤ)

def HB (μ : ℕ → ℤ) : Prop :=
  μ (header I + 2) = (tableBase I : ℤ) ∧ μ (header I + 3) = (tableSize I : ℤ) ∧
    μ (header I + 4) = (recordStart I : ℤ)

def listB : List Stmt := [
  .set 10 (v 8 +' k 3 *' v 9),
  .set 11 (v 10 +' k 3 *' v 1 *' v 9), .set 12 (v 11),
  .store (v 3 +' k 2) (v 8), .store (v 3 +' k 3) (v 9),
  .store (v 3 +' k 4) (v 11), .set 25 (k 0)]

/-- Invariant of the zeroing loop, `r` rounds left. -/
def Inv2 (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = tableSize I - i ∧ i ≤ tableSize I ∧ RegsB I σ.loc ∧ σ.loc 25 = (i : ℤ) ∧
    Keep I m σ.mem ∧ HB I σ.mem ∧ ∀ addr, tableBase I ≤ addr → addr < tableBase I + 3 * i → σ.mem addr = 0

end

lemma recordStart_eq {m : ℕ} (I : Instance m) :
    (recordStart I : ℤ) = (tableBase I : ℤ) + 3 * (tableSize I : ℤ) +
      3 * (m : ℤ) * (tableSize I : ℤ) := by
  simp [recordStart]

lemma tableBase_eq {m : ℕ} (I : Instance m) :
    tableBase I = header I + 18 + 5 * I.n + 2 * m := rfl

theorem phaseB {m : ℕ} (I : Instance m) (hS : recordStart I ≤ lim.space)
    (hW : (recordStart I : ℤ) ≤ lim.word) (loc μ : ℕ → ℤ)
    (hA : RegsA I loc) (h9 : loc 9 = ((dmax I + 1) ^ m : ℕ)) (hK : Keep I m μ) :
    Ends lim P d (statements (listB)) ⟨loc, μ⟩ 60
      (fun τ => RegsB I τ.loc ∧ τ.loc 25 = 0 ∧ Keep I m τ.mem ∧ HB I τ.mem) := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hA
  have h9' : loc 9 = (tableSize I : ℤ) := h9
  have hRe := recordStart_eq I
  have hN := tableSize_pos I
  have hmN : 3 * (m : ℤ) ≤ 3 * (m : ℤ) * (tableSize I : ℤ) := by
    have : 3 * (m : ℤ) * 1 ≤ 3 * (m : ℤ) * (tableSize I : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by positivity)
    simpa using this
  have hmN0 : (0 : ℤ) ≤ 3 * (m : ℤ) * (tableSize I : ℤ) := by positivity
  have htb := tableBase_eq I
  have hh : header I = 2 + 3 * I.n := rfl
  simp only [listB, statements_cons, statements_nil]
  refine ends_setV ?_ (by simp) ?_
  · simp [abs_le, l8, h9']; omega
  rintro l' rfl
  refine ends_setV ?_ (by simp) ?_
  · simp [abs_le, l8, h9', l1]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega, by omega⟩
  rintro l'' rfl
  refine ends_setV (by simp) (by simp) ?_
  rintro l''' rfl
  refine ends_storeA (header I + 2) ?_ ?_ (by simp [abs_le, l3]; omega) (by simp) (by simp) ?_
  · simp [l3]
  · omega
  refine ends_storeA (header I + 3) ?_ ?_ (by simp [abs_le, l3]; omega) (by simp) (by simp) ?_
  · simp [l3]
  · omega
  refine ends_storeA (header I + 4) ?_ ?_ (by simp [abs_le, l3]; omega) (by simp) (by simp) ?_
  · simp [l3]
  · omega
  refine ends_setV (by simp; omega) (by simp) ?_
  rintro l4' rfl
  refine ends_skip ⟨⟨?_, ?_, ?_, ?_⟩, by simp, ?_, ?_⟩
  · simp only [RegsA, Function.update_apply]
    simp [l1, l2, l3, l4, l5, l6, l7, l8]
  · simp [h9']
  · simp [l8, h9']
  · simp [l8, h9', l1, hRe]
  · exact keep_update I _ _ (Or.inl ⟨by omega, by omega⟩)
      (keep_update I _ _ (Or.inl ⟨by omega, by omega⟩)
        (keep_update I _ _ (Or.inl ⟨by omega, by omega⟩) hK))
  · have e2 : ((header I : ℤ) + 2).toNat = header I + 2 := by omega
    have e3 : ((header I : ℤ) + 3).toNat = header I + 3 := by omega
    have e4 : ((header I : ℤ) + 4).toNat = header I + 4 := by omega
    refine ⟨?_, ?_, ?_⟩ <;> simp [Function.update_apply, l3, e2, e3, e4, l8, h9', l1, hRe]

theorem loop2 {m : ℕ} (I : Instance m) (hS : recordStart I ≤ lim.space)
    (hW : (recordStart I : ℤ) ≤ lim.word) :
    ∀ r σ, Inv2 I r σ → Ends lim P d
      (.while (v 25 <' v 9) (statements [
            .store (v 8 +' k 3 *' v 25) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 1) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 2) (k 0), increment 25]))
      σ (r * (3 + 1 + 30) + 3 + 1) (Inv2 I 0) := by
  have hRe := recordStart_eq I
  have hmN0 : (0 : ℤ) ≤ 3 * (m : ℤ) * (tableSize I : ℤ) := by positivity
  apply ends_while (Inv2 I) 30
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l9, l10, l12⟩, l25, hK, hHB, hZ⟩
  dsimp only at *
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, l9] at hc
    have hi' : i < tableSize I := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have htb := tableBase_eq I
    simp only [statements_cons, statements_nil, increment]
    refine ends_storeA (tableBase I + 3 * i) ?_ ?_ ?_ (by simp; omega) (by simp) ?_
    · simp [l8, l25]
    · omega
    · simp [l8, l25, abs_le]; omega
    refine ends_storeA (tableBase I + 3 * i + 1) ?_ ?_ ?_ (by simp; omega) (by simp) ?_
    · simp [l8, l25]
    · omega
    · simp [l8, l25, abs_le]; omega
    refine ends_storeA (tableBase I + 3 * i + 2) ?_ ?_ ?_ (by simp; omega) (by simp) ?_
    · simp [l8, l25]
    · omega
    · simp [l8, l25, abs_le]; omega
    refine ends_setV ?_ (by simp) ?_
    · simp [abs_le, l25]; omega
    rintro l' rfl
    refine ends_skip ⟨i + 1, by omega, by omega, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩,
      ?_, ?_, ?_, ?_⟩ <;> simp only [Function.update_apply]
    all_goals try simp [l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l12, l25]
    · exact keep_update I _ _ (Or.inr (by omega))
        (keep_update I _ _ (Or.inr (by omega)) (keep_update I _ _ (Or.inr (by omega)) hK))
    · obtain ⟨b2, b3, b4⟩ := hHB
      have hh : header I = 2 + 3 * I.n := rfl
      refine ⟨?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact b2
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact b3
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact b4
    · intro addr h1 h2 n2 n1 n0
      exact hZ addr h1 (by omega)
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, l9] at hc
    have hi' : i = tableSize I := by omega
    exact ⟨i, by omega, hi, ⟨⟨l1, l2, l3, l4, l5, l6, l7, l8⟩, l9, l10, l12⟩, l25, hK, hHB, hZ⟩

theorem ends_one {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) : Ends lim P d (statements [s]) σ T Q := by
  obtain ⟨σ', c, hE, hc, hq⟩ := h
  exact ⟨σ', c + 0, Exec.seq hE Exec.skip, by omega, hq⟩

/-- The table after initialisation: exactly the zero vector is reachable, with weight 0. -/
lemma table_init {m : ℕ} (I : Instance m) (μ : ℕ → ℤ)
    (hZ : ∀ addr, tableBase I ≤ addr → addr < tableBase I + 3 * tableSize I → μ addr = 0) :
    ∀ x ∈ loads I,
      match algTable I 0 x with
      | ⊥ => (Function.update μ (tableBase I) 1) (tableBase I + 3 * loadIndex I x) = 0
      | (w : ℕ) => (Function.update μ (tableBase I) 1) (tableBase I + 3 * loadIndex I x) = 1 ∧
          (Function.update μ (tableBase I) 1) (tableBase I + 3 * loadIndex I x + 1) = w := by
  intro x hx
  have hlt := loadIndex_lt I x hx
  have hN := tableSize_pos I
  simp only [algTable]
  split_ifs with h0
  · subst h0
    rw [loadIndex_zero]
    refine ⟨by simp, ?_⟩
    rw [Function.update_of_ne (by omega), hZ _ (by omega) (by omega)]
    simp
  · have hp := loadIndex_pos I x h0
    show Function.update μ (tableBase I) 1 (tableBase I + 3 * loadIndex I x) = 0
    rw [Function.update_of_ne (by omega), hZ _ (by omega) (by omega)]

end LawlerCompress.LM35B.SU

end -- Solutions.WIP_LM35B_U_Setup

section -- Solutions.WIP_LM35B_U_Child
set_option autoImplicit false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM32 LawlerCompress.LM34U LawlerCompress.LM35B.SU

set_option maxHeartbeats 1000000 in
theorem setup_bl :
    ∀ m : ℕ, 1 ≤ m → ∃ C c₀ : ℕ, 0 < C ∧ ∀ c : ℕ, c₀ ≤ c →
    ∀ I : Instance m, 1 ≤ I.n → EDD I → ∀ S : ℕ, recordStart I ≤ S → S ≤ wordBase I ^ c →
    ∀ σ : Light.State,
      σ.loc 4 = ((header I + 16 : ℕ) : ℤ) →
      σ.mem (header I) = (dmax I : ℤ) →
      σ.mem (header I + 1) = ((header I + 16 : ℕ) : ℤ) →
      (∀ j : Fin I.n, σ.mem (header I + 16 + j.val) = (a I j : ℤ)) →
      (∀ addr < (encode I).length, σ.mem addr = Light.memOf (encode I) addr) →
      Light.Ends (limits I c S 2) algorithm2BacklinkProgram 1
        (statements [
          .set 1 (M (k 0)), .set 2 (M (k 1)),
          .set 3 (k 2 +' k 3 *' v 2), .set 5 (M (v 3)),
          .set 6 (v 3 +' k 18 +' k 5 *' v 2),
          .set 7 (v 6 +' v 1), .set 8 (v 7 +' v 1),
          .set 9 (k 1), .set 25 (k 0),
          .while (v 25 <' v 1) (statements [
            .store (v 6 +' v 25) (v 9), .set 9 (v 9 *' (v 5 +' k 1)), increment 25]),
          .set 10 (v 8 +' k 3 *' v 9),
          .set 11 (v 10 +' k 3 *' v 1 *' v 9), .set 12 (v 11),
          .store (v 3 +' k 2) (v 8), .store (v 3 +' k 3) (v 9),
          .store (v 3 +' k 4) (v 11), .set 25 (k 0),
          .while (v 25 <' v 9) (statements [
            .store (v 8 +' k 3 *' v 25) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 1) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 2) (k 0), increment 25]),
          .store (v 8) (k 1), .set 13 (k 0)])
        σ (C * tableSize I) (fun τ =>
          (τ.loc 1 = (m : ℤ) ∧ τ.loc 2 = (I.n : ℤ) ∧ τ.loc 3 = (header I : ℤ) ∧
            τ.loc 4 = ((header I + 16 : ℕ) : ℤ) ∧ τ.loc 5 = (dmax I : ℤ) ∧
            τ.loc 6 = ((header I + 18 + 5 * I.n : ℕ) : ℤ) ∧
            τ.loc 7 = ((header I + 18 + 5 * I.n + m : ℕ) : ℤ) ∧
            τ.loc 8 = (tableBase I : ℤ) ∧ τ.loc 9 = (tableSize I : ℤ) ∧
            τ.loc 10 = ((tableBase I + 3 * tableSize I : ℕ) : ℤ)) ∧
          τ.loc 13 = 0 ∧
          (∀ addr < (encode I).length, τ.mem addr = Light.memOf (encode I) addr) ∧
          (∀ j : Fin I.n, τ.mem (header I + 16 + j.val) = (a I j : ℤ)) ∧
          (∀ r < m, τ.mem (header I + 18 + 5 * I.n + r) = ((dmax I + 1) ^ r : ℕ)) ∧
          (∀ x ∈ loads I,
            match algTable I 0 x with
            | ⊥ => τ.mem (tableBase I + 3 * loadIndex I x) = 0
            | (w : ℕ) => τ.mem (tableBase I + 3 * loadIndex I x) = 1 ∧
                τ.mem (tableBase I + 3 * loadIndex I x + 1) = w) ∧
          τ.loc 12 = (recordStart I : ℤ) ∧
          τ.mem (header I) = (dmax I : ℤ) ∧
          τ.mem (header I + 1) = ((header I + 16 : ℕ) : ℤ) ∧
          τ.mem (header I + 2) = (tableBase I : ℤ) ∧
          τ.mem (header I + 3) = (tableSize I : ℤ) ∧
          τ.mem (header I + 4) = (recordStart I : ℤ) ∧
          τ.mem (tableBase I + 2) = 0) := by
  intro m hm
  refine ⟨300, 1, by norm_num, ?_⟩
  intro c hc I hn _hedd S hS0 hSw σ h4 hB hB1 hA hin
  have hS : recordStart I ≤ (limits I c S 2).space := hS0
  have hW : (recordStart I : ℤ) ≤ (limits I c S 2).word := by
    simp only [limits]; exact_mod_cast le_trans hS0 hSw
  generalize limits I c S 2 = lim at hS hW
  have hNm := tableSize_ge I hn
  have hN := tableSize_pos I
  have htb := tableBase_eq I
  have hlen := encode_length I
  obtain ⟨loc, μ⟩ := σ
  dsimp only at h4 hB hB1 hA hin
  show Ends lim algorithm2BacklinkProgram 1 (statements (listA ++ ([.while (v 25 <' v 1) (statements [
            .store (v 6 +' v 25) (v 9), .set 9 (v 9 *' (v 5 +' k 1)), increment 25])] ++
      (listB ++ ([.while (v 25 <' v 9) (statements [
            .store (v 8 +' k 3 *' v 25) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 1) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 2) (k 0), increment 25])] ++
        [.store (v 8) (k 1), .set 13 (k 0)]))))) _ _ _
  refine ends_mono (T := 100 + ((m * (3 + 1 + 20) + 3 + 1) + (60 +
      ((tableSize I * (3 + 1 + 30) + 3 + 1) + 20)))) ?_ (by nlinarith) (fun _ h => h)
  refine ends_statements_append _ _ (ends_mono (phaseA I hS hW loc μ h4 hB hin) le_rfl ?_)
  rintro ⟨l1, μ1⟩ ⟨hμ1, hRA, h9, h25⟩
  dsimp only at hμ1 hRA h9 h25
  subst hμ1
  refine ends_statements_append _ _ (ends_one (ends_mono
    (loop1 I hS hW m ⟨l1, _⟩ ⟨0, by clear * -; omega, by clear * -; omega, hRA, by simpa using h9, by simpa using h25,
      ⟨⟨hB, hB1⟩, hin, hA, fun r hr => absurd hr (by clear * -; omega)⟩⟩) le_rfl ?_))
  rintro ⟨l2, μ2⟩ ⟨i, hi0, him, hRA2, h92, h252, hK2⟩
  dsimp only at hi0 him hRA2 h92 h252 hK2
  have him' : i = m := by clear * - hi0 him; omega
  subst i
  refine ends_statements_append _ _ (ends_mono (phaseB I hS hW l2 μ2 hRA2 h92 hK2) le_rfl ?_)
  rintro ⟨l3, μ3⟩ ⟨hRB, h253, hK3, hHB3⟩
  dsimp only at hRB h253 hK3 hHB3
  refine ends_statements_append _ _ (ends_one (ends_mono
    (loop2 I hS hW (tableSize I) ⟨l3, μ3⟩ ⟨0, by clear * -; omega, by clear * -; omega, hRB, by simpa using h253, hK3,
      hHB3, fun addr h1 h2 => absurd h2 (by clear * - h1; omega)⟩) le_rfl ?_))
  rintro ⟨l4, μ4⟩ ⟨j, hj0, hjN, hRB4, h254, hK4, hHB4, hZ4⟩
  dsimp only at hj0 hjN hRB4 h254 hK4 hHB4 hZ4
  have hjN' : j = tableSize I := by clear * - hj0 hjN; omega
  subst hjN'
  obtain ⟨⟨r1, r2, r3, r4, r5, r6, r7, r8⟩, r9, r10, r12⟩ := hRB4
  have hRe := recordStart_eq I
  have hmN0 : (0 : ℤ) ≤ 3 * (m : ℤ) * (tableSize I : ℤ) := by positivity
  simp only [statements_cons, statements_nil]
  refine ends_storeA (tableBase I) (by simp [r8]) (by clear * - hS hRe hmN0 hN; omega) (by simp)
    (by simp; clear * - hS hW hRe hmN0 hN; omega) (by simp) ?_
  refine ends_setV (by simp; clear * - hS hW hRe hmN0 hN; omega) (by simp) ?_
  rintro l5 rfl
  obtain ⟨⟨k01, k02⟩, k1, k2, k3⟩ :=
    keep_update I (tableBase I) ((k 1).val ⟨l4, μ4⟩) (Or.inr (by clear * - htb; omega)) hK4
  obtain ⟨b2, b3, b4⟩ := hHB4
  have hh : header I = 2 + 3 * I.n := rfl
  have htb' : header I + 4 < tableBase I := by rw [htb]; clear * -; omega
  have m2 : Function.update μ4 (tableBase I) ((k 1).val ⟨l4, μ4⟩) (header I + 2) = (tableBase I : ℤ) := by
    rw [Function.update_of_ne (by clear * - htb'; omega)]; exact b2
  have m3 : Function.update μ4 (tableBase I) ((k 1).val ⟨l4, μ4⟩) (header I + 3) = (tableSize I : ℤ) := by
    rw [Function.update_of_ne (by clear * - htb'; omega)]; exact b3
  have m4 : Function.update μ4 (tableBase I) ((k 1).val ⟨l4, μ4⟩) (header I + 4) = (recordStart I : ℤ) := by
    rw [Function.update_of_ne (by clear * - htb'; omega)]; exact b4
  have m5 : Function.update μ4 (tableBase I) ((k 1).val ⟨l4, μ4⟩) (tableBase I + 2) = 0 := by
    rw [Function.update_of_ne (by clear * -; omega)]; exact hZ4 _ (by clear * -; omega) (by clear * - hN; omega)
  refine ends_skip ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, k1, k2, k3,
    table_init I μ4 hZ4, ?_, k01, k02, m2, m3, m4, m5⟩
  all_goals (simp only [Function.update_apply, Nat.reduceEqDiff, ↓reduceIte])
  all_goals first
    | assumption
    | simp only [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12]
    | simp [r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r12]

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_U_Child

section -- Solutions.WIP_LM34S_Rules
set_option autoImplicit false

namespace LawlerCompress.LM34S
open Light LawlerCompress.TardyJobs

variable {lim : Limits} {P : Program} {d : ℕ}

theorem ends_mono {s : Stmt} {σ : State} {T T' : ℕ} {Q Q' : State → Prop}
    (h : Ends lim P d s σ T Q) (hT : T ≤ T') (hQ : ∀ σ', Q σ' → Q' σ') :
    Ends lim P d s σ T' Q' := by
  obtain ⟨σ', c, hE, hc, hq⟩ := h
  exact ⟨σ', c, hE, le_trans hc hT, hQ _ hq⟩

theorem ends_skip {σ : State} {T : ℕ} {Q : State → Prop} (h : Q σ) :
    Ends lim P d .skip σ T Q := ⟨σ, 0, Exec.skip, Nat.zero_le _, h⟩

theorem ends_skip_inv {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d .skip σ T Q) : Q σ := by
  obtain ⟨σ', c, hE, -, hq⟩ := h
  cases hE; exact hq

theorem ends_seq {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ : ℕ} {Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q := by
  obtain ⟨σ', c, hE, hc, σ'', c', hE', hc', hq⟩ := h
  exact ⟨σ'', c + c', Exec.seq hE hE', by omega, hq⟩

theorem ends_seq_inv {s₁ s₂ : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d (.seq s₁ s₂) σ T Q) :
    ∃ T₁ T₂, T₁ + T₂ ≤ T ∧ Ends lim P d s₁ σ T₁ fun σ' => Ends lim P d s₂ σ' T₂ Q := by
  obtain ⟨σ'', c, hE, hc, hq⟩ := h
  cases hE with
  | seq h1 h2 => exact ⟨_, _, hc, _, _, h1, le_rfl, _, _, h2, le_rfl, hq⟩

theorem ends_statements_append (L₁ L₂ : List Stmt) {σ : State} {T₁ T₂ : ℕ}
    {Q : State → Prop}
    (h : Ends lim P d (statements L₁) σ T₁ fun σ' => Ends lim P d (statements L₂) σ' T₂ Q) :
    Ends lim P d (statements (L₁ ++ L₂)) σ (T₁ + T₂) Q := by
  induction L₁ generalizing σ T₁ with
  | nil =>
    have := ends_skip_inv h
    simp only [List.nil_append]
    exact ends_mono this (by omega) (fun _ h => h)
  | cons a L ih =>
    simp only [statements, List.cons_append, List.foldr_cons] at h ⊢
    obtain ⟨Ta, TL, hle, h'⟩ := ends_seq_inv h
    have : Ends lim P d (.seq a (statements (L ++ L₂))) σ (Ta + (TL + T₂)) Q :=
      ends_seq (ends_mono h' le_rfl fun σ' h'' => ih h'')
    exact ends_mono this (by omega) (fun _ h => h)

theorem ends_set {σ : State} {T x : ℕ} {e : Expr} {Q : State → Prop} (hs : e.Safe lim σ)
    (hT : e.cost + 1 ≤ T) (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) :
    Ends lim P d (.set x e) σ T Q := ⟨_, _, Exec.set hs, hT, h⟩

theorem ends_store {σ : State} {T : ℕ} {a e : Expr} {Q : State → Prop} (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hA : lim.Addr (a.val σ)) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ T Q := ⟨_, _, Exec.store ha he hA, hT, h⟩

theorem ends_ite {σ : State} {T : ℕ} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop}
    (hc : c.Safe lim σ) (T' : ℕ) (hT : c.cost + 1 + T' ≤ T)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T' Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T' Q) :
    Ends lim P d (.ite c s₁ s₂) σ T Q := by
  by_cases hh : c.Holds σ
  · obtain ⟨σ', k, hE, hk, hq⟩ := h₁ hh
    exact ⟨σ', _, Exec.iteTrue hc hh hE, by omega, hq⟩
  · obtain ⟨σ', k, hE, hk, hq⟩ := h₂ hh
    exact ⟨σ', _, Exec.iteFalse hc hh hE, by omega, hq⟩

/-- Loop rule with a decreasing natural variant and a uniform per-round budget. -/
theorem ends_while {c : Cond} {s : Stmt} {Q : State → Prop} (Inv : ℕ → State → Prop) (b : ℕ)
    (hstep : ∀ r σ, Inv r σ → c.Safe lim σ ∧
      (c.Holds σ → 0 < r ∧ Ends lim P d s σ b (Inv (r - 1))) ∧ (¬ c.Holds σ → Q σ)) :
    ∀ r σ, Inv r σ → Ends lim P d (.while c s) σ (r * (c.cost + 1 + b) + c.cost + 1) Q := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro σ hI
    obtain ⟨hs, ht, hf⟩ := hstep r σ hI
    by_cases hh : c.Holds σ
    · obtain ⟨hr, σ', k, hE, hk, hI'⟩ := ht hh
      obtain ⟨σ'', k', hE', hk', hq⟩ := ih (r - 1) (by omega) σ' hI'
      refine ⟨σ'', _, Exec.whileTrue hs hh hE hE', ?_, hq⟩
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hk'
      have : (r' + 1) * (c.cost + 1 + b) = r' * (c.cost + 1 + b) + (c.cost + 1 + b) := by ring
      omega
    · exact ⟨σ, _, Exec.whileFalse hs hh, by nlinarith, hf hh⟩

theorem ends_call {σ : State} {T p x : ℕ} {args : List Expr} {body : Stmt} {Q : State → Prop}
    (T' : ℕ) (ha : ∀ e ∈ args, e.Safe lim σ) (hp : P[p]? = some body) (hd : d < lim.depth)
    (h : Ends lim P (d + 1) body ⟨frame (args.map (·.val σ)), σ.mem⟩ T'
      fun σ' => Q ⟨Function.update σ.loc x (σ'.loc 0), σ'.mem⟩)
    (hT : (args.map Expr.cost).sum + 2 + T' ≤ T) : Ends lim P d (.call p args x) σ T Q := by
  obtain ⟨σ', k, hE, hk, hq⟩ := h
  exact ⟨_, _, Exec.call ha hp hd hE, by omega, hq⟩

theorem ends_seqThen {s₁ s₂ : Stmt} {σ : State} {T₁ T₂ : ℕ} {R Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ R) (h' : ∀ σ', R σ' → Ends lim P d s₂ σ' T₂ Q) :
    Ends lim P d (.seq s₁ s₂) σ (T₁ + T₂) Q :=
  ends_seq (ends_mono h le_rfl h')

theorem ends_setThen {σ : State} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim σ)
    (h : Ends lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } T Q) :
    Ends lim P d (.seq (.set x e) s) σ (e.cost + 1 + T) Q :=
  ends_seq (ends_set hs le_rfl h)

theorem ends_storeThen {σ : State} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (h : Ends lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) } T Q) :
    Ends lim P d (.seq (.store a e) s) σ (a.cost + e.cost + 1 + T) Q :=
  ends_seq (ends_store ha he hA le_rfl h)

theorem ends_set' {σ : State} {x : ℕ} {e : Expr} {Q : State → Prop} (hs : e.Safe lim σ)
    (h : Q { σ with loc := Function.update σ.loc x (e.val σ) }) :
    Ends lim P d (.set x e) σ (e.cost + 1) Q := ends_set hs le_rfl h

theorem ends_store' {σ : State} {a e : Expr} {Q : State → Prop} (ha : a.Safe lim σ)
    (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (h : Q { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }) :
    Ends lim P d (.store a e) σ (a.cost + e.cost + 1) Q := ends_store ha he hA le_rfl h

theorem ends_ite' {σ : State} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop} {T : ℕ}
    (hc : c.Safe lim σ)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ T Q) (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ T Q) :
    Ends lim P d (.ite c s₁ s₂) σ (c.cost + 1 + T) Q := ends_ite hc T le_rfl h₁ h₂

theorem statements_cons (a : Stmt) (L : List Stmt) :
    statements (a :: L) = .seq a (statements L) := rfl

theorem statements_nil : statements [] = .skip := rfl

theorem ends_setB {σ : State} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim σ) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s { σ with loc := Function.update σ.loc x (e.val σ) } (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) σ T Q :=
  ends_mono (ends_setThen hs h) (by omega) (fun _ h => h)

theorem ends_storeB {σ : State} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim σ) (he : e.Safe lim σ) (hA : lim.Addr (a.val σ))
    (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s { σ with mem := Function.update σ.mem (a.val σ).toNat (e.val σ) }
      (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) σ T Q :=
  ends_mono (ends_storeThen ha he hA h) (by omega) (fun _ h => h)

theorem ends_seqB {s₁ s₂ : Stmt} {σ : State} {T : ℕ} (T₁ : ℕ) {R Q : State → Prop}
    (h : Ends lim P d s₁ σ T₁ R) (h' : ∀ σ', R σ' → Ends lim P d s₂ σ' (T - T₁) Q)
    (hT : T₁ ≤ T) :
    Ends lim P d (.seq s₁ s₂) σ T Q :=
  ends_mono (ends_seqThen h h') (by omega) (fun _ h => h)

theorem ends_iteB {σ : State} {c : Cond} {s₁ s₂ : Stmt} {Q : State → Prop} {T : ℕ}
    (hc : c.Safe lim σ) (hT : c.cost + 1 ≤ T)
    (h₁ : c.Holds σ → Ends lim P d s₁ σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d s₂ σ (T - (c.cost + 1)) Q) :
    Ends lim P d (.ite c s₁ s₂) σ T Q := ends_ite hc _ (by omega) h₁ h₂

theorem ends_storeV {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (ha : a.Safe lim ⟨loc, μ⟩) (he : e.Safe lim ⟨loc, μ⟩) (hA : lim.Addr (a.val ⟨loc, μ⟩))
    (hT : a.cost + e.cost + 1 ≤ T)
    (h : ∀ μ', μ' = Function.update μ (a.val ⟨loc, μ⟩).toNat (e.val ⟨loc, μ⟩) →
      Ends lim P d s ⟨loc, μ'⟩ (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) ⟨loc, μ⟩ T Q :=
  ends_storeB ha he hA hT (h _ rfl)

theorem ends_setV {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (hs : e.Safe lim ⟨loc, μ⟩) (hT : e.cost + 1 ≤ T)
    (h : ∀ loc', loc' = Function.update loc x (e.val ⟨loc, μ⟩) →
      Ends lim P d s ⟨loc', μ⟩ (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) ⟨loc, μ⟩ T Q :=
  ends_setB hs hT (h _ rfl)

end LawlerCompress.LM34S

end -- Solutions.WIP_LM34S_Rules

section -- Solutions.WIP_LM34S_Index
set_option autoImplicit false

namespace LawlerCompress.LM34S
open LawlerCompress.TardyJobs

/-- `loadIndex` on `loads` as the base-`(dmax+1)` digit map. -/
def digits {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ∈ loads I) :
    Fin m → Fin (dmax I + 1) :=
  fun r => ⟨x r, by
    have := (Fintype.mem_piFinset.1 hx) r
    simpa using this⟩

lemma loadIndex_eq_digits {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ∈ loads I) :
    loadIndex I x = (finFunctionFinEquiv (digits I x hx) : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

lemma loadIndex_lt {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ∈ loads I) :
    loadIndex I x < tableSize I := by
  rw [loadIndex_eq_digits I x hx]; exact (finFunctionFinEquiv (digits I x hx)).isLt

lemma loadIndex_inj {m : ℕ} (I : Instance m) (x y : Fin m → ℕ) (hx : x ∈ loads I)
    (hy : y ∈ loads I) (h : loadIndex I x = loadIndex I y) : x = y := by
  rw [loadIndex_eq_digits I x hx, loadIndex_eq_digits I y hy] at h
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext r
  have := congrArg (fun f => (f r : ℕ)) this
  simpa [digits] using this

lemma loadIndex_surj {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < tableSize I) :
    ∃ x ∈ loads I, loadIndex I x = i := by
  let f := (finFunctionFinEquiv (m := dmax I + 1) (n := m)).symm ⟨i, hi⟩
  have hx : (fun r => (f r : ℕ)) ∈ loads I := by
    simp only [loads, Fintype.mem_piFinset, Finset.mem_range]
    intro r; exact (f r).isLt
  refine ⟨_, hx, ?_⟩
  rw [loadIndex_eq_digits I _ hx]
  have : digits I _ hx = f := by funext r; rfl
  rw [this]; simp [f]

end LawlerCompress.LM34S

end -- Solutions.WIP_LM34S_Index

section -- Solutions.WIP_LM34S_Scan
set_option autoImplicit false

namespace LawlerCompress.LM34S
open Light LawlerCompress.TardyJobs

lemma wordBase_ge {m : ℕ} (I : Instance m) : 2 ≤ wordBase I := by
  unfold wordBase; omega

def G {m : ℕ} (I : Instance m) (i : ℕ) : WithBot ℕ :=
  ((loads I).filter (fun x => loadIndex I x < i)).sup (algTable I I.n)

lemma G_succ {m : ℕ} (I : Instance m) (i : ℕ) (x : Fin m → ℕ) (hx : x ∈ loads I)
    (hxi : loadIndex I x = i) : G I (i + 1) = max (G I i) (algTable I I.n x) := by
  unfold G
  have : (loads I).filter (fun y => loadIndex I y < i + 1) =
      insert x ((loads I).filter (fun y => loadIndex I y < i)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hy, hlt⟩
      by_cases h : loadIndex I y = i
      · left; exact loadIndex_inj I y x hy hx (h.trans hxi.symm)
      · right; exact ⟨hy, by omega⟩
    · rintro (rfl | ⟨hy, hlt⟩)
      · exact ⟨hx, by omega⟩
      · exact ⟨hy, by omega⟩
  rw [this, Finset.sup_insert]
  exact max_comm _ _

lemma G_top {m : ℕ} (I : Instance m) : G I (tableSize I) = algMaximum I := by
  unfold G algMaximum
  congr 1
  apply Finset.filter_true_of_mem
  intro x hx; exact loadIndex_lt I x hx

lemma G_final {m : ℕ} (I : Instance m) (V : ℕ)
    (hV : (V : WithBot ℕ) = max 0 (G I (tableSize I))) : V = algValue I := by
  rw [G_top, algMaximum_eq_value] at hV
  have : max (0 : WithBot ℕ) (algValue I : WithBot ℕ) = (algValue I : WithBot ℕ) :=
    max_eq_right (by exact_mod_cast Nat.zero_le _)
  rw [this] at hV
  exact_mod_cast hV

/-- Loop invariant of the final scan; `r` counts the remaining rounds. -/
def ScanInv {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = tableSize I - i ∧ i ≤ tableSize I ∧ σ.mem = μ ∧
    σ.loc 3 = (header I : ℤ) ∧ σ.loc 8 = (tableBase I : ℤ) ∧
    σ.loc 9 = (tableSize I : ℤ) ∧ σ.loc 25 = (i : ℤ) ∧
    ∃ V : ℕ, σ.loc 0 = (V : ℤ) ∧ (V : WithBot ℕ) = max 0 (G I i)

end LawlerCompress.LM34S

end -- Solutions.WIP_LM34S_Scan

section -- Solutions.WIP_LM34R_Facts
set_option autoImplicit false

namespace LawlerCompress.LM34R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S

/-! ## The input encoding -/

lemma flatMap_three {α β : Type} (f : α → List β) (hf : ∀ a, (f a).length = 3) :
    ∀ (L : List α) (j t : ℕ) (hj : j < L.length), t < 3 →
      (L.flatMap f)[3 * j + t]? = (f L[j])[t]?
  | [], j, t, hj, _ => by simp at hj
  | a :: L, 0, t, _, ht => by
      simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hf]; exact ht)]
  | a :: L, j + 1, t, hj, ht => by
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [hf]; omega), hf]
      have : 3 * (j + 1) + t - 3 = 3 * j + t := by omega
      rw [this]
      exact flatMap_three f hf L j t (by simp at hj; omega) ht

lemma encode_eq {m : ℕ} (I : Instance m) : encode I =
    ([m, I.n] ++ (List.finRange I.n).flatMap (fun j => [I.p j, I.d j, I.w j])).map
      (Nat.cast : ℕ → ℤ) := by
  unfold encode; simp [← List.map_eq_flatMap]

lemma finRange_get {n i : ℕ} (h : i < n) : (List.finRange n)[i]? = some ⟨i, h⟩ := by
  rw [List.getElem?_eq_getElem (by simpa using h)]; simp

lemma encode_get {m : ℕ} (I : Instance m) (j : Fin I.n) (t : ℕ) (ht : t < 3) :
    Light.memOf (encode I) (2 + 3 * j.val + t) =
      (([I.p j, I.d j, I.w j] : List ℤ)).getD t 0 := by
  unfold Light.memOf
  rw [encode_eq]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  rw [show 2 + 3 * j.val + t = 3 * j.val + t + 2 by omega]
  rw [List.getElem?_append_right (by simp)]
  simp only [List.length_cons, List.length_nil, Nat.add_sub_cancel]
  rw [flatMap_three (fun j : Fin I.n => ([I.p j, I.d j, I.w j] : List ℕ)) (by simp)
    (List.finRange I.n) j.val t (by simp) ht]
  interval_cases t <;> simp

lemma encode_p {m : ℕ} (I : Instance m) (j : Fin I.n) :
    Light.memOf (encode I) (2 + 3 * j.val + 0) = I.p j := by
  rw [encode_get I j 0 (by norm_num)]; rfl

lemma encode_d {m : ℕ} (I : Instance m) (j : Fin I.n) :
    Light.memOf (encode I) (2 + 3 * j.val + 1) = I.d j := by
  rw [encode_get I j 1 (by norm_num)]; rfl

lemma encode_w {m : ℕ} (I : Instance m) (j : Fin I.n) :
    Light.memOf (encode I) (2 + 3 * j.val + 2) = I.w j := by
  rw [encode_get I j 2 (by norm_num)]; rfl

lemma encode_length {m : ℕ} (I : Instance m) : (encode I).length = 2 + 3 * I.n := by
  rw [encode_eq]; simp [List.length_flatMap]; ring

/-! ## Instance facts -/

lemma d_le_dmax {m : ℕ} (I : Instance m) (j : Fin I.n) : I.d j ≤ dmax I :=
  Finset.le_sup (f := I.d) (Finset.mem_univ _)

lemma w_le_total {m : ℕ} (I : Instance m) (j : Fin I.n) : I.w j ≤ totalWeight I := by
  unfold totalWeight
  exact Finset.single_le_sum (f := I.w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

/-- Partial weight sums. -/
def wsum {m : ℕ} (I : Instance m) (k : ℕ) : ℕ :=
  ∑ j : Fin I.n, if j.val < k then I.w j else 0

lemma wsum_le {m : ℕ} (I : Instance m) (k : ℕ) : wsum I k ≤ totalWeight I := by
  unfold wsum totalWeight
  apply Finset.sum_le_sum; intro j _; split_ifs <;> omega

lemma wsum_succ {m : ℕ} (I : Instance m) (k : ℕ) (hk : k < I.n) :
    wsum I (k + 1) = wsum I k + I.w ⟨k, hk⟩ := by
  unfold wsum
  have : ∀ j : Fin I.n, (if j.val < k + 1 then I.w j else 0) =
      (if j.val < k then I.w j else 0) + (if j = ⟨k, hk⟩ then I.w j else 0) := by
    intro j
    by_cases h1 : j.val < k
    · have : j ≠ ⟨k, hk⟩ := fun h => by rw [h] at h1; simp at h1
      simp [h1, this, show j.val < k + 1 by omega]
    · by_cases h2 : j.val = k
      · have : j = ⟨k, hk⟩ := Fin.ext h2
        simp [this]
      · have : j ≠ ⟨k, hk⟩ := fun h => h2 (by rw [h])
        simp [h1, this, show ¬ j.val < k + 1 by omega]
  rw [Finset.sum_congr rfl (fun j _ => this j), Finset.sum_add_distrib]
  simp

lemma algTable_le {m : ℕ} (I : Instance m) :
    ∀ k x, algTable I k x ≤ ((wsum I k : ℕ) : WithBot ℕ)
  | 0, x => by
      simp only [algTable]
      split_ifs
      · exact_mod_cast Nat.zero_le _
      · exact bot_le
  | k + 1, x => by
      simp only [algTable]
      split_ifs with hx
      · split
        · exact le_trans (algTable_le I k x) (by exact_mod_cast
            (show wsum I k ≤ wsum I (k + 1) by
              unfold wsum; apply Finset.sum_le_sum; intro j _; split_ifs <;> omega))
        · rename_i j hj
          have hk : k < I.n := by
            by_contra h; rw [List.getElem?_eq_none (by simp; omega)] at hj; simp at hj
          have hjk : j = ⟨k, hk⟩ := by
            rw [finRange_get hk] at hj
            exact (Option.some.inj hj).symm
          subst hjk
          rw [wsum_succ I k hk]
          apply max_le
          · exact le_trans (algTable_le I k x) (by exact_mod_cast Nat.le_add_right _ _)
          · apply Finset.sup_le
            intro r _
            split_ifs
            · have := algTable_le I k (Function.update x r (x r - I.p ⟨k, hk⟩))
              have h2 : algTable I k (Function.update x r (x r - I.p ⟨k, hk⟩)) +
                  ((I.w ⟨k, hk⟩ : ℕ) : WithBot ℕ) ≤
                  ((wsum I k : ℕ) : WithBot ℕ) + ((I.w ⟨k, hk⟩ : ℕ) : WithBot ℕ) :=
                add_le_add_left this _
              exact le_trans h2 (by norm_cast)
            · exact bot_le
      · exact bot_le

lemma algTable_val_le {m : ℕ} (I : Instance m) (k : ℕ) (x : Fin m → ℕ) (w : ℕ)
    (h : algTable I k x = (w : WithBot ℕ)) : w ≤ totalWeight I := by
  have := algTable_le I k x
  rw [h] at this
  exact le_trans (WithBot.coe_le_coe.1 this) (wsum_le I k)

/-- The candidate value of `x` with the job in round `i` on machine `r`. -/
noncomputable def cand {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (x : Fin m → ℕ)
    (r : Fin m) : WithBot ℕ :=
  algTable I i (Function.update x r (x r - I.p ⟨i, hi⟩)) + ((I.w ⟨i, hi⟩ : ℕ) : WithBot ℕ)

lemma algTable_succ {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (x : Fin m → ℕ)
    (hx : x ∈ loads I) :
    algTable I (i + 1) x = max (algTable I i x)
      (Finset.univ.sup fun r : Fin m =>
        if I.p ⟨i, hi⟩ ≤ x r ∧ x r ∈ cbar I ⟨i, hi⟩ then cand I i hi x r else ⊥) := by
  rw [algTable, if_pos hx, finRange_get hi]
  rfl

lemma cand_le_succ {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (x : Fin m → ℕ)
    (hx : x ∈ loads I) (r : Fin m) (h1 : I.p ⟨i, hi⟩ ≤ x r) (h2 : x r ∈ cbar I ⟨i, hi⟩) :
    cand I i hi x r ≤ algTable I (i + 1) x := by
  rw [algTable_succ I i hi x hx]
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (Finset.le_sup (f := fun r : Fin m =>
    if I.p ⟨i, hi⟩ ≤ x r ∧ x r ∈ cbar I ⟨i, hi⟩ then cand I i hi x r else ⊥)
    (Finset.mem_univ r))
  simp [h1, h2]

lemma old_le_succ {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (x : Fin m → ℕ)
    (hx : x ∈ loads I) : algTable I i x ≤ algTable I (i + 1) x := by
  rw [algTable_succ I i hi x hx]; exact le_max_left _ _

/-! ## `loadIndex` arithmetic -/

lemma loadIndex_update {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (r : Fin m) (y : ℕ) :
    loadIndex I (Function.update x r y) + x r * (dmax I + 1) ^ r.val =
      loadIndex I x + y * (dmax I + 1) ^ r.val := by
  unfold loadIndex
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r),
    ← Finset.add_sum_erase (s := Finset.univ) (f := fun q => x q * (dmax I + 1) ^ q.val) (a := r)
      (Finset.mem_univ r)]
  have : ∑ q ∈ Finset.univ.erase r, Function.update x r y q * (dmax I + 1) ^ q.val =
      ∑ q ∈ Finset.univ.erase r, x q * (dmax I + 1) ^ q.val := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [this]
  simp only [Function.update_self]
  ring

lemma update_mem_loads {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ∈ loads I) (r : Fin m)
    (y : ℕ) (hy : y ≤ dmax I) : Function.update x r y ∈ loads I := by
  simp only [loads, Fintype.mem_piFinset, Finset.mem_range] at hx ⊢
  intro q
  by_cases h : q = r
  · subst h; simp; omega
  · rw [Function.update_of_ne h]; exact hx q

lemma mem_loads_le {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ∈ loads I) (r : Fin m) :
    x r ≤ dmax I := by
  simp only [loads, Fintype.mem_piFinset, Finset.mem_range] at hx
  have := hx r; omega

/-! ## Insertion of a coordinate into a tuple of `m - 1` digits -/

/-- Coordinate `q` of the vector obtained by inserting `t` at position `r` into `u`. -/
def insN (u : ℕ → ℕ) (r t : ℕ) (q : ℕ) : ℕ :=
  if q = r then t else if q < r then u q else u (q - 1)

def ins (m : ℕ) (u : ℕ → ℕ) (r t : ℕ) : Fin m → ℕ := fun q => insN u r t q.val

/-- Deleting coordinate `r`. -/
def del {m : ℕ} (x : Fin m → ℕ) (r : ℕ) : ℕ → ℕ := fun q =>
  if h : (if q < r then q else q + 1) < m then x ⟨_, h⟩ else 0

lemma ins_del {m : ℕ} (x : Fin m → ℕ) (r : Fin m) : ins m (del x r.val) r.val (x r) = x := by
  funext q
  simp only [ins, insN, del]
  by_cases h1 : q.val = r.val
  · simp [Fin.ext h1]
  · by_cases h2 : q.val < r.val
    · simp [h1, h2]
    · simp only [h1, h2, if_false]
      have h3 : ¬ (q.val - 1 < r.val) := by omega
      simp only [h3, if_false]
      have h4 : q.val - 1 + 1 = q.val := by omega
      simp [h4]

lemma del_le {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (hx : x ∈ loads I) (r q : ℕ) :
    del x r q ≤ dmax I := by
  unfold del; split_ifs
  · exact mem_loads_le I x hx _
  · exact Nat.zero_le _
  · exact mem_loads_le I x hx _
  · exact Nat.zero_le _

lemma ins_mem_loads {m : ℕ} (I : Instance m) (u : ℕ → ℕ) (hu : ∀ q, u q ≤ dmax I) (r t : ℕ)
    (ht : t ≤ dmax I) : ins m u r t ∈ loads I := by
  simp only [loads, Fintype.mem_piFinset, Finset.mem_range]
  intro q; simp only [ins, insN]
  split_ifs
  · omega
  · have := hu q.val; omega
  · have := hu (q.val - 1); omega

lemma ins_at {m : ℕ} (u : ℕ → ℕ) (r : Fin m) (t : ℕ) : ins m u r.val t r = t := by
  simp [ins, insN]

lemma ins_eq_of {m : ℕ} (u u' : ℕ → ℕ) (r t : ℕ) (hr : r < m) (h : ∀ q, q + 1 < m → u q = u' q) :
    ins m u r t = ins m u' r t := by
  funext q
  simp only [ins, insN]
  have := q.isLt
  split_ifs with h1 h2
  · rfl
  · exact h _ (by omega)
  · exact h _ (by omega)

lemma loadIndex_ins {m : ℕ} (I : Instance m) (u : ℕ → ℕ) (r t : ℕ) :
    loadIndex I (ins m u r t) =
      ∑ q ∈ Finset.range m, insN u r t q * (dmax I + 1) ^ q := by
  unfold loadIndex ins
  exact Fin.sum_univ_eq_sum_range (fun q => insN u r t q * (dmax I + 1) ^ q) m

/-! ## The odometer: tuples of `m - 1` digits as numbers -/

/-- The number with base-`(dmax+1)` digits `u 0, …, u (m-2)`. -/
def nu {m : ℕ} (I : Instance m) (u : ℕ → ℕ) : ℕ :=
  ∑ q ∈ Finset.range (m - 1), u q * (dmax I + 1) ^ q

lemma geom (dd : ℕ) : ∀ j : ℕ, (∑ q ∈ Finset.range j, dd * (dd + 1) ^ q) + 1 = (dd + 1) ^ j
  | 0 => by simp
  | j + 1 => by
      rw [Finset.sum_range_succ, pow_succ]
      have := geom dd j
      nlinarith

lemma sum_le_geom (dd M : ℕ) (u : ℕ → ℕ) (hu : ∀ q, q < M → u q ≤ dd) :
    (∑ q ∈ Finset.range M, u q * (dd + 1) ^ q) + 1 ≤ (dd + 1) ^ M := by
  rw [← geom dd M]
  have : ∑ q ∈ Finset.range M, u q * (dd + 1) ^ q ≤ ∑ q ∈ Finset.range M, dd * (dd + 1) ^ q :=
    Finset.sum_le_sum fun q hq => Nat.mul_le_mul_right _ (hu q (Finset.mem_range.1 hq))
  omega

lemma nu_lt {m : ℕ} (I : Instance m) (u : ℕ → ℕ) (hu : ∀ q, q + 1 < m → u q ≤ dmax I) :
    nu I u < (dmax I + 1) ^ (m - 1) := by
  have := sum_le_geom (dmax I) (m - 1) u (fun q hq => hu q (by omega))
  unfold nu; omega

lemma nu_inj {m : ℕ} (I : Instance m) (u u' : ℕ → ℕ) (hu : ∀ q, q + 1 < m → u q ≤ dmax I)
    (hu' : ∀ q, q + 1 < m → u' q ≤ dmax I) (h : nu I u = nu I u') :
    ∀ q, q + 1 < m → u q = u' q := by
  let f : Fin (m - 1) → Fin (dmax I + 1) := fun q => ⟨u q, by have := hu q (by omega); omega⟩
  let f' : Fin (m - 1) → Fin (dmax I + 1) := fun q => ⟨u' q, by have := hu' q (by omega); omega⟩
  have e : ∀ (g : Fin (m - 1) → Fin (dmax I + 1)) (v : ℕ → ℕ), (∀ q : Fin (m - 1), (g q : ℕ) = v q) →
      (finFunctionFinEquiv g : ℕ) = nu I v := by
    intro g v hg
    rw [finFunctionFinEquiv_apply, nu]
    rw [← Fin.sum_univ_eq_sum_range (fun q => v q * (dmax I + 1) ^ q) (m - 1)]
    apply Finset.sum_congr rfl; intro q _; rw [hg q]
  have hff : f = f' := by
    apply finFunctionFinEquiv.injective
    apply Fin.ext
    rw [e f u (fun _ => rfl), e f' u' (fun _ => rfl), h]
  intro q hq
  have := congrArg (fun g => (g ⟨q, by omega⟩ : ℕ)) hff
  simpa [f, f'] using this

/-- One carry step of the odometer. -/
lemma nu_carry {m : ℕ} (I : Instance m) (u : ℕ → ℕ) (j : ℕ) (hj : j + 1 < m)
    (hlow : ∀ q, q < j → u q = dmax I) :
    nu I (fun q => if q < j then 0 else if q = j then u j + 1 else u q) = nu I u + 1 := by
  unfold nu
  set B := dmax I + 1
  have hterm : ∀ q ∈ Finset.range (m - 1),
      u q * B ^ q + (if q = j then B ^ q else 0) =
        (if q < j then 0 else if q = j then u j + 1 else u q) * B ^ q +
          (if q < j then dmax I * B ^ q else 0) := by
    intro q _
    by_cases h1 : q < j
    · simp [h1, hlow q h1, show q ≠ j by omega]
    · by_cases h2 : q = j
      · subst h2; simp; ring
      · simp [h1, h2]
  have hs := Finset.sum_congr rfl hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
  rw [Finset.sum_ite_eq' (Finset.range (m - 1)) j (fun q => B ^ q)] at hs
  rw [if_pos (Finset.mem_range.2 (by omega))] at hs
  have hf : ∑ q ∈ Finset.range (m - 1), (if q < j then dmax I * B ^ q else 0) =
      ∑ q ∈ Finset.range j, dmax I * B ^ q := by
    rw [← Finset.sum_filter]
    congr 1
    ext q; simp; omega
  rw [hf] at hs
  have hg : (∑ q ∈ Finset.range j, dmax I * B ^ q) + 1 = B ^ j := geom (dmax I) j
  beta_reduce
  omega

lemma nu_full {m : ℕ} (I : Instance m) (u : ℕ → ℕ) (hlow : ∀ q, q + 1 < m → u q = dmax I) :
    nu I u + 1 = (dmax I + 1) ^ (m - 1) := by
  unfold nu
  rw [← geom (dmax I) (m - 1)]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq; rw [hlow q (by simp at hq; omega)]

end LawlerCompress.LM34R

end -- Solutions.WIP_LM34R_Facts

section -- Solutions.WIP_LM34R_Rules
set_option autoImplicit false

namespace LawlerCompress.LM34R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S

section Rules
variable {lim : Limits} {P : Program} {d : ℕ}

theorem exec_statements_append : ∀ (l1 l2 : List Stmt) {σ σ' σ'' : State} {c1 c2 : ℕ},
    Exec lim P d (statements l1) σ σ' c1 → Exec lim P d (statements l2) σ' σ'' c2 →
    Exec lim P d (statements (l1 ++ l2)) σ σ'' (c1 + c2)
  | [], l2, σ, σ', σ'', c1, c2, h1, h2 => by
      have h1' : Exec lim P d .skip σ σ' c1 := h1
      cases h1'
      simpa using h2
  | s :: l, l2, σ, σ', σ'', c1, c2, h1, h2 => by
      have h1' : Exec lim P d (.seq s (statements l)) σ σ' c1 := h1
      cases h1' with
      | seq ha hb =>
        have := Exec.seq ha (exec_statements_append l l2 hb h2)
        rw [← Nat.add_assoc] at this
        exact this

theorem exec_statements_split : ∀ (l1 l2 : List Stmt) {σ σ'' : State} {c : ℕ},
    Exec lim P d (statements (l1 ++ l2)) σ σ'' c →
    ∃ σ' c1 c2, c = c1 + c2 ∧ Exec lim P d (statements l1) σ σ' c1 ∧
      Exec lim P d (statements l2) σ' σ'' c2
  | [], l2, σ, σ'', c, h => ⟨σ, 0, c, by simp, Exec.skip, by simpa using h⟩
  | s :: l, l2, σ, σ'', c, h => by
      have h' : Exec lim P d (.seq s (statements (l ++ l2))) σ σ'' c := h
      cases h' with
      | seq ha hb =>
        obtain ⟨σ', c1, c2, hc, e1, e2⟩ := exec_statements_split l l2 hb
        exact ⟨σ', _ + c1, c2, by omega, Exec.seq ha e1, e2⟩

/-- Flatten a sequence of two statement lists. -/
theorem ends_flat (L R : List Stmt) {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d (statements (L ++ R)) σ T Q) :
    Ends lim P d (.seq (statements L) (statements R)) σ T Q := by
  obtain ⟨σ'', c, hE, hc, hq⟩ := h
  obtain ⟨σ', c1, c2, rfl, e1, e2⟩ := exec_statements_split L R hE
  exact ⟨σ'', c1 + c2, Exec.seq e1 e2, hc, hq⟩

theorem ends_assoc {a b c : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d (.seq a (.seq b c)) σ T Q) : Ends lim P d (.seq (.seq a b) c) σ T Q := by
  obtain ⟨σ', k, hE, hk, hq⟩ := h
  cases hE with
  | seq e1 e2 =>
    cases e2 with
    | seq e2 e3 => exact ⟨σ', _, Exec.seq (Exec.seq e1 e2) e3, by omega, hq⟩

theorem ends_skipSeq {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) : Ends lim P d (.seq .skip s) σ T Q := by
  obtain ⟨σ', c, hE, hc, hq⟩ := h
  exact ⟨σ', 0 + c, Exec.seq Exec.skip hE, by omega, hq⟩

theorem ends_iteSeq {s₁ s₂ rest : Stmt} {σ : State} {c : Cond} {T : ℕ} {Q : State → Prop}
    (hc : c.Safe lim σ) (hT : c.cost + 1 ≤ T)
    (h₁ : c.Holds σ → Ends lim P d (.seq s₁ rest) σ (T - (c.cost + 1)) Q)
    (h₂ : ¬ c.Holds σ → Ends lim P d (.seq s₂ rest) σ (T - (c.cost + 1)) Q) :
    Ends lim P d (.seq (.ite c s₁ s₂) rest) σ T Q := by
  by_cases hh : c.Holds σ
  · obtain ⟨σ'', k, hE, hk, hq⟩ := h₁ hh
    cases hE with
    | seq e1 e2 =>
      exact ⟨σ'', _, Exec.seq (Exec.iteTrue hc hh e1) e2, by omega, hq⟩
  · obtain ⟨σ'', k, hE, hk, hq⟩ := h₂ hh
    cases hE with
    | seq e1 e2 =>
      exact ⟨σ'', _, Exec.seq (Exec.iteFalse hc hh e1) e2, by omega, hq⟩

theorem ends_setN {loc μ : ℕ → ℤ} {T x : ℕ} {e : Expr} {s : Stmt} {Q : State → Prop}
    (V : ℤ) (hv : e.val ⟨loc, μ⟩ = V) (hs : e.Safe lim ⟨loc, μ⟩) (hT : e.cost + 1 ≤ T)
    (h : Ends lim P d s ⟨Function.update loc x V, μ⟩ (T - (e.cost + 1)) Q) :
    Ends lim P d (.seq (.set x e) s) ⟨loc, μ⟩ T Q := by
  refine ends_setB hs hT ?_
  rw [hv]; exact h

theorem ends_storeN {loc μ : ℕ → ℤ} {T : ℕ} {a e : Expr} {s : Stmt} {Q : State → Prop}
    (A : ℕ) (V : ℤ) (hAv : a.val ⟨loc, μ⟩ = (A : ℤ)) (hAlt : A < lim.space)
    (hv : e.val ⟨loc, μ⟩ = V)
    (ha : a.Safe lim ⟨loc, μ⟩) (he : e.Safe lim ⟨loc, μ⟩) (hT : a.cost + e.cost + 1 ≤ T)
    (h : Ends lim P d s ⟨loc, Function.update μ A V⟩ (T - (a.cost + e.cost + 1)) Q) :
    Ends lim P d (.seq (.store a e) s) ⟨loc, μ⟩ T Q := by
  refine ends_storeB ha he ?_ hT ?_
  · rw [hAv]; exact ⟨by omega, by exact_mod_cast hAlt⟩
  · rw [hAv, Int.toNat_natCast, hv]; exact h

theorem ends_skip' {σ : State} {T : ℕ} {Q : State → Prop} (h : Q σ) :
    Ends lim P d (statements []) σ T Q := ends_skip h

end Rules

@[simp] lemma toNat_add_nat (a b : ℕ) : ((a : ℤ) + (b : ℤ)).toNat = a + b := by omega

/-- Registers outside `S` agree with `loc0`. -/
def Keep (S : ℕ → Prop) (loc0 loc : ℕ → ℤ) : Prop := ∀ y, ¬ S y → loc y = loc0 y

lemma keep_refl (S : ℕ → Prop) (loc : ℕ → ℤ) : Keep S loc loc := fun _ _ => rfl

lemma keep_upd {S : ℕ → Prop} {loc0 loc : ℕ → ℤ} (h : Keep S loc0 loc) (x : ℕ) (hx : S x)
    (V : ℤ) : Keep S loc0 (Function.update loc x V) := by
  intro y hy
  rw [Function.update_of_ne (fun h' : y = x => hy (h' ▸ hx))]
  exact h y hy

lemma keep_mono {S S' : ℕ → Prop} {loc0 loc : ℕ → ℤ} (h : Keep S loc0 loc)
    (hS : ∀ y, S y → S' y) : Keep S' loc0 loc := fun y hy => h y (fun h' => hy (hS y h'))

lemma keep_trans {S : ℕ → Prop} {loc0 loc1 loc : ℕ → ℤ} (h1 : Keep S loc0 loc1)
    (h2 : Keep S loc1 loc) : Keep S loc0 loc := fun y hy => (h2 y hy).trans (h1 y hy)

end LawlerCompress.LM34R

end -- Solutions.WIP_LM34R_Rules

section -- Solutions.WIP_LM35B_RPos
set_option autoImplicit false

namespace LawlerCompress.LM35R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35B

section Layout
variable {m : ℕ} (I : Instance m)

def Qs : ℕ := header I + 18 + 5 * I.n
def Ub : ℕ := Qs I + m
def Fb : ℕ := tableBase I + 3 * tableSize I

lemma tableBase_eq : tableBase I = Ub I + m := by unfold tableBase Ub Qs; ring
lemma recordStart_eq : recordStart I = Fb I + 3 * m * tableSize I := by
  unfold recordStart Fb; ring

/-- The table, for round `k`, as stored in `μ`. -/
def TabI (k : ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ x ∈ loads I,
    match algTable I k x with
    | ⊥ => μ (tableBase I + 3 * loadIndex I x) = 0
    | (w : ℕ) => μ (tableBase I + 3 * loadIndex I x) = 1 ∧
        μ (tableBase I + 3 * loadIndex I x + 1) = w

end Layout

/-- The registers that are fixed during round `i`. -/
structure Regs {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (loc : ℕ → ℤ) : Prop where
  r1 : loc 1 = (m : ℤ)
  r2 : loc 2 = (I.n : ℤ)
  r3 : loc 3 = (header I : ℤ)
  r4 : loc 4 = ((header I + 16 : ℕ) : ℤ)
  r5 : loc 5 = (dmax I : ℤ)
  r6 : loc 6 = (Qs I : ℤ)
  r7 : loc 7 = (Ub I : ℤ)
  r8 : loc 8 = (tableBase I : ℤ)
  r9 : loc 9 = (tableSize I : ℤ)
  r10 : loc 10 = (Fb I : ℤ)
  r13 : loc 13 = (i : ℤ)
  r14 : loc 14 = (I.p ⟨i, hi⟩ : ℤ)
  r15 : loc 15 = (I.w ⟨i, hi⟩ : ℤ)
  r16 : loc 16 = (I.d ⟨i, hi⟩ : ℤ)

lemma regs_keep {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {loc0 loc : ℕ → ℤ}
    {S : ℕ → Prop} (R : Regs I i hi loc0) (hS : ∀ y, S y → 17 ≤ y ∨ y = 12)
    (h : Keep S loc0 loc) : Regs I i hi loc := by
  have k : ∀ y, y < 17 → y ≠ 12 → loc y = loc0 y := fun y hy hy' =>
    h y (fun h' => by have := hS y h'; omega)
  exact ⟨(k 1 (by norm_num) (by norm_num)).trans R.r1, (k 2 (by norm_num) (by norm_num)).trans R.r2,
    (k 3 (by norm_num) (by norm_num)).trans R.r3, (k 4 (by norm_num) (by norm_num)).trans R.r4,
    (k 5 (by norm_num) (by norm_num)).trans R.r5, (k 6 (by norm_num) (by norm_num)).trans R.r6,
    (k 7 (by norm_num) (by norm_num)).trans R.r7, (k 8 (by norm_num) (by norm_num)).trans R.r8,
    (k 9 (by norm_num) (by norm_num)).trans R.r9, (k 10 (by norm_num) (by norm_num)).trans R.r10,
    (k 13 (by norm_num) (by norm_num)).trans R.r13, (k 14 (by norm_num) (by norm_num)).trans R.r14,
    (k 15 (by norm_num) (by norm_num)).trans R.r15, (k 16 (by norm_num) (by norm_num)).trans R.r16⟩

/-- Static facts of round `i`. -/
structure Env {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (lim : Limits) (μ0 : ℕ → ℤ) :
    Prop where
  hm : 1 ≤ m
  hn : 1 ≤ I.n
  hS : recordStart I ≤ lim.space
  hW : (recordStart I : ℤ) ≤ lim.word
  hWS : (lim.space : ℤ) ≤ lim.word
  hW2 : 2 * (totalWeight I : ℤ) ≤ lim.word
  strides : ∀ r < m, μ0 (Qs I + r) = ((dmax I + 1) ^ r : ℕ)
  tab : TabI I i μ0
  enc : ∀ addr < (encode I).length, μ0 addr = Light.memOf (encode I) addr
  endp : ∀ j : Fin I.n, μ0 (header I + 16 + j.val) = (a I j : ℤ)

section
variable {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits} {μ0 : ℕ → ℤ}

lemma Env.tableSize_pos (_E : Env I i hi lim μ0) : 1 ≤ tableSize I :=
  Nat.one_le_pow _ _ (Nat.succ_pos _)

lemma Env.rs (_E : Env I i hi lim μ0) : Fb I + 3 * m * tableSize I = recordStart I :=
  (recordStart_eq I).symm

lemma Env.lay (_E : Env I i hi lim μ0) :
    Qs I = header I + 18 + 5 * I.n ∧ Ub I = Qs I + m ∧ tableBase I = Ub I + m ∧
      Fb I = tableBase I + 3 * tableSize I ∧
      recordStart I = Fb I + 3 * (m * tableSize I) ∧ header I = 2 + 3 * I.n :=
  ⟨rfl, rfl, tableBase_eq I, rfl, by rw [recordStart_eq]; ring, rfl⟩

lemma Env.space (E : Env I i hi lim μ0) : Fb I + 3 * (m * tableSize I) ≤ lim.space := by
  have h := E.hS; rw [recordStart_eq, Nat.mul_assoc] at h; exact h

lemma Env.wordN (E : Env I i hi lim μ0) {z : ℕ} (hz : z ≤ recordStart I) :
    |(z : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (by positivity)]
  exact le_trans (by exact_mod_cast hz) E.hW

lemma Env.wordZ (E : Env I i hi lim μ0) {z : ℤ} {n : ℕ} (h : z = n) (hz : n ≤ recordStart I) :
    |z| ≤ lim.word := by rw [h]; exact E.wordN hz

lemma Env.pow_le (E : Env I i hi lim μ0) (r : ℕ) (hr : r < m) :
    (dmax I + 1) ^ r ≤ tableSize I := by
  unfold tableSize; exact Nat.pow_le_pow_right (by omega) hr.le

lemma Env.B_le (E : Env I i hi lim μ0) : dmax I + 1 ≤ tableSize I := by
  unfold tableSize; exact Nat.le_self_pow (by have := E.hm; omega) _

lemma Env.N_le (E : Env I i hi lim μ0) : tableSize I ≤ recordStart I := by
  rw [recordStart_eq]; unfold Fb; omega

end

/-- Scratch registers of the position loop. -/
def SP (y : ℕ) : Prop := y = 20 ∨ y = 21 ∨ y = 25 ∨ y = 26 ∨ y = 28

def PosInv {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (u : ℕ → ℕ) (r t : ℕ) (loc0 : ℕ → ℤ)
    (n' : ℕ) (σ : State) : Prop :=
  ∃ j, n' = m - j ∧ j ≤ m ∧ σ.mem = μ ∧ Keep SP loc0 σ.loc ∧ σ.loc 25 = (j : ℤ) ∧
    σ.loc 26 = ((if r < j then j - 1 else j : ℕ) : ℤ) ∧
    σ.loc 20 = ((∑ q ∈ Finset.range j, insN u r t q * (dmax I + 1) ^ q : ℕ) : ℤ) ∧
    (r < j → σ.loc 21 = (((dmax I + 1) ^ r : ℕ) : ℤ))

lemma partial_le {m : ℕ} (I : Instance m) (u : ℕ → ℕ) (hu : ∀ q, u q ≤ dmax I) (r t : ℕ)
    (ht : t ≤ dmax I) (j : ℕ) (hj : j ≤ m) :
    ∑ q ∈ Finset.range j, insN u r t q * (dmax I + 1) ^ q < tableSize I := by
  have h1 : ∑ q ∈ Finset.range j, insN u r t q * (dmax I + 1) ^ q ≤
      ∑ q ∈ Finset.range m, insN u r t q * (dmax I + 1) ^ q :=
    Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 hj)
  rw [← loadIndex_ins] at h1
  have := loadIndex_lt I _ (ins_mem_loads I u hu r t ht)
  omega

theorem pos_loop {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits} {μ0 : ℕ → ℤ}
    {P : Program} {d : ℕ}
    (E : Env I i hi lim μ0) (u : ℕ → ℕ) (hu : ∀ q, u q ≤ dmax I) (r t : ℕ) (hr : r < m)
    (ht : t ≤ dmax I) (μ : ℕ → ℤ) (hF : ∀ a < Ub I, μ a = μ0 a)
    (hD : ∀ q < m, μ (Ub I + q) = (u q : ℤ)) (loc0 : ℕ → ℤ) (R : Regs I i hi loc0)
    (h19 : loc0 19 = (r : ℤ)) (h17 : loc0 17 = (t : ℤ)) :
    ∀ n' σ, PosInv I μ u r t loc0 n' σ → Ends lim P d
      (.while (v 25 <' v 1) (statements [
                  .ite (v 25 =' v 19)
                    (statements [.set 28 (v 17), .set 21 (M (v 6 +' v 25))])
                    (statements [.set 28 (M (v 7 +' v 26)), increment 26]),
                  .set 20 (v 20 +' v 28 *' M (v 6 +' v 25)), increment 25]))
      σ (n' * (3 + 1 + 40) + 3 + 1)
      (fun τ => τ.mem = μ ∧ Keep SP loc0 τ.loc ∧
        τ.loc 20 = (loadIndex I (ins m u r t) : ℤ) ∧
        τ.loc 21 = (((dmax I + 1) ^ r : ℕ) : ℤ)) := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hsp := E.space
  have hN := E.tableSize_pos
  apply ends_while (PosInv I μ u r t loc0) 40
  rintro n' ⟨loc, μ'⟩ ⟨j, rfl, hj, hμ, hK, h25, h26, h20, h21⟩
  dsimp only at *
  subst hμ
  have R' : Regs I i hi loc := regs_keep R (by intro y hy; unfold SP at hy; omega) hK
  have k19 : loc 19 = r := (hK 19 (by unfold SP; omega)).trans h19
  have k17 : loc 17 = t := (hK 17 (by unfold SP; omega)).trans h17
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, h25, R'.r1] at hc
    have hjm : j < m := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have hst : μ' (Qs I + j) = (((dmax I + 1) ^ j : ℕ) : ℤ) := by
      rw [hF _ (by omega)]; exact E.strides j hjm
    have hpj := E.pow_le j hjm
    have hsum := partial_le I u hu r t ht (j + 1) (by omega)
    rw [Finset.sum_range_succ] at hsum
    simp only [statements_cons, statements_nil, increment]
    have hNR := E.N_le
    have a1 : |((Qs I : ℕ) : ℤ) + (j : ℤ)| ≤ lim.word := E.wordZ (n := Qs I + j) (by push_cast; ring) (by omega)
    have a2 : (0 : ℤ) ≤ (Qs I : ℤ) + (j : ℤ) := by positivity
    have a3 : (Qs I : ℤ) + (j : ℤ) < (lim.space : ℤ) := by push_cast; omega
    have a4 : |(j : ℤ) + 1| ≤ lim.word := E.wordZ (n := j + 1) (by push_cast; ring) (by omega)
    have a5 : (1 : ℤ) ≤ lim.word := by
      have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
    refine ends_iteSeq (by simp) (by simp) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, h25, k19] at hc2
      have hjr : j = r := by exact_mod_cast hc2
      subst hjr
      have e1 : insN u j t j = t := by simp [insN]
      rw [e1] at hsum
      have b1 : |(t : ℤ) * (((dmax I + 1) ^ j : ℕ) : ℤ)| ≤ lim.word :=
        E.wordZ (n := t * (dmax I + 1) ^ j) (by push_cast; ring) (by omega)
      have b2 : |((∑ q ∈ Finset.range j, insN u j t q * (dmax I + 1) ^ q : ℕ) : ℤ) +
          (t : ℤ) * (((dmax I + 1) ^ j : ℕ) : ℤ)| ≤ lim.word :=
        E.wordZ (n := ∑ q ∈ Finset.range j, insN u j t q * (dmax I + 1) ^ q + t * (dmax I + 1) ^ j)
          (by push_cast; ring) (by omega)
      refine ends_assoc ?_
      refine ends_setN (t : ℤ) (by simp [k17]) (by simp) (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_assoc ?_
      refine ends_setN (((dmax I + 1) ^ j : ℕ) : ℤ)
        (by simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r6, h25, hst]) ?_ (by simp only [Expr.cost, Cond.cost]; omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r6, h25]
        exact ⟨a1, a2, a3⟩
      refine ends_skipSeq ?_
      refine ends_setN (((∑ q ∈ Finset.range (j + 1), insN u j t q * (dmax I + 1) ^ q : ℕ)) : ℤ)
        ?_ ?_ (by simp only [Expr.cost, Cond.cost]; omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r6, h25, hst, h20]
        rw [Finset.sum_range_succ, e1]; push_cast; ring
      · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r6, h25, hst, h20]
        exact ⟨⟨⟨a1, a2, a3⟩, b1⟩, b2⟩
      refine ends_setN ((j + 1 : ℕ) : ℤ) (by simp [Function.update_apply, h25])
        (by simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, h25]; exact ⟨a5, a4⟩)
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skip' ⟨j + 1, by omega, by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact keep_upd (keep_upd (keep_upd (keep_upd hK 28 (by unfold SP; omega) _) 21
          (by unfold SP; omega) _) 20 (by unfold SP; omega) _) 25 (by unfold SP; omega) _
      · simp
      · simp [Function.update_apply, h26]
      · simp
      · intro _; simp
    · intro hc2
      simp only [Cond.Holds, Expr.val, h25, k19] at hc2
      have hjr : j ≠ r := fun h => hc2 (by rw [h])
      set k26 := (if r < j then j - 1 else j) with hk26
      have hk26m : k26 < m := by rw [hk26]; split_ifs <;> omega
      have hdig : μ' (Ub I + k26) = (u k26 : ℤ) := hD k26 hk26m
      have hins : insN u r t j = u k26 := by
        simp only [insN, hk26]
        split_ifs <;> first | omega | rfl
      rw [hins] at hsum
      have b1 : |(u k26 : ℤ) * (((dmax I + 1) ^ j : ℕ) : ℤ)| ≤ lim.word :=
        E.wordZ (n := u k26 * (dmax I + 1) ^ j) (by push_cast; ring) (by omega)
      have b2 : |((∑ q ∈ Finset.range j, insN u r t q * (dmax I + 1) ^ q : ℕ) : ℤ) +
          (u k26 : ℤ) * (((dmax I + 1) ^ j : ℕ) : ℤ)| ≤ lim.word :=
        E.wordZ (n := ∑ q ∈ Finset.range j, insN u r t q * (dmax I + 1) ^ q + u k26 * (dmax I + 1) ^ j)
          (by push_cast; ring) (by omega)
      have c1 : |((Ub I : ℕ) : ℤ) + (k26 : ℤ)| ≤ lim.word := E.wordZ (n := Ub I + k26) (by push_cast; ring) (by omega)
      have c2 : (0 : ℤ) ≤ (Ub I : ℤ) + (k26 : ℤ) := by positivity
      have c3 : (Ub I : ℤ) + (k26 : ℤ) < (lim.space : ℤ) := by push_cast; omega
      have c4 : |(k26 : ℤ) + 1| ≤ lim.word := E.wordZ (n := k26 + 1) (by push_cast; ring) (by omega)
      refine ends_assoc ?_
      refine ends_setN (u k26 : ℤ) (by simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r7, h26, hdig]) ?_
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r7, h26]
        exact ⟨c1, c2, c3⟩
      refine ends_assoc ?_
      refine ends_setN ((k26 + 1 : ℕ) : ℤ) (by simp [Function.update_apply, h26])
        (by simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, h26]; exact ⟨a5, c4⟩) (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skipSeq ?_
      refine ends_setN (((∑ q ∈ Finset.range (j + 1), insN u r t q * (dmax I + 1) ^ q : ℕ)) : ℤ)
        ?_ ?_ (by simp only [Expr.cost, Cond.cost]; omega) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r6, h25, hst, h20]
        rw [Finset.sum_range_succ, hins]; push_cast; ring
      · simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, R'.r6, h25, hst, h20]
        exact ⟨⟨⟨a1, a2, a3⟩, b1⟩, b2⟩
      refine ends_setN ((j + 1 : ℕ) : ℤ) (by simp [Function.update_apply, h25])
        (by simp only [Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, true_and, and_true, h25]; exact ⟨a5, a4⟩)
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skip' ⟨j + 1, by omega, by omega, rfl, ?_, ?_, ?_, ?_, ?_⟩
      · exact keep_upd (keep_upd (keep_upd (keep_upd hK 28 (by unfold SP; omega) _) 26
          (by unfold SP; omega) _) 20 (by unfold SP; omega) _) 25 (by unfold SP; omega) _
      · simp
      · simp only [Function.update_apply]; simp
        rw [hk26]; split_ifs <;> first | omega | (push_cast; omega)
      · simp
      · intro hrj; simp
        have : r < j := by omega
        exact h21 this
  · intro hc
    simp only [Cond.Holds, Expr.val, h25, R'.r1] at hc
    have hjm : j = m := by have : ¬ (j < m) := fun h => hc (by exact_mod_cast h); omega
    subst hjm
    refine ⟨rfl, hK, ?_, h21 hr⟩
    rw [h20, loadIndex_ins]

end LawlerCompress.LM35R

end -- Solutions.WIP_LM35B_RPos

section -- Solutions.WIP_LM35B_RCarry
set_option autoImplicit false

namespace LawlerCompress.LM35R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35B

def SC (y : ℕ) : Prop := y = 18 ∨ y = 25 ∨ y = 27

/-- Exit states of the carry loop. -/
def CQ {m : ℕ} (I : Instance m) (μb : ℕ → ℤ) (u : ℕ → ℕ) (loc0 : ℕ → ℤ) (σ : State) : Prop :=
  σ.loc 27 = 0 ∧ Keep SC loc0 σ.loc ∧ (∀ a, a < Ub I ∨ Ub I + m ≤ a → σ.mem a = μb a) ∧
  ((σ.loc 18 = 0 ∧ ∃ u' : ℕ → ℕ, (∀ q, u' q ≤ dmax I) ∧ (∀ q < m, σ.mem (Ub I + q) = (u' q : ℤ)) ∧
      nu I u' = nu I u + 1) ∨
    (σ.loc 18 = 1 ∧ nu I u + 1 = (dmax I + 1) ^ (m - 1)))

/-- Running states of the carry loop. -/
def CR {m : ℕ} (I : Instance m) (μb : ℕ → ℤ) (u : ℕ → ℕ) (loc0 : ℕ → ℤ) (n' : ℕ)
    (σ : State) : Prop :=
  ∃ j, n' = m - j ∧ j + 1 ≤ m ∧ σ.loc 27 = 1 ∧ σ.loc 25 = (j : ℤ) ∧ σ.loc 18 = 0 ∧
    Keep SC loc0 σ.loc ∧ (∀ a, a < Ub I ∨ Ub I + m ≤ a → σ.mem a = μb a) ∧
    (∀ q < m, σ.mem (Ub I + q) = ((if q < j then 0 else u q : ℕ) : ℤ)) ∧
    ∀ q < j, u q = dmax I

theorem carry_loop {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits}
    {μ0 : ℕ → ℤ} {P : Program} {d : ℕ} (E : Env I i hi lim μ0) (u : ℕ → ℕ)
    (hu : ∀ q, u q ≤ dmax I) (μb : ℕ → ℤ) (loc0 : ℕ → ℤ) (R : Regs I i hi loc0) :
    ∀ n' σ, (CR I μb u loc0 n' σ ∨ CQ I μb u loc0 σ) → Ends lim P d
      (.while (v 27 =' k 1)
        (.ite (v 25 <' v 1 -' k 1)
          (statements [
            .ite (M (v 7 +' v 25) <' v 5)
              (statements [.store (v 7 +' v 25) (M (v 7 +' v 25) +' k 1),
                .set 27 (k 0)])
              (statements [.store (v 7 +' v 25) (k 0), increment 25])])
          (statements [.set 18 (k 1), .set 27 (k 0)])))
      σ (n' * (3 + 1 + 40) + 3 + 1) (CQ I μb u loc0) := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hsp := E.space
  have hN := E.tableSize_pos
  have hNR := E.N_le
  have hm := E.hm
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  have hmw : |(m : ℤ) - 1| ≤ lim.word := E.wordZ (n := m - 1) (by push_cast [Nat.cast_sub hm]; ring)
    (by have : m ≤ m * tableSize I := Nat.le_mul_of_pos_right m hN; omega)
  have hdw : (dmax I : ℤ) ≤ lim.word := by
    have := E.wordZ (z := (dmax I + 1 : ℕ)) (n := dmax I + 1) rfl
      (by have := E.B_le; omega)
    rw [abs_of_nonneg (by positivity)] at this; push_cast at this; omega
  apply ends_while (fun n' σ => CR I μb u loc0 n' σ ∨ CQ I μb u loc0 σ) 40
  rintro n' ⟨loc, μ⟩ (⟨j, rfl, hj, h27, h25, h18, hK, hFr, hD, hlow⟩ | hQ)
  swap
  · refine ⟨by simp [a5], fun hc => ?_, fun _ => hQ⟩
    exfalso
    have q27 : loc 27 = 0 := hQ.1
    simp only [Cond.Holds, Expr.val] at hc; rw [q27] at hc; simp at hc
  dsimp only at *
  have R' : Regs I i hi loc := regs_keep R (by intro y hy; unfold SC at hy; omega) hK
  refine ⟨by simp [a5], fun _ => ⟨by omega, ?_⟩, fun hc => ?_⟩
  swap
  · exfalso; simp only [Cond.Holds, Expr.val] at hc; rw [h27] at hc; simp at hc
  have c1 : |((Ub I : ℕ) : ℤ) + (j : ℤ)| ≤ lim.word :=
    E.wordZ (n := Ub I + j) (by push_cast; ring) (by omega)
  have c2 : (0 : ℤ) ≤ (Ub I : ℤ) + (j : ℤ) := by positivity
  have c3 : (Ub I : ℤ) + (j : ℤ) < lim.space := by push_cast; omega
  have c4 : |(j : ℤ) + 1| ≤ lim.word := E.wordZ (n := j + 1) (by push_cast; ring) (by omega)
  have dj : μ (Ub I + j) = (u j : ℤ) := by rw [hD j (by omega)]; simp
  have c5 : |(u j : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := u j + 1) (by push_cast; ring) (by have := hu j; have := E.B_le; omega)
  refine ends_iteB (by simp [R'.r1, hmw, a5]) (by simp only [Cond.cost, Expr.cost]; omega) ?_ ?_
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, h25, R'.r1, Nat.cast_one] at hc
    have hjm : j + 1 < m := by omega
    simp only [statements_cons, statements_nil]
    refine ends_iteSeq (by simp [R'.r7, h25, Limits.Addr, c1, c2, c3])
      (by simp only [Cond.cost, Expr.cost]; omega) ?_ ?_
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, h25, R'.r7, R'.r5, toNat_add_nat] at hc2
      rw [dj] at hc2
      have hlt : u j < dmax I := by exact_mod_cast hc2
      refine ends_assoc ?_
      refine ends_storeN (Ub I + j) ((u j + 1 : ℕ) : ℤ) (by simp [R'.r7, h25]) (by omega)
        (by simp [R'.r7, h25, dj]) (by simp [R'.r7, h25, c1])
        (by simp [R'.r7, h25, c1, c2, c3, Limits.Addr, dj, c5, a5])
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_assoc ?_
      refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skipSeq (ends_skip ?_)
      right
      refine ⟨by simp, keep_upd hK 27 (by unfold SC; omega) _, ?_, Or.inl ⟨by simp [h18], ?_⟩⟩
      · intro a ha
        simp only
        rw [Function.update_of_ne (by omega)]; exact hFr a ha
      · refine ⟨fun q => if q < j then 0 else if q = j then u j + 1 else u q, ?_, ?_,
          nu_carry I u j hjm hlow⟩
        · intro q; dsimp only; split_ifs <;> first | omega | exact hu q
        · intro q hq
          simp only
          by_cases hqj : q = j
          · subst hqj; simp
          · rw [Function.update_of_ne (by omega), hD q hq]
            by_cases h1 : q < j <;> simp [h1, hqj]
    · intro hc2
      simp only [Cond.Holds, Expr.val, Op.eval, h25, R'.r7, R'.r5, toNat_add_nat] at hc2
      rw [dj] at hc2
      have hge : u j = dmax I := by have := hu j; have : ¬ ((u j : ℤ) < dmax I) := hc2; omega
      refine ends_assoc ?_
      refine ends_storeN (Ub I + j) 0 (by simp [R'.r7, h25]) (by omega)
        (by simp) (by simp [R'.r7, h25, c1]) (by simp [a0])
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_assoc ?_
      refine ends_setN ((j + 1 : ℕ) : ℤ) (by simp [h25]) (by simp [h25, c4, a5])
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skipSeq (ends_skip ?_)
      left
      refine ⟨j + 1, by omega, by omega, by simp [h27], by simp, by simp [h18],
        keep_upd hK 25 (by unfold SC; omega) _, ?_, ?_, ?_⟩
      · intro a ha
        simp only
        rw [Function.update_of_ne (by omega)]; exact hFr a ha
      · intro q hq
        simp only
        by_cases hqj : q = j
        · subst hqj; simp
        · rw [Function.update_of_ne (by omega), hD q hq]
          by_cases h1 : q < j
          · simp [h1, show q < j + 1 by omega]
          · simp [h1, show ¬ q < j + 1 by omega]
      · intro q hq
        by_cases hqj : q = j
        · subst hqj; exact hge
        · exact hlow q (by omega)
  · intro hc
    simp only [Cond.Holds, Expr.val, Op.eval, h25, R'.r1, Nat.cast_one] at hc
    have hjm : j + 1 = m := by omega
    simp only [statements_cons, statements_nil]
    refine ends_setN 1 (by simp) (by simp [a5]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
    refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
    refine ends_skip ?_
    right
    refine ⟨by simp, keep_upd (keep_upd hK 18 (by unfold SC; omega) _) 27 (by unfold SC; omega) _,
      hFr, Or.inr ⟨by simp, nu_full I u (fun q hq => hlow q (by omega))⟩⟩

end LawlerCompress.LM35R

end -- Solutions.WIP_LM35B_RCarry

section -- Solutions.WIP_LM35B_RCand
set_option autoImplicit false

namespace LawlerCompress.LM35R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35B

@[simp] lemma toNat_lin3 (a b : ℕ) : ((a : ℤ) + 3 * (b : ℤ)).toNat = a + 3 * b := by omega
@[simp] lemma toNat_lin3_1 (a b : ℕ) : ((a : ℤ) + 3 * (b : ℤ) + 1).toNat = a + 3 * b + 1 := by
  omega
@[simp] lemma toNat_lin3_2 (a b : ℕ) : ((a : ℤ) + 3 * (b : ℤ) + 2).toNat = a + 3 * b + 2 := by
  omega

/-- The candidate buffer as stored in memory. -/
def Bufd {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (buf : List (ℕ × ℕ)) : Prop :=
  ∀ q (h : q < buf.length), μ (Fb I + 3 * q) = ((buf[q]).1 : ℤ) ∧
    μ (Fb I + 3 * q + 1) = ((buf[q]).2 : ℤ)

/-- Every buffered candidate is a lower bound for the next table. -/
def Sound {m : ℕ} (I : Instance m) (i : ℕ) (buf : List (ℕ × ℕ)) : Prop :=
  ∀ e ∈ buf, ∃ x ∈ loads I, e.1 = loadIndex I x ∧ ((e.2 : ℕ) : WithBot ℕ) ≤ algTable I (i + 1) x

/-- The candidate `(x, r)` is handled: if it improves the old table, it is buffered. -/
def Hdl {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (buf : List (ℕ × ℕ))
    (x : Fin m → ℕ) (r : Fin m) : Prop :=
  algTable I i x < cand I i hi x r →
    ∃ e ∈ buf, e.1 = loadIndex I x ∧ cand I i hi x r ≤ ((e.2 : ℕ) : WithBot ℕ)

lemma hdl_mono {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {buf buf' : List (ℕ × ℕ)}
    {x : Fin m → ℕ} {r : Fin m} (h : Hdl I i hi buf x r) (hs : ∀ e ∈ buf, e ∈ buf') :
    Hdl I i hi buf' x r := by
  intro hlt
  obtain ⟨e, he, h1, h2⟩ := h hlt
  exact ⟨e, hs e he, h1, h2⟩

def upd3 {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (L idx val ptr : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update μ (Fb I + 3 * L) (idx : ℤ))
    (Fb I + 3 * L + 1) (val : ℤ)) (Fb I + 3 * L + 2) (ptr : ℤ)

lemma upd3_low {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (L idx val ptr a : ℕ) (ha : a < Fb I) :
    upd3 I μ L idx val ptr a = μ a := by
  unfold upd3
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

lemma upd3_high {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (L idx val ptr a : ℕ)
    (ha : Fb I + 3 * L + 2 < a) : upd3 I μ L idx val ptr a = μ a := by
  unfold upd3
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

lemma bufd_append {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (buf : List (ℕ × ℕ)) (idx val ptr : ℕ)
    (h : Bufd I μ buf) : Bufd I (upd3 I μ buf.length idx val ptr) (buf ++ [(idx, val)]) := by
  intro q hq
  simp only [List.length_append, List.length_cons, List.length_nil] at hq
  rcases Nat.lt_or_ge q buf.length with hlt | hge
  · rw [List.getElem_append_left hlt]
    obtain ⟨h1, h2⟩ := h q hlt
    unfold upd3
    refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; exact h1
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]; exact h2
  · have hq' : q = buf.length := by omega
    subst hq'
    rw [List.getElem_append_right (by omega)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    unfold upd3
    refine ⟨?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
    · rw [Function.update_of_ne (by omega)]; simp

/-- The record written by a successful candidate. -/
def recW (μ : ℕ → ℤ) (Rp j r pp : ℕ) : ℕ → ℤ :=
  Function.update (Function.update (Function.update μ Rp (j : ℤ)) (Rp + 1) (r : ℤ)) (Rp + 2)
    (pp : ℤ)

lemma recW_out (μ : ℕ → ℤ) (Rp j r pp a : ℕ) (h : a < Rp ∨ Rp + 2 < a) :
    recW μ Rp j r pp a = μ a := by
  unfold recW
  rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
    Function.update_of_ne (by omega)]

/-- Static backlink facts of round `i`: `K0` records, table pointers. -/
structure EnvB {m : ℕ} (I : Instance m) (i : ℕ) (μ0 : ℕ → ℤ) (K0 : ℕ) : Prop where
  recs : Recs I μ0 K0
  tabp : TabP I μ0 K0 i

/-- Running backlink invariant during round `i`: one record per buffered candidate. -/
def BLI {m : ℕ} (I : Instance m) (i K0 : ℕ) (μ0 : ℕ → ℤ) (buf : List (ℕ × ℕ)) (σ : State) :
    Prop :=
  σ.loc 12 = ((recordStart I + 3 * (K0 + buf.length) : ℕ) : ℤ) ∧
  (∀ a, recordStart I ≤ a → a < recordStart I + 3 * K0 → σ.mem a = μ0 a) ∧
  Recs I σ.mem (K0 + buf.length) ∧
  ∀ q (h : q < buf.length), ∃ x ∈ loads I, (buf[q]).1 = loadIndex I x ∧
    ∃ ptr : ℕ, σ.mem (Fb I + 3 * q + 2) = ptr ∧
      (ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * (K0 + buf.length)) ∧
      PW I σ.mem ptr (i + 1) x (buf[q]).2

lemma bli_congr {m : ℕ} {I : Instance m} {i K0 : ℕ} {μ0 : ℕ → ℤ} {buf : List (ℕ × ℕ)}
    {σ σ' : State} (h : BLI I i K0 μ0 buf σ) (h12 : σ'.loc 12 = σ.loc 12)
    (hmem : ∀ a, Fb I ≤ a → σ'.mem a = σ.mem a) : BLI I i K0 μ0 buf σ' := by
  obtain ⟨b1, b2, b3, b4⟩ := h
  have hrs := (recordStart_eq I).symm ▸ (le_refl (recordStart I))
  have hFr : Fb I ≤ recordStart I := by rw [recordStart_eq]; omega
  refine ⟨h12.trans b1, fun a h1 h2 => (hmem a (by omega)).trans (b2 a h1 h2), ?_, ?_⟩
  · intro k hk
    obtain ⟨b, x, w, hp⟩ := b3 k hk
    exact ⟨b, x, w, pw_transport hp (K0 + buf.length) (Or.inr ⟨by omega, by omega⟩)
      (fun a h1 _ => hmem a (by omega))⟩
  · intro q hq
    obtain ⟨x, hx, hxe, ptr, hp, hpr, hpw⟩ := b4 q hq
    exact ⟨x, hx, hxe, ptr, by rw [hmem _ (by omega)]; exact hp, hpr,
      pw_transport hpw _ hpr (fun a h1 _ => hmem a (by omega))⟩

lemma update_back {m : ℕ} (x : Fin m → ℕ) (r : Fin m) (t p : ℕ) (hxr : x r = t) (hpt : p ≤ t) :
    Function.update (Function.update x r (t - p)) r (Function.update x r (t - p) r + p) = x := by
  rw [Function.update_idem, Function.update_self, Nat.sub_add_cancel hpt, ← hxr,
    Function.update_eq_self]

lemma upd3_cell {m : ℕ} (I : Instance m) (μ : ℕ → ℤ) (L idx val ptr a : ℕ)
    (h1 : a ≠ Fb I + 3 * L) (h2 : a ≠ Fb I + 3 * L + 1) (h3 : a ≠ Fb I + 3 * L + 2) :
    upd3 I μ L idx val ptr a = μ a := by
  unfold upd3
  rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1]

lemma bli_append {m : ℕ} {I : Instance m} {i K0 : ℕ} {μ0 : ℕ → ℤ} {buf : List (ℕ × ℕ)}
    (hi : i < I.n) {loc μ : ℕ → ℤ} (hB : BLI I i K0 μ0 buf ⟨loc, μ⟩)
    (hLN : buf.length < m * tableSize I)
    (x : Fin m → ℕ) (hx : x ∈ loads I) (r : Fin m) (t v : ℕ)
    (hxr : x r = t) (hpt : I.p ⟨i, hi⟩ ≤ t) (htc : t ∈ cbar I ⟨i, hi⟩)
    (pp : ℕ) (hpp : pp = 0 ∨ recordStart I ≤ pp ∧ pp < recordStart I + 3 * (K0 + buf.length))
    (hpw : PW I μ pp i (Function.update x r (t - I.p ⟨i, hi⟩)) v)
    (loc' : ℕ → ℤ) (h12 : loc' 12 = ((recordStart I + 3 * (K0 + buf.length) + 3 : ℕ) : ℤ)) :
    BLI I i K0 μ0 (buf ++ [(loadIndex I x, v + I.w ⟨i, hi⟩)])
      ⟨loc', upd3 I (recW μ (recordStart I + 3 * (K0 + buf.length)) i r.val pp) buf.length
        (loadIndex I x) (v + I.w ⟨i, hi⟩) (recordStart I + 3 * (K0 + buf.length))⟩ := by
  obtain ⟨b1, b2, b3, b4⟩ := hB
  have hFr : Fb I + 3 * (m * tableSize I) = recordStart I := by rw [recordStart_eq]; ring
  set L := buf.length with hL
  set Rp := recordStart I + 3 * (K0 + L) with hRp
  have keepR : ∀ a, recordStart I ≤ a → a < Rp →
      upd3 I (recW μ Rp i r.val pp) L (loadIndex I x) (v + I.w ⟨i, hi⟩) Rp a = μ a := by
    intro a h1 h2
    rw [upd3_high I _ L _ _ _ a (by omega), recW_out μ Rp i r.val pp a (Or.inl h2)]
  have hj : upd3 I (recW μ Rp i r.val pp) L (loadIndex I x) (v + I.w ⟨i, hi⟩) Rp Rp = i := by
    rw [upd3_high I _ L _ _ _ _ (by omega)]; unfold recW
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
  have hr : upd3 I (recW μ Rp i r.val pp) L (loadIndex I x) (v + I.w ⟨i, hi⟩) Rp (Rp + 1) =
      r.val := by
    rw [upd3_high I _ L _ _ _ _ (by omega)]; unfold recW
    rw [Function.update_of_ne (by omega), Function.update_self]
  have hl : upd3 I (recW μ Rp i r.val pp) L (loadIndex I x) (v + I.w ⟨i, hi⟩) Rp (Rp + 2) =
      pp := by
    rw [upd3_high I _ L _ _ _ _ (by omega)]; unfold recW
    rw [Function.update_self]
  have hpw' : PW I (upd3 I (recW μ Rp i r.val pp) L (loadIndex I x) (v + I.w ⟨i, hi⟩) Rp) pp i
      (Function.update x r (t - I.p ⟨i, hi⟩)) v :=
    pw_transport hpw (K0 + L) hpp (fun a h1 h2 => keepR a h1 (by omega))
  have hnew : PW I (upd3 I (recW μ Rp i r.val pp) L (loadIndex I x) (v + I.w ⟨i, hi⟩) Rp) Rp
      (i + 1) x (v + I.w ⟨i, hi⟩) := by
    have := PointerWitness.cons (ptr := Rp) (bound := i + 1) ⟨i, hi⟩ r (Nat.lt_succ_self i)
      ⟨by omega, by omega⟩
      (by rcases hpp with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h.1, by omega⟩) hj hr hl hpw'
      (by rw [Function.update_self, Nat.sub_add_cancel hpt]; exact htc)
    rw [update_back x r t _ hxr hpt] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_⟩
  · show loc' 12 = _
    rw [h12]; simp only [List.length_append, List.length_cons, List.length_nil, hRp]; push_cast; ring
  · intro a h1 h2; show upd3 I _ L _ _ _ a = _; rw [keepR a h1 (by omega)]; exact b2 a h1 h2
  · intro k hk
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    rcases Nat.lt_or_ge k (K0 + L) with hk' | hk'
    · obtain ⟨b, y, w, hp⟩ := b3 k hk'
      exact ⟨b, y, w, pw_transport hp (K0 + L) (Or.inr ⟨by omega, by omega⟩)
        (fun a h1 h2 => keepR a h1 (by omega))⟩
    · have hk2 : k = K0 + L := by omega
      subst hk2
      exact ⟨_, _, _, hnew⟩
  · intro q hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hq
    rcases Nat.lt_or_ge q L with hq' | hq'
    · rw [List.getElem_append_left hq']
      obtain ⟨y, hy, hye, ptr, hp, hpr, hpw⟩ := b4 q hq'
      refine ⟨y, hy, hye, ptr, ?_, ?_, pw_transport hpw (K0 + L) hpr
        (fun a h1 h2 => keepR a h1 (by omega))⟩
      · show upd3 I _ L _ _ _ _ = _
        rw [upd3_cell I _ L _ _ _ _ (by omega) (by omega) (by omega),
          recW_out μ Rp i r.val pp _ (Or.inl (by omega))]
        exact hp
      · rcases hpr with h | h
        · exact Or.inl h
        · refine Or.inr ⟨h.1, ?_⟩
          simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · have hq2 : q = L := by omega
      subst hq2
      rw [List.getElem_append_right (by omega)]
      have e0 : L - buf.length = 0 := by omega
      simp only [e0, List.getElem_cons_zero]
      refine ⟨x, hx, rfl, Rp, ?_, Or.inr ⟨by omega, ?_⟩, hnew⟩
      · show upd3 I _ L _ _ _ _ = _
        unfold upd3; rw [Function.update_self]
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem append_ok {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits}
    {μ0 : ℕ → ℤ} {P : Program} {d : ℕ} (E : Env I i hi lim μ0) {loc μ : ℕ → ℤ}
    (L idx val Rp rr idx' pp : ℕ) (R : Regs I i hi loc) (h20 : loc 20 = (idx : ℤ))
    (h23 : loc 23 = (val : ℤ)) (h24 : loc 24 = (L : ℤ)) (hL : L < m * tableSize I)
    (h12 : loc 12 = (Rp : ℤ)) (hRp : recordStart I ≤ Rp) (hRs : Rp + 3 ≤ lim.space)
    (h19 : loc 19 = (rr : ℤ)) (h22 : loc 22 = (idx' : ℤ)) (hidx' : idx' < tableSize I)
    (hpp : μ (tableBase I + 3 * idx' + 2) = (pp : ℤ))
    {rest : Stmt} {T : ℕ} {Q : State → Prop} (hT : 60 ≤ T)
    (h : Ends lim P d rest
      ⟨Function.update (Function.update (Function.update (Function.update loc 29 0) 29 (Rp : ℤ))
        12 ((Rp + 3 : ℕ) : ℤ)) 24 ((L + 1 : ℕ) : ℤ), upd3 I (recW μ Rp i rr pp) L idx val Rp⟩
      (T - 60) Q) :
    Ends lim P d (.seq (appendCandidate true) rest) ⟨loc, μ⟩ T Q := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hsp := E.space
  have hNR := E.N_le
  have hWS := E.hWS
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
  have a3 : (3 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 3) (n := 3) (by simp) (by omega); simpa using this
  have w1 : |(3 : ℤ) * (L : ℤ)| ≤ lim.word := E.wordZ (n := 3 * L) (by push_cast; ring) (by omega)
  have w2 : |((Fb I : ℕ) : ℤ) + 3 * (L : ℤ)| ≤ lim.word :=
    E.wordZ (n := Fb I + 3 * L) (by push_cast; ring) (by omega)
  have w3 : |((Fb I : ℕ) : ℤ) + 3 * (L : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := Fb I + 3 * L + 1) (by push_cast; ring) (by omega)
  have w4 : |((Fb I : ℕ) : ℤ) + 3 * (L : ℤ) + 2| ≤ lim.word :=
    E.wordZ (n := Fb I + 3 * L + 2) (by push_cast; ring) (by omega)
  have w5 : |(L : ℤ) + 1| ≤ lim.word := E.wordZ (n := L + 1) (by push_cast; ring) (by omega)
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  have a2 : (2 : ℤ) ≤ lim.word := by omega
  have w1' : 3 * (L : ℤ) ≤ lim.word := le_trans (le_abs_self _) w1
  have hL1 : Fb I + 3 * L + 2 < lim.space := by omega
  have r1 : |(Rp : ℤ) + 1| ≤ lim.word := by rw [abs_of_nonneg (by positivity)]; omega
  have r2 : |(Rp : ℤ) + 2| ≤ lim.word := by rw [abs_of_nonneg (by positivity)]; omega
  have r3 : |(Rp : ℤ) + 3| ≤ lim.word := by rw [abs_of_nonneg (by positivity)]; omega
  have t1 : |(3 : ℤ) * (idx' : ℤ)| ≤ lim.word :=
    E.wordZ (n := 3 * idx') (by push_cast; ring) (by omega)
  have t1' : 3 * (idx' : ℤ) ≤ lim.word := le_trans (le_abs_self _) t1
  have t2 : |((tableBase I : ℕ) : ℤ) + 3 * (idx' : ℤ)| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx') (by push_cast; ring) (by omega)
  have t3 : |((tableBase I : ℕ) : ℤ) + 3 * (idx' : ℤ) + 2| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx' + 2) (by push_cast; ring) (by omega)
  have t4 : (tableBase I : ℤ) + 3 * (idx' : ℤ) + 2 < lim.space := by push_cast; omega
  have hRrs : Fb I + 3 * (m * tableSize I) ≤ Rp := by omega
  simp only [appendCandidate, ↓reduceIte, statements_cons, statements_nil, increment]
  refine ends_assoc ?_
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_assoc ?_
  refine ends_setN (Rp : ℤ) (by simp [Function.update_apply, h12]) (by simp)
    (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_storeN Rp (i : ℤ) (by simp [Function.update_apply, h12]) (by omega)
    (by simp [Function.update_apply, R.r13]) (by simp) (by simp) (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_storeN (Rp + 1) (rr : ℤ) (by simp [Function.update_apply, h12]) (by omega)
    (by simp [Function.update_apply, h19]) (by simp [Function.update_apply, h12, r1, a5]) (by simp)
    (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_storeN (Rp + 2) (pp : ℤ) (by simp [Function.update_apply, h12]) (by omega)
    (by simp only [Expr.val, Op.eval, Function.update_apply, R.r8, h22, Nat.reduceEqDiff,
          ↓reduceIte, Nat.cast_ofNat, toNat_lin3_2]
        rw [if_neg (by omega), if_neg (by omega)]; exact hpp)
    (by simp [Function.update_apply, h12, r2, a2])
    (by simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, R.r8, h22, Nat.reduceEqDiff,
          ↓reduceIte, Nat.cast_ofNat, Limits.Addr, true_and]
        constructorm* _ ∧ _ <;> first | assumption | omega | (push_cast; omega))
    (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_setN ((Rp + 3 : ℕ) : ℤ) (by simp [Function.update_apply, h12])
    (by simp [Function.update_apply, h12, r3, a3]) (by simp only [Expr.cost]; omega) ?_
  refine ends_skipSeq ?_
  refine ends_assoc ?_
  refine ends_storeN (Fb I + 3 * L) (idx : ℤ) (by simp [Function.update_apply, R.r10, h24])
    (by omega) (by simp [Function.update_apply, h20])
    (by simp [Function.update_apply, R.r10, h24, w1, w1', a2, w2, a3]) (by simp)
    (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_storeN (Fb I + 3 * L + 1) (val : ℤ) (by simp [Function.update_apply, R.r10, h24])
    (by omega) (by simp [Function.update_apply, h23])
    (by simp [Function.update_apply, R.r10, h24, w1, w1', a2, w2, w3, a3, a5]) (by simp)
    (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_storeN (Fb I + 3 * L + 2) (Rp : ℤ) (by simp [Function.update_apply, R.r10, h24])
    (by omega) (by simp [Function.update_apply])
    (by simp [Function.update_apply, R.r10, h24, w1, w1', a2, w2, w4, a3, a5]) (by simp)
    (by simp only [Expr.cost]; omega) ?_
  refine ends_assoc ?_
  refine ends_setN ((L + 1 : ℕ) : ℤ) (by simp [Function.update_apply, h24])
    (by simp [Function.update_apply, h24, w5, a5]) (by simp only [Expr.cost]; omega) ?_
  refine ends_skipSeq ?_
  refine ends_mono h (by simp only [Expr.cost]; omega) (fun _ h => h)


def S17 (y : ℕ) : Prop := 17 ≤ y ∨ y = 12

/-- Invariant of the machine loop (register 19); `n'` rounds are left. -/
def RInv {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (μ0 : ℕ → ℤ) (K0 : ℕ) (μE : ℕ → ℤ) (u : ℕ → ℕ) (t : ℕ)
    (buf0 : List (ℕ × ℕ)) (loc0 : ℕ → ℤ) (n' : ℕ) (σ : State) : Prop :=
  ∃ rr : ℕ, ∃ buf : List (ℕ × ℕ), n' = m - rr ∧ rr ≤ m ∧ Keep S17 loc0 σ.loc ∧
    σ.loc 17 = (t : ℤ) ∧ σ.loc 18 = 0 ∧ σ.loc 19 = (rr : ℤ) ∧ σ.loc 24 = (buf.length : ℤ) ∧
    (∀ a < Fb I, σ.mem a = μE a) ∧ Bufd I σ.mem buf ∧ Sound I i buf ∧
    (∀ e ∈ buf0, e ∈ buf) ∧ buf.length ≤ buf0.length + rr ∧
    (∀ r' : Fin m, r'.val < rr → Hdl I i hi buf (ins m u r'.val t) r') ∧ BLI I i K0 μ0 buf σ

set_option maxHeartbeats 1000000 in
theorem r_loop {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits} {μ0 : ℕ → ℤ}
    {P : Program} {d : ℕ}
    (E : Env I i hi lim μ0) (u : ℕ → ℕ) (hu : ∀ q, u q ≤ dmax I) (t : ℕ)
    (hpt : I.p ⟨i, hi⟩ ≤ t) (htc : t ∈ cbar I ⟨i, hi⟩) (htd : t ≤ dmax I) (μE : ℕ → ℤ)
    (hFE : ∀ a, a < Ub I ∨ (tableBase I ≤ a ∧ a < Fb I) → μE a = μ0 a)
    (hD : ∀ q < m, μE (Ub I + q) = (u q : ℤ)) (buf0 : List (ℕ × ℕ))
    (hL0 : buf0.length + m ≤ m * tableSize I) (loc0 : ℕ → ℤ) (R : Regs I i hi loc0)
    (K0 : ℕ) (EB : EnvB I i μ0 K0)
    (hcapR : recordStart I + 3 * (K0 + buf0.length + m) ≤ lim.space) :
    ∀ n' σ, RInv I i hi μ0 K0 μE u t buf0 loc0 n' σ → Ends lim P d
      (.while (v 19 <' v 1) (statements [
                .set 20 (k 0), .set 25 (k 0), .set 26 (k 0),
                .while (v 25 <' v 1) (statements [
                  .ite (v 25 =' v 19)
                    (statements [.set 28 (v 17), .set 21 (M (v 6 +' v 25))])
                    (statements [.set 28 (M (v 7 +' v 26)), increment 26]),
                  .set 20 (v 20 +' v 28 *' M (v 6 +' v 25)), increment 25]),
                .set 22 (v 20 -' v 14 *' v 21),
                .ite (M (v 8 +' k 3 *' v 22) =' k 1) (statements [
                  .set 23 (M (v 8 +' k 3 *' v 22 +' k 1) +' v 15),
                  .ite (M (v 8 +' k 3 *' v 20) =' k 0)
                    (appendCandidate true)
                    (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23)
                      (appendCandidate true) .skip)]) .skip,
                increment 19]))
      σ (n' * (3 + 1 + (44 * m + 200)) + 3 + 1) (RInv I i hi μ0 K0 μE u t buf0 loc0 0) := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hsp := E.space
  have hN := E.tableSize_pos
  have hNR := E.N_le
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
  have a3 : (3 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 3) (n := 3) (by simp) (by omega); simpa using this
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  have hw2 := E.hW2
  apply ends_while (RInv I i hi μ0 K0 μE u t buf0 loc0) (44 * m + 200)
  rintro n' ⟨loc, μ⟩ ⟨rr, buf, rfl, hrr, hK, h17, h18, h19, h24, hFr, hB, hS, hsub, hlen, hH, hBL⟩
  dsimp only at *
  have R' : Regs I i hi loc := regs_keep R (by intro y hy; exact hy) hK
  refine ⟨by simp, ?_, ?_⟩
  swap
  · intro hc
    simp only [Cond.Holds, Expr.val, h19, R'.r1] at hc
    have : rr = m := by have : ¬ (rr < m) := fun h => hc (by exact_mod_cast h); omega
    exact ⟨rr, buf, by omega, hrr, hK, h17, h18, h19, h24, hFr, hB, hS, hsub, hlen, hH, hBL⟩
  intro hc
  simp only [Cond.Holds, Expr.val, h19, R'.r1] at hc
  have hr : rr < m := by exact_mod_cast hc
  refine ⟨by omega, ?_⟩
  -- the vector and its predecessor
  set r : Fin m := ⟨rr, hr⟩ with hrdef
  set x : Fin m → ℕ := ins m u rr t with hxdef
  have hxl : x ∈ loads I := ins_mem_loads I u hu rr t htd
  have hxr : x r = t := ins_at u r t
  set p := I.p ⟨i, hi⟩ with hpdef
  set w := I.w ⟨i, hi⟩ with hwdef
  set x' : Fin m → ℕ := Function.update x r (t - p) with hx'def
  have hx'l : x' ∈ loads I := update_mem_loads I x hxl r (t - p) (by omega)
  set idx := loadIndex I x with hidx
  set idx' := loadIndex I x' with hidx'
  have hidxN : idx < tableSize I := loadIndex_lt I x hxl
  have hidx'N : idx' < tableSize I := loadIndex_lt I x' hx'l
  have hrel : idx' + t * (dmax I + 1) ^ rr = idx + (t - p) * (dmax I + 1) ^ rr := by
    have := loadIndex_update I x r (t - p)
    rw [hxr] at this; exact this
  have hpB : p * (dmax I + 1) ^ rr + idx' = idx := by
    have : t * (dmax I + 1) ^ rr = p * (dmax I + 1) ^ rr + (t - p) * (dmax I + 1) ^ rr := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hcand : cand I i hi x r = algTable I i x' + ((w : ℕ) : WithBot ℕ) := by
    unfold cand; rw [hxr]
  -- the continuation after one candidate
  have fin : ∀ (loc' μ' : ℕ → ℤ) (buf' : List (ℕ × ℕ)), Keep S17 loc0 loc' →
      loc' 17 = t → loc' 18 = 0 → loc' 19 = rr → loc' 24 = (buf'.length : ℤ) →
      (∀ a < Fb I, μ' a = μE a) → Bufd I μ' buf' → Sound I i buf' →
      (∀ e ∈ buf, e ∈ buf') → buf'.length ≤ buf.length + 1 → Hdl I i hi buf' x r →
      BLI I i K0 μ0 buf' ⟨loc', μ'⟩ → ∀ T, 10 ≤ T → Ends lim P d (statements [increment 19]) ⟨loc', μ'⟩ T
        (RInv I i hi μ0 K0 μE u t buf0 loc0 (m - rr - 1)) := by
    intro loc' μ' buf' k' k17 k18 k19 k24 kF kB kS ksub klen kH kBL T hT
    have a4 : |(rr : ℤ) + 1| ≤ lim.word := E.wordZ (n := rr + 1) (by push_cast; ring) (by omega)
    simp only [statements_cons, statements_nil, increment]
    refine ends_setN ((rr + 1 : ℕ) : ℤ) (by simp [k19]) (by simp [k19, a4, a5])
      (by simp only [Expr.cost]; omega) ?_
    refine ends_skip' ⟨rr + 1, buf', by omega, by omega, keep_upd k' 19 (by unfold S17; omega) _,
      by simp [k17], by simp [k18], by simp, by simp [k24], kF, kB, kS,
      fun e he => ksub e (hsub e he), by omega, ?_, bli_congr kBL (by simp) (fun _ _ => rfl)⟩
    intro r' hr'
    by_cases hrr' : r'.val = rr
    · have : r' = r := Fin.ext hrr'
      subst this; rw [hrr']; exact kH
    · exact hdl_mono (hH r' (by omega)) ksub
  simp only [statements_cons, statements_nil, increment]
  -- three initialisations
  have hFm : ∀ a < Ub I, μ a = μ0 a := fun a ha => (hFr a (by omega)).trans (hFE a (Or.inl ha))
  have hDm : ∀ q < m, μ (Ub I + q) = (u q : ℤ) := fun q hq => (hFr _ (by omega)).trans (hD q hq)
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost]; omega) ?_
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost]; omega) ?_
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost]; omega) ?_
  set loc1 := Function.update (Function.update (Function.update loc 20 0) 25 0) 26 0 with hloc1
  have K1 : Keep S17 loc0 loc1 :=
    keep_upd (keep_upd (keep_upd hK 20 (by unfold S17; omega) _) 25 (by unfold S17; omega) _) 26
      (by unfold S17; omega) _
  have R1 : Regs I i hi loc1 := regs_keep R (by intro y hy; exact hy) K1
  have l19 : loc1 19 = (rr : ℤ) := by simp [hloc1, h19]
  have l17 : loc1 17 = (t : ℤ) := by simp [hloc1, h17]
  refine ends_seqB ((m - 0) * (3 + 1 + 40) + 3 + 1)
    (pos_loop E u hu rr t hr htd μ hFm hDm loc1 R1 l19 l17 (m - 0) ⟨loc1, μ⟩
      ⟨0, rfl, Nat.zero_le _, rfl, keep_refl _ _, by simp [hloc1], by simp [hloc1],
        by simp [hloc1], fun h => absurd h (Nat.not_lt_zero _)⟩) ?_ (by simp only [Expr.cost]; omega)
  rintro ⟨loc2, μ2⟩ ⟨hμ2, K2, l20, l21⟩
  dsimp only at hμ2 K2 l20 l21
  subst μ2
  replace l20 : loc2 20 = (idx : ℤ) := l20
  have K2' : Keep S17 loc0 loc2 :=
    keep_trans K1 (keep_mono K2 (by intro y hy; unfold SP at hy; unfold S17; omega))
  have R2 : Regs I i hi loc2 := regs_keep R (by intro y hy; exact hy) K2'
  have m17 : loc2 17 = t := (K2 17 (by unfold SP; omega)).trans l17
  have m18 : loc2 18 = 0 := (K2 18 (by unfold SP; omega)).trans (by simp [hloc1, h18])
  have m19 : loc2 19 = rr := (K2 19 (by unfold SP; omega)).trans l19
  have m24 : loc2 24 = buf.length := (K2 24 (by unfold SP; omega)).trans (by simp [hloc1, h24])
  -- register 22: the predecessor index
  have b1 : |(p : ℤ) * (((dmax I + 1) ^ rr : ℕ) : ℤ)| ≤ lim.word :=
    E.wordZ (n := p * (dmax I + 1) ^ rr) (by push_cast; ring) (by omega)
  have b2 : |(idx : ℤ) - (p : ℤ) * (((dmax I + 1) ^ rr : ℕ) : ℤ)| ≤ lim.word :=
    E.wordZ (n := idx') (by rw [← hpB]; push_cast; ring) (by omega)
  refine ends_setN (idx' : ℤ) (by simp only [Expr.val, Op.eval, l20, l21, R2.r14]; rw [← hpB]; push_cast; ring)
    (by simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, l20, l21, R2.r14, true_and]; constructorm* _ ∧ _ <;> first | assumption | omega)
    (by simp only [Expr.cost]; omega) ?_
  set loc3 := Function.update loc2 22 (idx' : ℤ) with hloc3
  have n8 : loc3 8 = tableBase I := by simp [hloc3, R2.r8]
  have n22 : loc3 22 = idx' := by simp [hloc3]
  have n20 : loc3 20 = idx := by simp [hloc3, l20]
  have q12 : loc3 12 = loc 12 := by
    simp only [hloc3]; rw [Function.update_of_ne (by omega), K2 12 (by unfold SP; omega)]
    simp [hloc1]
  have K3 : Keep S17 loc0 loc3 := keep_upd K2' 22 (by unfold S17; omega) _
  have R3 : Regs I i hi loc3 := regs_keep R (by intro y hy; exact hy) K3
  have c1 : |(3 : ℤ) * (idx' : ℤ)| ≤ lim.word := E.wordZ (n := 3 * idx') (by push_cast; ring) (by omega)
  have c2 : |((tableBase I : ℕ) : ℤ) + 3 * (idx' : ℤ)| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx') (by push_cast; ring) (by omega)
  have c3 : |((tableBase I : ℕ) : ℤ) + 3 * (idx' : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx' + 1) (by push_cast; ring) (by omega)
  have c4 : (tableBase I : ℤ) + 3 * (idx' : ℤ) < lim.space := by push_cast; omega
  have c5 : (tableBase I : ℤ) + 3 * (idx' : ℤ) + 1 < lim.space := by push_cast; omega
  have d1 : |(3 : ℤ) * (idx : ℤ)| ≤ lim.word := E.wordZ (n := 3 * idx) (by push_cast; ring) (by omega)
  have d2 : |((tableBase I : ℕ) : ℤ) + 3 * (idx : ℤ)| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx) (by push_cast; ring) (by omega)
  have d3 : |((tableBase I : ℕ) : ℤ) + 3 * (idx : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx + 1) (by push_cast; ring) (by omega)
  have d4 : (tableBase I : ℤ) + 3 * (idx : ℤ) < lim.space := by push_cast; omega
  have d5 : (tableBase I : ℤ) + 3 * (idx : ℤ) + 1 < lim.space := by push_cast; omega
  have z0 : (0 : ℤ) ≤ (tableBase I : ℤ) + 3 * (idx' : ℤ) := by positivity
  have z1 : (0 : ℤ) ≤ (tableBase I : ℤ) + 3 * (idx : ℤ) := by positivity
  have z2 : (0 : ℤ) ≤ (tableBase I : ℤ) + 3 * (idx' : ℤ) + 1 := by positivity
  have z3 : (0 : ℤ) ≤ (tableBase I : ℤ) + 3 * (idx : ℤ) + 1 := by positivity
  have mt : ∀ a, tableBase I ≤ a → a < Fb I → μ a = μ0 a := fun a h1 h2 =>
    (hFr a h2).trans (hFE a (Or.inr ⟨h1, h2⟩))
  have tx' := E.tab x' hx'l
  have tx := E.tab x hxl
  rw [← hidx'] at tx'
  rw [← hidx] at tx
  rw [← mt _ (by omega) (by omega), ← mt (tableBase I + 3 * idx' + 1) (by omega) (by omega)] at tx'
  rw [← mt _ (by omega) (by omega), ← mt (tableBase I + 3 * idx + 1) (by omega) (by omega)] at tx
  have hlenA : buf.length < m * tableSize I := by omega
  refine ends_iteSeq (by simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, toNat_lin3, toNat_lin3_1, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, true_and, and_true, n8, n22]; constructorm* _ ∧ _ <;> first | assumption | omega)
    (by first | omega | (simp only [Expr.cost, Cond.cost]; omega)) ?_ ?_
  swap
  · -- predecessor unreachable or not reachable: no candidate
    intro hc1
    refine ends_skipSeq ?_
    refine fin loc3 μ buf K3 (by simp [hloc3, m17]) (by simp [hloc3, m18])
      (by simp [hloc3, m19]) (by simp [hloc3, m24]) hFr hB hS (fun e he => he) (by omega) ?_
      (bli_congr hBL q12 (fun _ _ => rfl)) _
      (by first | omega | (simp only [Expr.cost, Cond.cost]; omega))
    intro hlt
    exfalso
    rw [hcand] at hlt
    rcases hA : algTable I i x' with _ | v
    · rw [hA] at hlt
      exact absurd hlt (by simp [WithBot.none_eq_bot])
    · rw [hA] at tx'; simp only at tx'
      apply hc1
      simp only [Cond.Holds, Expr.val, Op.eval, n8, n22, Nat.cast_ofNat, Nat.cast_one, toNat_lin3]
      rw [tx'.1]
  intro hc1
  have hv : ∃ v : ℕ, algTable I i x' = (v : WithBot ℕ) ∧
      μ (tableBase I + 3 * idx' + 1) = (v : ℤ) := by
    rcases hA : algTable I i x' with _ | v
    · rw [hA] at tx'; simp only at tx'
      exfalso
      simp only [Cond.Holds, Expr.val, Op.eval, n8, n22, Nat.cast_ofNat, Nat.cast_one, toNat_lin3] at hc1
      rw [tx'] at hc1; simp at hc1
    · rw [hA] at tx'; simp only at tx'
      exact ⟨v, rfl, tx'.2⟩
  obtain ⟨v, hAv, hmv⟩ := hv
  have hvT : v ≤ totalWeight I := algTable_val_le I i x' v hAv
  have hwT : w ≤ totalWeight I := w_le_total I _
  have e1 : |(v : ℤ) + (w : ℤ)| ≤ lim.word := by
    rw [abs_of_nonneg (by positivity)]
    have : ((v : ℤ) + (w : ℤ)) ≤ 2 * (totalWeight I : ℤ) := by
      have h1 : (v : ℤ) ≤ totalWeight I := by exact_mod_cast hvT
      have h2 : (w : ℤ) ≤ totalWeight I := by exact_mod_cast hwT
      omega
    omega
  refine ends_assoc ?_
  refine ends_setN ((v + w : ℕ) : ℤ)
    (by simp only [Expr.val, Op.eval, n8, n22, R3.r15, Nat.cast_ofNat, Nat.cast_one, toNat_lin3_1]; rw [hmv]; push_cast; ring)
    (by simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, toNat_lin3, toNat_lin3_1, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, true_and, and_true, n8, n22, R3.r15]; rw [hmv]; constructorm* _ ∧ _ <;> first | assumption | omega)
    (by first | omega | (simp only [Expr.cost, Cond.cost]; omega)) ?_
  set loc4 := Function.update loc3 23 ((v + w : ℕ) : ℤ) with hloc4
  have K4 : Keep S17 loc0 loc4 := keep_upd K3 23 (by unfold S17; omega) _
  have R4 : Regs I i hi loc4 := regs_keep R (by intro y hy; exact hy) K4
  have o8 : loc4 8 = tableBase I := by simp [hloc4, n8]
  have o20 : loc4 20 = idx := by simp [hloc4, n20]
  have o23 : loc4 23 = ((v + w : ℕ) : ℤ) := by simp [hloc4]
  have o24 : loc4 24 = buf.length := by simp [hloc4, hloc3, m24]
  have o17 : loc4 17 = t := by simp [hloc4, hloc3, m17]
  have o18 : loc4 18 = 0 := by simp [hloc4, hloc3, m18]
  have o19 : loc4 19 = rr := by simp [hloc4, hloc3, m19]
  have o22 : loc4 22 = idx' := by simp [hloc4, n22]
  have o12 : loc4 12 = loc 12 := by simp only [hloc4]; rw [Function.update_of_ne (by omega), q12]
  have hBL4 : BLI I i K0 μ0 buf ⟨loc4, μ⟩ := bli_congr hBL o12 (fun _ _ => rfl)
  have hcv : cand I i hi x r = ((v + w : ℕ) : WithBot ℕ) := by
    rw [hcand, hAv]; norm_cast
  -- appending the candidate
  have app : ∀ T, 70 ≤ T → Ends lim P d
      (.seq (appendCandidate true) (.seq .skip (statements [increment 19]))) ⟨loc4, μ⟩ T
      (RInv I i hi μ0 K0 μE u t buf0 loc0 (m - rr - 1)) := by
    intro T hT
    have tx0 := E.tab x' hx'l
    rw [hAv] at tx0
    simp only at tx0
    obtain ⟨w', hw', pp, hpp, hppr, hppw⟩ := EB.tabp x' hx'l tx0.1
    have hw'v : w' = v := by rw [tx0.2] at hw'; exact_mod_cast hw'.symm
    rw [hw'v] at hppw
    have hpp' : μ (tableBase I + 3 * idx' + 2) = (pp : ℤ) := by
      rw [mt _ (by omega) (by omega)]; exact hpp
    obtain ⟨b1, b2, b3, b4⟩ := hBL4
    have hppw' : PW I μ pp i x' v := pw_transport hppw K0 hppr (fun a h1 h2 => b2 a h1 h2)
    have b1' : loc4 12 = ((recordStart I + 3 * (K0 + buf.length) : ℕ) : ℤ) := b1
    have hRs : recordStart I + 3 * (K0 + buf.length) + 3 ≤ lim.space := by omega
    refine append_ok E buf.length idx (v + w) (recordStart I + 3 * (K0 + buf.length)) rr idx' pp
      R4 o20 o23 o24 hlenA b1' (by omega) hRs o19 o22 hidx'N hpp' (by omega) ?_
    refine ends_skipSeq ?_
    refine fin _ _ (buf ++ [(idx, v + w)])
      (keep_upd (keep_upd (keep_upd (keep_upd K4 29 (by unfold S17; omega) _) 29
        (by unfold S17; omega) _) 12 (by unfold S17; omega) _) 24 (by unfold S17; omega) _)
      (by simp [o17]) (by simp [o18]) (by simp [o19]) (by simp) ?_
      (bufd_append I _ buf idx (v + w) _ ?_)
      ?_ (fun e he => List.mem_append_left _ he) (by simp) ?_
      (bli_append hi ⟨b1, b2, b3, b4⟩ hlenA x hxl r t v hxr hpt htc pp
        (by rcases hppr with h | h
            · exact Or.inl h
            · exact Or.inr ⟨h.1, by omega⟩) hppw' _ (by simp))
      _ (by omega)
    · intro a ha
      rw [upd3_low I _ _ _ _ _ a ha, recW_out _ _ _ _ _ a (Or.inl (by omega))]; exact hFr a ha
    · intro q hq
      rw [recW_out _ _ _ _ _ _ (Or.inl (by omega)), recW_out _ _ _ _ _ _ (Or.inl (by omega))]
      exact hB q hq
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact hS e he
      · simp only [List.mem_singleton] at he
        subst he
        exact ⟨x, hxl, rfl, by rw [← hcv]; exact cand_le_succ I i hi x hxl r (by omega) (by rw [hxr]; exact htc)⟩
    · intro _
      exact ⟨(idx, v + w), by simp, rfl, le_of_eq hcv⟩
  refine ends_assoc ?_
  refine ends_iteSeq (by simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, toNat_lin3, toNat_lin3_1, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, true_and, and_true, o8, o20]; constructorm* _ ∧ _ <;> first | assumption | omega)
    (by first | omega | (simp only [Expr.cost, Cond.cost]; omega)) ?_ ?_
  · intro _
    exact app _ (by first | omega | (simp only [Expr.cost, Cond.cost]; omega))
  · intro hc2
    have ho : ∃ o : ℕ, algTable I i x = (o : WithBot ℕ) ∧
        μ (tableBase I + 3 * idx + 1) = (o : ℤ) := by
      rcases hA : algTable I i x with _ | o
      · rw [hA] at tx; simp only at tx
        exfalso; apply hc2
        simp only [Cond.Holds, Expr.val, Op.eval, o8, o20, Nat.cast_ofNat, Nat.cast_one, toNat_lin3]
        rw [tx]; simp
      · rw [hA] at tx; simp only at tx
        exact ⟨o, rfl, tx.2⟩
    obtain ⟨o, hAo, hmo⟩ := ho
    refine ends_iteSeq (by simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, Limits.Addr, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, toNat_add_nat, toNat_lin3, toNat_lin3_1, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, true_and, and_true, o8, o20]; constructorm* _ ∧ _ <;> first | assumption | omega)
      (by first | omega | (simp only [Expr.cost, Cond.cost]; omega)) ?_ ?_
    · intro _
      exact app _ (by first | omega | (simp only [Expr.cost, Cond.cost]; omega))
    · intro hc3
      simp only [Cond.Holds, Expr.val, Op.eval, o8, o20, o23, Nat.cast_ofNat, Nat.cast_one, toNat_lin3_1] at hc3
      rw [hmo] at hc3
      have hle : v + w ≤ o := by
        have : ¬ ((o : ℤ) < ((v + w : ℕ) : ℤ)) := hc3
        omega
      refine ends_skipSeq ?_
      refine ends_skipSeq ?_
      refine fin loc4 μ buf K4 o17 o18 o19 o24 hFr hB hS (fun e he => he) (by omega) ?_ hBL4 _
        (by first | omega | (simp only [Expr.cost, Cond.cost]; omega))
      intro hlt
      exfalso
      rw [hcv, hAo] at hlt
      exact absurd (WithBot.coe_lt_coe.1 hlt) (not_lt.2 hle)

end LawlerCompress.LM35R

end -- Solutions.WIP_LM35B_RCand

section -- Solutions.WIP_LM35B_ROdo
set_option autoImplicit false

namespace LawlerCompress.LM35R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35B

lemma complete_step {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} (u : ℕ → ℕ)
    (hu : ∀ q, u q ≤ dmax I) (t : ℕ) (buf buf' : List (ℕ × ℕ)) (hsub : ∀ e ∈ buf, e ∈ buf')
    (hold : ∀ x ∈ loads I, ∀ r : Fin m, x r = t → nu I (del x r.val) < nu I u → Hdl I i hi buf x r)
    (hnew : ∀ r' : Fin m, r'.val < m → Hdl I i hi buf' (ins m u r'.val t) r') :
    ∀ x ∈ loads I, ∀ r : Fin m, x r = t → nu I (del x r.val) < nu I u + 1 →
      Hdl I i hi buf' x r := by
  intro x hx r hr hlt
  rcases Nat.lt_or_ge (nu I (del x r.val)) (nu I u) with h | h
  · exact hdl_mono (hold x hx r hr h) hsub
  · have heq : nu I (del x r.val) = nu I u := by omega
    have hagree := nu_inj I (del x r.val) u (fun q _ => del_le I x hx r.val q)
      (fun q _ => hu q) heq
    have : x = ins m u r.val t := by
      conv_lhs => rw [← ins_del x r]
      rw [hr]; exact ins_eq_of _ _ _ _ r.isLt hagree
    rw [this]
    exact hnew r r.isLt

/-- Running states of the tuple loop (register 18). -/
def OR {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (μ0 : ℕ → ℤ) (K0 : ℕ) (t : ℕ)
    (buf0 : List (ℕ × ℕ)) (loc0 : ℕ → ℤ) (n' : ℕ) (σ : State) : Prop :=
  ∃ u : ℕ → ℕ, ∃ buf : List (ℕ × ℕ), n' = (dmax I + 1) ^ (m - 1) - nu I u ∧
    (∀ q, u q ≤ dmax I) ∧ Keep S17 loc0 σ.loc ∧ σ.loc 17 = (t : ℤ) ∧ σ.loc 18 = 0 ∧
    σ.loc 24 = (buf.length : ℤ) ∧
    (∀ a, a < Ub I ∨ (tableBase I ≤ a ∧ a < Fb I) → σ.mem a = μ0 a) ∧
    (∀ q < m, σ.mem (Ub I + q) = (u q : ℤ)) ∧ Bufd I σ.mem buf ∧ Sound I i buf ∧
    (∀ e ∈ buf0, e ∈ buf) ∧ buf.length ≤ buf0.length + m * nu I u ∧
    (∀ x ∈ loads I, ∀ r : Fin m, x r = t → nu I (del x r.val) < nu I u → Hdl I i hi buf x r) ∧
    BLI I i K0 μ0 buf σ

/-- Final states of the tuple loop. -/
def OD {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (μ0 : ℕ → ℤ) (K0 : ℕ) (t : ℕ)
    (buf0 : List (ℕ × ℕ)) (loc0 : ℕ → ℤ) (σ : State) : Prop :=
  ∃ buf : List (ℕ × ℕ), σ.loc 18 = 1 ∧ Keep S17 loc0 σ.loc ∧ σ.loc 17 = (t : ℤ) ∧
    σ.loc 24 = (buf.length : ℤ) ∧
    (∀ a, a < Ub I ∨ (tableBase I ≤ a ∧ a < Fb I) → σ.mem a = μ0 a) ∧
    Bufd I σ.mem buf ∧ Sound I i buf ∧
    (∀ e ∈ buf0, e ∈ buf) ∧ buf.length ≤ buf0.length + m * (dmax I + 1) ^ (m - 1) ∧
    (∀ x ∈ loads I, ∀ r : Fin m, x r = t → Hdl I i hi buf x r) ∧ BLI I i K0 μ0 buf σ

set_option maxHeartbeats 1000000 in
theorem odo_loop {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits}
    {μ0 : ℕ → ℤ} {P : Program} {d : ℕ} (E : Env I i hi lim μ0) (t : ℕ)
    (hpt : I.p ⟨i, hi⟩ ≤ t) (htc : t ∈ cbar I ⟨i, hi⟩) (htd : t ≤ dmax I)
    (buf0 : List (ℕ × ℕ)) (hcap : buf0.length + m * (dmax I + 1) ^ (m - 1) ≤ m * tableSize I)
    (loc0 : ℕ → ℤ) (R : Regs I i hi loc0) (K0 : ℕ) (EB : EnvB I i μ0 K0)
    (hcapO : recordStart I + 3 * (K0 + buf0.length + m * (dmax I + 1) ^ (m - 1)) ≤ lim.space) :
    ∀ n' σ, (OR I i hi μ0 K0 t buf0 loc0 n' σ ∨ OD I i hi μ0 K0 t buf0 loc0 σ) → Ends lim P d
      (.while (v 18 =' k 0) (statements [
              .set 19 (k 0),
              .while (v 19 <' v 1) (statements [
                .set 20 (k 0), .set 25 (k 0), .set 26 (k 0),
                .while (v 25 <' v 1) (statements [
                  .ite (v 25 =' v 19)
                    (statements [.set 28 (v 17), .set 21 (M (v 6 +' v 25))])
                    (statements [.set 28 (M (v 7 +' v 26)), increment 26]),
                  .set 20 (v 20 +' v 28 *' M (v 6 +' v 25)), increment 25]),
                .set 22 (v 20 -' v 14 *' v 21),
                .ite (M (v 8 +' k 3 *' v 22) =' k 1) (statements [
                  .set 23 (M (v 8 +' k 3 *' v 22 +' k 1) +' v 15),
                  .ite (M (v 8 +' k 3 *' v 20) =' k 0)
                    (appendCandidate true)
                    (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23)
                      (appendCandidate true) .skip)]) .skip,
                increment 19]),
              .set 25 (k 0), .set 27 (k 1),
              .while (v 27 =' k 1)
                (.ite (v 25 <' v 1 -' k 1)
                  (statements [
                    .ite (M (v 7 +' v 25) <' v 5)
                      (statements [.store (v 7 +' v 25) (M (v 7 +' v 25) +' k 1),
                        .set 27 (k 0)])
                      (statements [.store (v 7 +' v 25) (k 0), increment 25])])
                  (statements [.set 18 (k 1), .set 27 (k 0)]))]))
      σ (n' * (3 + 1 + (44 * (m * m) + 300 * m + 100)) + 3 + 1) (OD I i hi μ0 K0 t buf0 loc0) := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hN := E.tableSize_pos
  have hm := E.hm
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by have := E.N_le; omega); simpa using this
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  have hT1 : (m - 0) * (3 + 1 + (44 * m + 200)) = 44 * (m * m) + 204 * m := by
    rw [Nat.sub_zero]; ring
  have hT2 : (m - 0) * (3 + 1 + 40) = 44 * m := by rw [Nat.sub_zero]; ring
  apply ends_while (fun n' σ => OR I i hi μ0 K0 t buf0 loc0 n' σ ∨ OD I i hi μ0 K0 t buf0 loc0 σ)
    (44 * (m * m) + 300 * m + 100)
  rintro n' ⟨loc, μ⟩ (⟨u, buf, rfl, hu, hK, h17, h18, h24, hFr, hD, hB, hS, hsub, hlen, hC, hBL⟩ | hQ)
  swap
  · refine ⟨by simp [a0], fun hc => ?_, fun _ => hQ⟩
    exfalso
    obtain ⟨_, q18, -⟩ := hQ
    simp only [Cond.Holds, Expr.val] at hc; dsimp only at q18; rw [q18] at hc; simp at hc
  dsimp only at *
  have R' : Regs I i hi loc := regs_keep R (by intro y hy; exact hy) hK
  have hnu := nu_lt I u (fun q _ => hu q)
  refine ⟨by simp [a0], fun _ => ⟨by omega, ?_⟩, fun hc => ?_⟩
  swap
  · exfalso; simp only [Cond.Holds, Expr.val] at hc; rw [h18] at hc; simp at hc
  simp only [statements_cons, statements_nil]
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
  set loc1 := Function.update loc 19 0 with hloc1
  have K1 : Keep S17 loc0 loc1 := keep_upd hK 19 (by unfold S17; omega) _
  have R1 : Regs I i hi loc1 := regs_keep R (by intro y hy; exact hy) K1
  have hmnu : m * nu I u + m ≤ m * (dmax I + 1) ^ (m - 1) := by
    have := Nat.mul_le_mul_left m (show nu I u + 1 ≤ (dmax I + 1) ^ (m - 1) by omega)
    rw [Nat.mul_add] at this; omega
  have hL0 : buf.length + m ≤ m * tableSize I := by omega
  refine ends_seqB ((m - 0) * (3 + 1 + (44 * m + 200)) + 3 + 1)
    (r_loop E u hu t hpt htc htd μ hFr hD buf hL0 loc1 R1 K0 EB (by omega) (m - 0) ⟨loc1, μ⟩
      ⟨0, buf, rfl, Nat.zero_le _, keep_refl _ _, by simp [hloc1, h17], by simp [hloc1, h18],
        by simp [hloc1], by simp [hloc1, h24], fun _ _ => rfl, hB, hS, fun e he => he,
        by omega, fun r' h => absurd h (Nat.not_lt_zero _),
        bli_congr hBL (by simp [hloc1]) (fun _ _ => rfl)⟩) ?_
    (by have : (m - 0) * (3 + 1 + (44 * m + 200)) = 44 * (m * m) + 204 * m := by
          rw [Nat.sub_zero]; ring
        simp only [Expr.cost, Cond.cost]
        omega)
  rintro ⟨loc2, μ2⟩ ⟨rr, buf', hrr0, hrr, K2, l17, l18, l19, l24, hF2, hB2, hS2, hsub2, hlen2, hH2, hBL2⟩
  dsimp only at *
  have hrrm : rr = m := by omega
  have K2' : Keep S17 loc0 loc2 := keep_trans K1 K2
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
  refine ends_setN 1 (by simp) (by simp [a5]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
  set loc3 := Function.update (Function.update loc2 25 0) 27 1 with hloc3
  have K3 : Keep S17 loc0 loc3 :=
    keep_upd (keep_upd K2' 25 (by unfold S17; omega) _) 27 (by unfold S17; omega) _
  have R3 : Regs I i hi loc3 := regs_keep R (by intro y hy; exact hy) K3
  have hD2 : ∀ q < m, μ2 (Ub I + q) = (u q : ℤ) := fun q hq =>
    (hF2 _ (by omega)).trans (hD q hq)
  refine ends_seqB ((m - 0) * (3 + 1 + 40) + 3 + 1)
    (carry_loop E u hu μ2 loc3 R3 (m - 0) ⟨loc3, μ2⟩ (Or.inl ⟨0, rfl, by omega, by simp [hloc3],
      by simp [hloc3], by simp [hloc3, l18], keep_refl _ _, fun _ _ => rfl,
      fun q hq => by simp [hD2 q hq], fun q hq => absurd hq (Nat.not_lt_zero _)⟩)) ?_
    (by have : (m - 0) * (3 + 1 + 40) = 44 * m := by rw [Nat.sub_zero]; ring
        rw [this]; simp only [Expr.cost, Cond.cost]
        have : (m - 0) * (3 + 1 + (44 * m + 200)) = 44 * (m * m) + 204 * m := by
          rw [Nat.sub_zero]; ring
        omega)
  rintro ⟨loc4, μ4⟩ ⟨l27, K4, hF4, hcase⟩
  dsimp only at *
  have K4' : Keep S17 loc0 loc4 :=
    keep_trans K3 (keep_mono K4 (by intro y hy; unfold SC at hy; unfold S17; omega))
  have m17 : loc4 17 = t := by rw [K4 17 (by unfold SC; omega)]; simp [hloc3, l17]
  have m24 : loc4 24 = buf'.length := by rw [K4 24 (by unfold SC; omega)]; simp [hloc3, l24]
  have hF4' : ∀ a, a < Ub I ∨ (tableBase I ≤ a ∧ a < Fb I) → μ4 a = μ0 a := by
    intro a ha
    rw [hF4 a (by omega), hF2 a (by omega)]; exact hFr a ha
  have hB4 : Bufd I μ4 buf' := by
    intro q hq
    rw [hF4 _ (by omega), hF4 _ (by omega)]; exact hB2 q hq
  have hsub4 : ∀ e ∈ buf0, e ∈ buf' := fun e he => hsub2 e (hsub e he)
  have hBL4 : BLI I i K0 μ0 buf' ⟨loc4, μ4⟩ :=
    bli_congr hBL2 (by show loc4 12 = loc2 12; rw [K4 12 (by unfold SC; omega)]; simp [hloc3])
      (fun a ha => hF4 a (Or.inr (by omega)))
  have hcomp := complete_step (hi := hi) u hu t buf buf' hsub2 hC (fun r' h => hH2 r' (by omega))
  refine ends_skip ?_
  rcases hcase with ⟨l18', u', hu', hD4, hnu'⟩ | ⟨l18', hfull⟩
  · left
    refine ⟨u', buf', by omega, hu', K4', m17, l18', m24, hF4', hD4, hB4, hS2, hsub4, ?_, ?_, ?_⟩
    · rw [hnu', Nat.mul_add]; omega
    · intro x hx r hr hlt; rw [hnu'] at hlt; exact hcomp x hx r hr hlt
    · exact hBL4
  · right
    refine ⟨buf', l18', K4', m17, m24, hF4', hB4, hS2, hsub4, ?_, ?_, ?_⟩
    · have : m * nu I u + m = m * (dmax I + 1) ^ (m - 1) := by rw [← hfull, Nat.mul_add, Nat.mul_one]
      omega
    · intro x hx r hr
      refine hcomp x hx r hr ?_
      rw [hfull]
      exact nu_lt I _ (fun q _ => del_le I x hx r.val q)
    · exact hBL4

end LawlerCompress.LM35R

end -- Solutions.WIP_LM35B_ROdo

section -- Solutions.WIP_LM35B_RTLoop
set_option autoImplicit false

namespace LawlerCompress.LM35R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35B

def ZI {m : ℕ} (I : Instance m) (μb : ℕ → ℤ) (loc0 : ℕ → ℤ) (n' : ℕ) (σ : State) : Prop :=
  ∃ j, n' = m - j ∧ j ≤ m ∧ σ.loc 25 = (j : ℤ) ∧ Keep (fun y => y = 25) loc0 σ.loc ∧
    (∀ a, a < Ub I ∨ Ub I + m ≤ a → σ.mem a = μb a) ∧ ∀ q < j, σ.mem (Ub I + q) = 0

theorem zero_loop {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits}
    {μ0 : ℕ → ℤ} {P : Program} {d : ℕ} (E : Env I i hi lim μ0) (μb : ℕ → ℤ) (loc0 : ℕ → ℤ)
    (R : Regs I i hi loc0) :
    ∀ n' σ, ZI I μb loc0 n' σ → Ends lim P d
      (.while (v 25 <' v 1) (statements [.store (v 7 +' v 25) (k 0), increment 25]))
      σ (n' * (3 + 1 + 10) + 3 + 1) (ZI I μb loc0 0) := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hsp := E.space
  have hN := E.tableSize_pos
  have hNR := E.N_le
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  apply ends_while (ZI I μb loc0) 10
  rintro n' ⟨loc, μ⟩ ⟨j, rfl, hj, h25, hK, hFr, hZ⟩
  dsimp only at *
  have R' : Regs I i hi loc := regs_keep R (by intro y hy; omega) hK
  refine ⟨by simp, fun hc => ?_, fun hc => ?_⟩
  · simp only [Cond.Holds, Expr.val, h25, R'.r1] at hc
    have hjm : j < m := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    have c1 : |((Ub I : ℕ) : ℤ) + (j : ℤ)| ≤ lim.word :=
      E.wordZ (n := Ub I + j) (by push_cast; ring) (by omega)
    have c4 : |(j : ℤ) + 1| ≤ lim.word := E.wordZ (n := j + 1) (by push_cast; ring) (by omega)
    simp only [statements_cons, statements_nil, increment]
    refine ends_storeN (Ub I + j) 0 (by simp [R'.r7, h25]) (by omega) (by simp)
      (by simp [R'.r7, h25, c1]) (by simp [a0]) (by simp only [Expr.cost]; omega) ?_
    refine ends_setN ((j + 1 : ℕ) : ℤ) (by simp [h25]) (by simp [h25, c4, a5])
      (by simp only [Expr.cost]; omega) ?_
    refine ends_skip ⟨j + 1, by omega, by omega, by simp, keep_upd hK 25 rfl _, ?_, ?_⟩
    · intro a ha; simp only; rw [Function.update_of_ne (by omega)]; exact hFr a ha
    · intro q hq
      simp only
      by_cases hqj : q = j
      · subst hqj; simp
      · rw [Function.update_of_ne (by omega)]; exact hZ q (by omega)
  · simp only [Cond.Holds, Expr.val, h25, R'.r1] at hc
    have hjm : j = m := by have : ¬ (j < m) := fun h => hc (by exact_mod_cast h); omega
    exact ⟨j, by omega, hj, h25, hK, hFr, hZ⟩

/-- Invariant of the time loop (register 17). -/
def TI {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (μ0 : ℕ → ℤ) (K0 : ℕ) (loc0 : ℕ → ℤ)
    (n' : ℕ) (σ : State) : Prop :=
  ∃ t : ℕ, ∃ buf : List (ℕ × ℕ), n' = I.d ⟨i, hi⟩ + 1 - t ∧ a I ⟨i, hi⟩ ≤ t ∧
    t ≤ I.d ⟨i, hi⟩ + 1 ∧
    Keep S17 loc0 σ.loc ∧ σ.loc 17 = (t : ℤ) ∧ σ.loc 24 = (buf.length : ℤ) ∧
    (∀ a, a < Ub I ∨ (tableBase I ≤ a ∧ a < Fb I) → σ.mem a = μ0 a) ∧
    Bufd I σ.mem buf ∧ Sound I i buf ∧
    buf.length ≤ m * (t - a I ⟨i, hi⟩) * (dmax I + 1) ^ (m - 1) ∧
    (∀ x ∈ loads I, ∀ r : Fin m, a I ⟨i, hi⟩ ≤ x r → x r < t → Hdl I i hi buf x r) ∧
    BLI I i K0 μ0 buf σ

/-- Per-round budget of the time loop. -/
def bT (m B : ℕ) : ℕ := 14 * m + 30 + B * (3 + 1 + (44 * (m * m) + 300 * m + 100)) + 4


set_option maxHeartbeats 1000000 in
theorem t_loop {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits}
    {μ0 : ℕ → ℤ} {P : Program} {d : ℕ} (E : Env I i hi lim μ0)
    (h21 : I.p ⟨i, hi⟩ ≤ a I ⟨i, hi⟩ ∧ cbar I ⟨i, hi⟩ = Finset.Icc (a I ⟨i, hi⟩) (I.d ⟨i, hi⟩))
    (loc0 : ℕ → ℤ) (R : Regs I i hi loc0) (K0 : ℕ) (EB : EnvB I i μ0 K0)
    (hcapT : recordStart I +
      3 * (K0 + m * (I.d ⟨i, hi⟩ + 1 - a I ⟨i, hi⟩) * (dmax I + 1) ^ (m - 1)) ≤ lim.space) :
    ∀ n' σ, TI I i hi μ0 K0 loc0 n' σ → Ends lim P d
      (.while (v 17 ≤' v 16) (statements [
            .set 25 (k 0),
            .while (v 25 <' v 1) (statements [.store (v 7 +' v 25) (k 0), increment 25]),
            .set 18 (k 0),
            .while (v 18 =' k 0) (statements [
              .set 19 (k 0),
              .while (v 19 <' v 1) (statements [
                .set 20 (k 0), .set 25 (k 0), .set 26 (k 0),
                .while (v 25 <' v 1) (statements [
                  .ite (v 25 =' v 19)
                    (statements [.set 28 (v 17), .set 21 (M (v 6 +' v 25))])
                    (statements [.set 28 (M (v 7 +' v 26)), increment 26]),
                  .set 20 (v 20 +' v 28 *' M (v 6 +' v 25)), increment 25]),
                .set 22 (v 20 -' v 14 *' v 21),
                .ite (M (v 8 +' k 3 *' v 22) =' k 1) (statements [
                  .set 23 (M (v 8 +' k 3 *' v 22 +' k 1) +' v 15),
                  .ite (M (v 8 +' k 3 *' v 20) =' k 0)
                    (appendCandidate true)
                    (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23)
                      (appendCandidate true) .skip)]) .skip,
                increment 19]),
              .set 25 (k 0), .set 27 (k 1),
              .while (v 27 =' k 1)
                (.ite (v 25 <' v 1 -' k 1)
                  (statements [
                    .ite (M (v 7 +' v 25) <' v 5)
                      (statements [.store (v 7 +' v 25) (M (v 7 +' v 25) +' k 1),
                        .set 27 (k 0)])
                      (statements [.store (v 7 +' v 25) (k 0), increment 25])])
                  (statements [.set 18 (k 1), .set 27 (k 0)]))]),
            increment 17]))
      σ (n' * (5 + 1 + bT m ((dmax I + 1) ^ (m - 1))) + 5 + 1) (TI I i hi μ0 K0 loc0 0) := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hN := E.tableSize_pos
  have hNR := E.N_le
  have hm := E.hm
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  set B' := (dmax I + 1) ^ (m - 1) with hB'
  have hBN : (dmax I + 1) * B' = tableSize I := by
    rw [hB', tableSize, ← pow_succ']; congr 1; omega
  have hpa := h21.1
  have hp1 := I.p_pos ⟨i, hi⟩
  have hdd := d_le_dmax I ⟨i, hi⟩
  apply ends_while (TI I i hi μ0 K0 loc0) (bT m B')
  rintro n' ⟨loc, μ⟩ ⟨t, buf, rfl, hat, htd1, hK, h17, h24, hFr, hB, hS, hlen, hC, hBL⟩
  dsimp only at *
  have R' : Regs I i hi loc := regs_keep R (by intro y hy; exact hy) hK
  have hdw : |((I.d ⟨i, hi⟩ : ℕ) : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := I.d ⟨i, hi⟩ + 1) (by push_cast; ring) (by have := E.B_le; omega)
  refine ⟨by simp [R'.r16, hdw, a5], fun hc => ?_, fun hc => ?_⟩
  swap
  · simp only [Cond.Holds, Expr.val, Op.eval, h17, R'.r16, Nat.cast_one] at hc
    have : t = I.d ⟨i, hi⟩ + 1 := by
      have : ¬ ((t : ℤ) < (I.d ⟨i, hi⟩ : ℤ) + 1) := hc
      omega
    exact ⟨t, buf, by omega, hat, htd1, hK, h17, h24, hFr, hB, hS, hlen, hC, hBL⟩
  simp only [Cond.Holds, Expr.val, Op.eval, h17, R'.r16, Nat.cast_one] at hc
  have htd : t ≤ I.d ⟨i, hi⟩ := by
    have : (t : ℤ) < (I.d ⟨i, hi⟩ : ℤ) + 1 := hc
    omega
  refine ⟨by omega, ?_⟩
  have htc : t ∈ cbar I ⟨i, hi⟩ := by rw [h21.2]; simp [hat, htd]
  have hcap : buf.length + m * B' ≤ m * tableSize I := by
    rw [← hBN]
    obtain ⟨s, hs⟩ : ∃ s, t = a I ⟨i, hi⟩ + s := ⟨t - a I ⟨i, hi⟩, by omega⟩
    have hs' : t - a I ⟨i, hi⟩ = s := by omega
    rw [hs', ← hB'] at hlen
    have h2 : m * (s + 1) * B' ≤ m * (dmax I + 1) * B' := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
    calc buf.length + m * B' ≤ m * s * B' + m * B' := by omega
      _ = m * (s + 1) * B' := by ring
      _ ≤ m * (dmax I + 1) * B' := h2
      _ = m * ((dmax I + 1) * B') := by ring
  simp only [statements_cons, statements_nil, increment]
  refine ends_setN 0 (by simp) (by simp [a0]) (by unfold bT; simp only [Expr.cost]; omega) ?_
  set loc1 := Function.update loc 25 0 with hloc1
  have K1 : Keep S17 loc0 loc1 := keep_upd hK 25 (by unfold S17; omega) _
  have R1 : Regs I i hi loc1 := regs_keep R (by intro y hy; exact hy) K1
  have hz : (m - 0) * (3 + 1 + 10) = 14 * m := by rw [Nat.sub_zero]; ring
  refine ends_seqB ((m - 0) * (3 + 1 + 10) + 3 + 1)
    (zero_loop E μ loc1 R1 (m - 0) ⟨loc1, μ⟩ ⟨0, rfl, Nat.zero_le _, by simp [hloc1],
      keep_refl _ _, fun _ _ => rfl, fun q hq => absurd hq (Nat.not_lt_zero _)⟩) ?_
    (by unfold bT; simp only [Expr.cost]; omega)
  rintro ⟨loc2, μ2⟩ ⟨j, hj0, hjm, -, K2, hF2, hZ2⟩
  dsimp only at *
  have hjm' : j = m := by omega
  have K2' : Keep S17 loc0 loc2 := keep_trans K1 (keep_mono K2 (by intro y hy; unfold S17; omega))
  refine ends_setN 0 (by simp) (by simp [a0]) (by unfold bT; simp only [Expr.cost]; omega) ?_
  set loc3 := Function.update loc2 18 0 with hloc3
  have K3 : Keep S17 loc0 loc3 := keep_upd K2' 18 (by unfold S17; omega) _
  have R3 : Regs I i hi loc3 := regs_keep R (by intro y hy; exact hy) K3
  have l17 : loc3 17 = t := by
    simp only [hloc3]; rw [Function.update_of_ne (by omega), K2 17 (by omega)]; simp [hloc1, h17]
  have l24 : loc3 24 = buf.length := by
    simp only [hloc3]; rw [Function.update_of_ne (by omega), K2 24 (by omega)]; simp [hloc1, h24]
  have hF2' : ∀ a, a < Ub I ∨ (tableBase I ≤ a ∧ a < Fb I) → μ2 a = μ0 a := by
    intro a ha; rw [hF2 a (by omega)]; exact hFr a ha
  have hBL2 : BLI I i K0 μ0 buf ⟨loc3, μ2⟩ :=
    bli_congr hBL (by show loc3 12 = loc 12
                      simp only [hloc3]; rw [Function.update_of_ne (by omega), K2 12 (by omega)]
                      simp [hloc1])
      (fun a ha => hF2 a (Or.inr (by omega)))
  have hcapO : recordStart I + 3 * (K0 + buf.length + m * B') ≤ lim.space := by
    have h2 : m * (t - a I ⟨i, hi⟩) * B' + m * B' ≤ m * (I.d ⟨i, hi⟩ + 1 - a I ⟨i, hi⟩) * B' := by
      have : m * (t - a I ⟨i, hi⟩) * B' + m * B' = m * (t - a I ⟨i, hi⟩ + 1) * B' := by ring
      rw [this]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have : buf.length ≤ m * (t - a I ⟨i, hi⟩) * B' := hlen
    omega
  have hB2 : Bufd I μ2 buf := by
    intro q hq; rw [hF2 _ (by omega), hF2 _ (by omega)]; exact hB q hq
  refine ends_seqB (B' * (3 + 1 + (44 * (m * m) + 300 * m + 100)) + 3 + 1)
    (odo_loop E t (by omega) htc (by omega) buf hcap loc3 R3 K0 EB hcapO B' ⟨loc3, μ2⟩
      (Or.inl ⟨fun _ => 0, buf, by simp [nu, hB'], fun _ => Nat.zero_le _, keep_refl _ _, l17, by simp [hloc3],
        l24, hF2', fun q hq => by simp; exact hZ2 q (by omega), hB2, hS, fun e he => he,
        by simp [nu], fun x _ r _ h => absurd h (by simp [nu]), hBL2⟩)) ?_
    (by unfold bT; simp only [Expr.cost]
        omega)
  rintro ⟨loc4, μ4⟩ ⟨buf', l18, K4, m17, m24, hF4, hB4, hS4, hsub4, hlen4, hC4, hBL4⟩
  dsimp only at *
  have K4' : Keep S17 loc0 loc4 := keep_trans K3 K4
  have ht1 : |(t : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := t + 1) (by push_cast; ring) (by have := E.B_le; omega)
  refine ends_setN ((t + 1 : ℕ) : ℤ) (by simp [m17]) (by simp [m17, ht1, a5])
    (by unfold bT; simp only [Expr.cost]; omega) ?_
  refine ends_skip ⟨t + 1, buf', by omega, by omega, by omega,
    keep_upd K4' 17 (by unfold S17; omega) _, by simp, by simp [m24], hF4, hB4, hS4, ?_, ?_,
    bli_congr hBL4 (by simp) (fun _ _ => rfl)⟩
  · have : m * (t + 1 - a I ⟨i, hi⟩) * B' = m * (t - a I ⟨i, hi⟩) * B' + m * B' := by
      rw [show t + 1 - a I ⟨i, hi⟩ = (t - a I ⟨i, hi⟩) + 1 by omega]; ring
    have e1 : buf.length ≤ m * (t - a I ⟨i, hi⟩) * B' := hlen
    have e2 : buf'.length ≤ buf.length + m * B' := hlen4
    show buf'.length ≤ m * (t + 1 - a I ⟨i, hi⟩) * B'
    omega
  · intro x hx r har hlt
    by_cases hxt : x r = t
    · exact hC4 x hx r hxt
    · exact hdl_mono (hC x hx r har (by omega)) hsub4

end LawlerCompress.LM35R

end -- Solutions.WIP_LM35B_RTLoop

section -- Solutions.WIP_LM35B_RDefer
set_option autoImplicit false

namespace LawlerCompress.LM35R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35B

/-- The table as a function, stored in `μ`. -/
def TabF {m : ℕ} (I : Instance m) (f : (Fin m → ℕ) → WithBot ℕ) (μ : ℕ → ℤ) : Prop :=
  ∀ x ∈ loads I,
    match f x with
    | ⊥ => μ (tableBase I + 3 * loadIndex I x) = 0
    | (w : ℕ) => μ (tableBase I + 3 * loadIndex I x) = 1 ∧
        μ (tableBase I + 3 * loadIndex I x + 1) = w

def stepF {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (acc : WithBot ℕ) (e : ℕ × ℕ) : WithBot ℕ :=
  if e.1 = loadIndex I x then max acc ((e.2 : ℕ) : WithBot ℕ) else acc

/-- The table after the deferred writes of `l`. -/
def Tl {m : ℕ} (I : Instance m) (i : ℕ) (l : List (ℕ × ℕ)) (x : Fin m → ℕ) : WithBot ℕ :=
  l.foldl (stepF I x) (algTable I i x)

lemma foldl_ge {m : ℕ} (I : Instance m) (x : Fin m → ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : WithBot ℕ), init ≤ l.foldl (stepF I x) init
  | [], _ => le_rfl
  | e :: l, init => by
      simp only [List.foldl_cons]
      refine le_trans ?_ (foldl_ge I x l _)
      unfold stepF; split_ifs
      · exact le_max_left _ _
      · exact le_rfl

lemma foldl_mem {m : ℕ} (I : Instance m) (x : Fin m → ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : WithBot ℕ) (e : ℕ × ℕ), e ∈ l → e.1 = loadIndex I x →
      ((e.2 : ℕ) : WithBot ℕ) ≤ l.foldl (stepF I x) init
  | [], _, _, he, _ => by simp at he
  | e' :: l, init, e, he, hx => by
      simp only [List.foldl_cons]
      rcases List.mem_cons.1 he with rfl | he
      · refine le_trans ?_ (foldl_ge I x l _)
        unfold stepF; rw [if_pos hx]; exact le_max_right _ _
      · exact foldl_mem I x l _ e he hx

lemma foldl_le {m : ℕ} (I : Instance m) (x : Fin m → ℕ) (M : WithBot ℕ) :
    ∀ (l : List (ℕ × ℕ)) (init : WithBot ℕ), init ≤ M →
      (∀ e ∈ l, e.1 = loadIndex I x → ((e.2 : ℕ) : WithBot ℕ) ≤ M) →
      l.foldl (stepF I x) init ≤ M
  | [], _, h, _ => h
  | e :: l, init, h, hl => by
      simp only [List.foldl_cons]
      refine foldl_le I x M l _ ?_ (fun e' he' => hl e' (List.mem_cons_of_mem _ he'))
      unfold stepF; split_ifs with hx
      · exact max_le h (hl e List.mem_cons_self hx)
      · exact h

lemma Tl_succ {m : ℕ} (I : Instance m) (i : ℕ) (buf : List (ℕ × ℕ)) (q : ℕ)
    (hq : q < buf.length) (x : Fin m → ℕ) :
    Tl I i (buf.take (q + 1)) x = stepF I x (Tl I i (buf.take q) x) buf[q] := by
  unfold Tl
  rw [List.take_succ_eq_append_getElem hq, List.foldl_append]
  rfl

lemma Tl_eq {m : ℕ} (I : Instance m) (i : ℕ) (hi : i < I.n) (buf : List (ℕ × ℕ))
    (hS : Sound I i buf)
    (h21 : cbar I ⟨i, hi⟩ = Finset.Icc (a I ⟨i, hi⟩) (I.d ⟨i, hi⟩))
    (hC : ∀ x ∈ loads I, ∀ r : Fin m, a I ⟨i, hi⟩ ≤ x r → x r < I.d ⟨i, hi⟩ + 1 →
      Hdl I i hi buf x r)
    (x : Fin m → ℕ) (hx : x ∈ loads I) : Tl I i buf x = algTable I (i + 1) x := by
  apply le_antisymm
  · refine foldl_le I x _ buf _ (old_le_succ I i hi x hx) ?_
    intro e he hex
    obtain ⟨x', hx', h1, h2⟩ := hS e he
    have : x' = x := loadIndex_inj I x' x hx' hx (h1.symm.trans hex)
    subst this; exact h2
  · rw [algTable_succ I i hi x hx]
    refine max_le (foldl_ge I x buf _) (Finset.sup_le fun r _ => ?_)
    split_ifs with hcond
    · obtain ⟨_, hc⟩ := hcond
      rw [h21, Finset.mem_Icc] at hc
      by_cases hlt : algTable I i x < cand I i hi x r
      · obtain ⟨e, he, h1, h2⟩ := hC x hx r hc.1 (by omega) hlt
        exact le_trans h2 (foldl_mem I x buf _ e he h1)
      · exact le_trans (not_lt.1 hlt) (foldl_ge I x buf _)
    · exact bot_le

def SD (y : ℕ) : Prop := y = 20 ∨ y = 23 ∨ y = 25 ∨ y = 28

lemma tabP_write {m : ℕ} {I : Instance m} {μ : ℕ → ℤ} {K b : ℕ} (hT : TabP I μ K b)
    (x : Fin m → ℕ) (hx : x ∈ loads I) (val ptr : ℕ)
    (hptr : ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * K)
    (hpw : PW I μ ptr b x val) :
    TabP I (Function.update (Function.update (Function.update μ
      (tableBase I + 3 * loadIndex I x) 1) (tableBase I + 3 * loadIndex I x + 1) (val : ℤ))
      (tableBase I + 3 * loadIndex I x + 2) (ptr : ℤ)) K b := by
  have hrs : tableBase I + 3 * tableSize I ≤ recordStart I := by unfold recordStart; omega
  have hlx := loadIndex_lt I x hx
  have hrec : ∀ a, recordStart I ≤ a → a < recordStart I + 3 * K →
      (Function.update (Function.update (Function.update μ
      (tableBase I + 3 * loadIndex I x) 1) (tableBase I + 3 * loadIndex I x + 1) (val : ℤ))
      (tableBase I + 3 * loadIndex I x + 2) (ptr : ℤ)) a = μ a := by
    intro a h1 _
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]
  intro y hy h1
  by_cases hyx : y = x
  · subst hyx
    refine ⟨val, ?_, ptr, by simp, hptr, pw_transport hpw K hptr hrec⟩
    rw [Function.update_of_ne (by omega), Function.update_self]
  · have hne : loadIndex I y ≠ loadIndex I x := fun h => hyx (loadIndex_inj I y x hy hx h)
    have hly := loadIndex_lt I y hy
    have e0 : ∀ k, k < 3 → (Function.update (Function.update (Function.update μ
      (tableBase I + 3 * loadIndex I x) 1) (tableBase I + 3 * loadIndex I x + 1) (val : ℤ))
      (tableBase I + 3 * loadIndex I x + 2) (ptr : ℤ)) (tableBase I + 3 * loadIndex I y + k) =
        μ (tableBase I + 3 * loadIndex I y + k) := by
      intro k hk
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    have e00 := e0 0 (by norm_num)
    simp only [Nat.add_zero] at e00
    rw [e00] at h1
    obtain ⟨w, hw, p', hp', hpr, hpw'⟩ := hT y hy h1
    exact ⟨w, by rw [e0 1 (by norm_num)]; exact hw, p', by rw [e0 2 (by norm_num)]; exact hp', hpr,
      pw_transport hpw' K hpr hrec⟩

lemma tabP_lift {m : ℕ} {I : Instance m} {μ μ' : ℕ → ℤ} {K K' b b' : ℕ} (hT : TabP I μ K b)
    (hK : K ≤ K') (hb : b ≤ b')
    (htab : ∀ a, tableBase I ≤ a → a < tableBase I + 3 * tableSize I → μ' a = μ a)
    (hrec : ∀ a, recordStart I ≤ a → a < recordStart I + 3 * K → μ' a = μ a) :
    TabP I μ' K' b' := by
  intro y hy h1
  have hly := loadIndex_lt I y hy
  rw [htab _ (by omega) (by omega)] at h1
  obtain ⟨w, hw, p', hp', hpr, hpw'⟩ := hT y hy h1
  refine ⟨w, by rw [htab _ (by omega) (by omega)]; exact hw, p',
    by rw [htab _ (by omega) (by omega)]; exact hp', ?_,
    pw_bound_mono (pw_transport hpw' K hpr hrec) hb⟩
  rcases hpr with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h.1, by omega⟩

def DI {m : ℕ} (I : Instance m) (i : ℕ) (Kf : ℕ) (buf : List (ℕ × ℕ)) (μb : ℕ → ℤ) (loc0 : ℕ → ℤ)
    (n' : ℕ) (σ : State) : Prop :=
  ∃ q, n' = buf.length - q ∧ q ≤ buf.length ∧ σ.loc 25 = (q : ℤ) ∧ Keep SD loc0 σ.loc ∧
    (∀ a, a < tableBase I ∨ Fb I ≤ a → σ.mem a = μb a) ∧ TabF I (Tl I i (buf.take q)) σ.mem ∧
    TabP I σ.mem Kf (i + 1)

lemma val_cell {m : ℕ} (I : Instance m) (f : (Fin m → ℕ) → WithBot ℕ) (μ : ℕ → ℤ)
    (h : TabF I f μ) (x : Fin m → ℕ) (hx : x ∈ loads I) :
    (f x = ⊥ ∧ μ (tableBase I + 3 * loadIndex I x) = 0) ∨
    ∃ o : ℕ, f x = (o : WithBot ℕ) ∧ μ (tableBase I + 3 * loadIndex I x) = 1 ∧
      μ (tableBase I + 3 * loadIndex I x + 1) = o := by
  have := h x hx
  rcases hf : f x with _ | o
  · rw [hf] at this; exact Or.inl ⟨rfl, this⟩
  · rw [hf] at this; exact Or.inr ⟨o, rfl, this⟩

set_option maxHeartbeats 1000000 in
theorem defer_loop {m : ℕ} {I : Instance m} {i : ℕ} {hi : i < I.n} {lim : Limits}
    {μ0 : ℕ → ℤ} {P : Program} {d : ℕ} (E : Env I i hi lim μ0) (buf : List (ℕ × ℕ))
    (μb : ℕ → ℤ) (hB : Bufd I μb buf) (hS : Sound I i buf) (hL : buf.length ≤ m * tableSize I)
    (loc0 : ℕ → ℤ) (R : Regs I i hi loc0) (h24 : loc0 24 = (buf.length : ℤ)) (Kf : ℕ)
    (hBP : ∀ q (h : q < buf.length), ∃ x ∈ loads I, (buf[q]).1 = loadIndex I x ∧
      ∃ ptr : ℕ, μb (Fb I + 3 * q + 2) = ptr ∧
        (ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * Kf) ∧
        PW I μb ptr (i + 1) x (buf[q]).2) :
    ∀ n' σ, DI I i Kf buf μb loc0 n' σ → Ends lim P d
      (.while (v 25 <' v 24) (statements [
            .set 20 (M (v 10 +' k 3 *' v 25)),
            .set 23 (M (v 10 +' k 3 *' v 25 +' k 1)),
            .set 28 (k 0),
            .ite (M (v 8 +' k 3 *' v 20) =' k 0) (.set 28 (k 1))
              (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23) (.set 28 (k 1)) .skip),
            .ite (v 28 =' k 1) (statements [
              .store (v 8 +' k 3 *' v 20) (k 1),
              .store (v 8 +' k 3 *' v 20 +' k 1) (v 23),
              .store (v 8 +' k 3 *' v 20 +' k 2) (M (v 10 +' k 3 *' v 25 +' k 2))]) .skip,
            increment 25]))
      σ (n' * (3 + 1 + 100) + 3 + 1) (DI I i Kf buf μb loc0 0) := by
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hsp := E.space
  have hN := E.tableSize_pos
  have hNR := E.N_le
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
  have a3 : (3 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 3) (n := 3) (by simp) (by omega); simpa using this
  have a2 : (2 : ℤ) ≤ lim.word := by omega
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  apply ends_while (DI I i Kf buf μb loc0) 100
  rintro n' ⟨loc, μ⟩ ⟨q, rfl, hq, h25, hK, hFr, hT, hTP⟩
  dsimp only at *
  have R' : Regs I i hi loc := regs_keep R (by intro y hy; unfold SD at hy; omega) hK
  have k24 : loc 24 = buf.length := (hK 24 (by unfold SD; omega)).trans h24
  refine ⟨by simp, fun hc => ?_, fun hc => ?_⟩
  swap
  · simp only [Cond.Holds, Expr.val, h25, k24] at hc
    have : q = buf.length := by have : ¬ (q < buf.length) := fun h => hc (by exact_mod_cast h); omega
    exact ⟨q, by omega, hq, h25, hK, hFr, hT, hTP⟩
  simp only [Cond.Holds, Expr.val, h25, k24] at hc
  have hqL : q < buf.length := by exact_mod_cast hc
  refine ⟨by omega, ?_⟩
  set e := buf[q] with he
  obtain ⟨hb1, hb2⟩ := hB q hqL
  rw [← he] at hb1 hb2
  obtain ⟨x, hx, hex, -⟩ := hS e (List.getElem_mem hqL)
  obtain ⟨xb, hxb, hexb, pb, hpb, hpbr, hpbw⟩ := hBP q hqL
  have hxbx : xb = x := loadIndex_inj I xb x hxb hx (hexb.symm.trans hex)
  rw [hxbx] at hpbw
  have hpb' : μ (Fb I + 3 * q + 2) = (pb : ℤ) := by rw [hFr _ (by omega)]; exact hpb
  have hpbw' : PW I μ pb (i + 1) x e.2 := pw_transport hpbw Kf hpbr
    (fun a h1 _ => hFr a (Or.inr (by omega)))
  set idx := loadIndex I x with hidx
  have hidxN : idx < tableSize I := loadIndex_lt I x hx
  have m1 : μ (Fb I + 3 * q) = (e.1 : ℤ) := by rw [hFr _ (by omega)]; exact hb1
  have m2 : μ (Fb I + 3 * q + 1) = (e.2 : ℤ) := by rw [hFr _ (by omega)]; exact hb2
  have SS1 : |(3 : ℤ) * (q : ℤ)| ≤ lim.word := E.wordZ (n := 3 * q) (by push_cast; ring) (by omega)
  have SS2 : |((Fb I : ℕ) : ℤ) + 3 * (q : ℤ)| ≤ lim.word :=
    E.wordZ (n := Fb I + 3 * q) (by push_cast; ring) (by omega)
  have SS3 : |((Fb I : ℕ) : ℤ) + 3 * (q : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := Fb I + 3 * q + 1) (by push_cast; ring) (by omega)
  have SS4 : |((Fb I : ℕ) : ℤ) + 3 * (q : ℤ) + 2| ≤ lim.word :=
    E.wordZ (n := Fb I + 3 * q + 2) (by push_cast; ring) (by omega)
  have SS5 : (Fb I : ℤ) + 3 * (q : ℤ) + 2 < lim.space := by push_cast; omega
  have TT1 : |(3 : ℤ) * (idx : ℤ)| ≤ lim.word := E.wordZ (n := 3 * idx) (by push_cast; ring) (by omega)
  have TT2 : |((tableBase I : ℕ) : ℤ) + 3 * (idx : ℤ)| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx) (by push_cast; ring) (by omega)
  have TT3 : |((tableBase I : ℕ) : ℤ) + 3 * (idx : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx + 1) (by push_cast; ring) (by omega)
  have TT4 : |((tableBase I : ℕ) : ℤ) + 3 * (idx : ℤ) + 2| ≤ lim.word :=
    E.wordZ (n := tableBase I + 3 * idx + 2) (by push_cast; ring) (by omega)
  have TT5 : (tableBase I : ℤ) + 3 * (idx : ℤ) + 2 < lim.space := by push_cast; omega
  have TT1' : 3 * (idx : ℤ) ≤ lim.word := le_trans (le_abs_self _) TT1
  have SS1' : 3 * (q : ℤ) ≤ lim.word := le_trans (le_abs_self _) SS1
  have hq1 : |(q : ℤ) + 1| ≤ lim.word := E.wordZ (n := q + 1) (by push_cast; ring) (by omega)
  set cur := Tl I i (buf.take q) x with hcur
  -- the second half of the body
  have cont : ∀ (loc' : ℕ → ℤ) (c : ℕ), Keep SD loc0 loc' → loc' 25 = q → loc' 20 = idx →
      loc' 23 = e.2 → loc' 28 = c → (c = 1 ↔ cur < ((e.2 : ℕ) : WithBot ℕ)) → (c = 0 ∨ c = 1) →
      ∀ T, 60 ≤ T → Ends lim P d (statements [
            .ite (v 28 =' k 1) (statements [
              .store (v 8 +' k 3 *' v 20) (k 1),
              .store (v 8 +' k 3 *' v 20 +' k 1) (v 23),
              .store (v 8 +' k 3 *' v 20 +' k 2) (M (v 10 +' k 3 *' v 25 +' k 2))]) .skip,
            increment 25]) ⟨loc', μ⟩ T (DI I i Kf buf μb loc0 (buf.length - q - 1)) := by
    intro loc' c K' l25 l20 l23 l28 hc01 hc T hTT
    have R'' : Regs I i hi loc' := regs_keep R (by intro y hy; unfold SD at hy; omega) K'
    simp only [statements_cons, statements_nil, increment]
    refine ends_iteSeq (by simp [a5]) (by simp only [Cond.cost, Expr.cost]; omega) ?_ ?_
    · intro h1
      simp only [Cond.Holds, Expr.val, l28, Nat.cast_one] at h1
      have hc1 : c = 1 := by exact_mod_cast h1
      have hupd := hc01.1 hc1
      refine ends_assoc ?_
      refine ends_storeN (tableBase I + 3 * idx) 1 (by simp [R''.r8, l20]) (by omega) (by simp)
        (by simp [R''.r8, l20, TT1, TT1', TT2, a3]) (by simp [a5]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_assoc ?_
      refine ends_storeN (tableBase I + 3 * idx + 1) (e.2 : ℤ) (by simp [R''.r8, l20]) (by omega)
        (by simp [l23]) (by simp [R''.r8, l20, TT1, TT1', TT2, TT3, a3, a5]) (by simp)
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_assoc ?_
      refine ends_storeN (tableBase I + 3 * idx + 2) (μ (Fb I + 3 * q + 2))
        (by simp [R''.r8, l20]) (by omega)
        (by simp [R''.r10, l25, toNat_lin3_2]; rw [Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)])
        (by simp [R''.r8, l20, TT1, TT1', TT2, TT4, a3, a2])
        (by simp [R''.r10, l25, SS1, SS1', SS2, SS4, a3, a2, Limits.Addr]; push_cast; omega)
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skipSeq ?_
      refine ends_setN ((q + 1 : ℕ) : ℤ) (by simp [l25]) (by simp [l25, hq1, a5])
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skip ⟨q + 1, by omega, by omega, by simp, keep_upd K' 25 (by unfold SD; omega) _,
        ?_, ?_, ?_⟩
      · intro a ha; simp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hFr a ha
      · intro y hy
        rw [Tl_succ I i buf q hqL y, ← he]
        unfold stepF
        by_cases hyx : e.1 = loadIndex I y
        · have hyx' : y = x := loadIndex_inj I y x hy hx (hyx.symm.trans hex)
          subst hyx'
          rw [if_pos hyx, ← hcur, max_eq_right hupd.le]
          simp only [← hidx]
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
          · rw [Function.update_of_ne (by omega)]; simp
        · rw [if_neg hyx]
          have hne : loadIndex I y ≠ idx := fun h => hyx (hex.trans h.symm)
          have hyN := loadIndex_lt I y hy
          have := hT y hy
          rcases hTy : Tl I i (List.take q buf) y with _ | o <;> rw [hTy] at this <;> simp only at this ⊢
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact this
          · refine ⟨?_, ?_⟩
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]; exact this.1
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]; exact this.2
      · show TabP I (Function.update (Function.update (Function.update μ _ _) _ _) _
          (μ (Fb I + 3 * q + 2))) Kf (i + 1)
        rw [hpb']
        exact tabP_write hTP x hx e.2 pb hpbr hpbw'
    · intro h1
      simp only [Cond.Holds, Expr.val, l28, Nat.cast_one] at h1
      have hc0 : c = 0 := by
        rcases hc with h | h
        · exact h
        · exfalso; apply h1; rw [h]; simp
      have hnupd : ¬ cur < ((e.2 : ℕ) : WithBot ℕ) := fun h => by
        have := hc01.2 h; omega
      refine ends_skipSeq ?_
      refine ends_setN ((q + 1 : ℕ) : ℤ) (by simp [l25]) (by simp [l25, hq1, a5])
        (by simp only [Expr.cost, Cond.cost]; omega) ?_
      refine ends_skip ⟨q + 1, by omega, by omega, by simp, keep_upd K' 25 (by unfold SD; omega) _,
        hFr, ?_, hTP⟩
      intro y hy
      rw [Tl_succ I i buf q hqL y, ← he]
      unfold stepF
      by_cases hyx : e.1 = loadIndex I y
      · have hyx' : y = x := loadIndex_inj I y x hy hx (hyx.symm.trans hex)
        subst hyx'
        rw [if_pos hyx, ← hcur, max_eq_left (not_lt.1 hnupd)]
        exact hT y hy
      · rw [if_neg hyx]; exact hT y hy
  simp only [statements_cons, statements_nil, increment]
  refine ends_setN (e.1 : ℤ) (by simp [R'.r10, h25, m1]) (by simp [R'.r10, h25, SS1, SS1', SS2, a3, Limits.Addr, hsp]; push_cast; omega)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  refine ends_setN (e.2 : ℤ) (by simp [R'.r10, h25, m2]) (by simp [R'.r10, h25, SS1, SS1', SS2, SS3, a3, a5, Limits.Addr, hsp]; push_cast; omega)
    (by simp only [Expr.cost, Cond.cost]; omega) ?_
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
  set loc1 := Function.update (Function.update (Function.update loc 20 (e.1 : ℤ)) 23 (e.2 : ℤ)) 28 0
    with hloc1
  have K1 : Keep SD loc0 loc1 := keep_upd (keep_upd (keep_upd hK 20 (by unfold SD; omega) _) 23
    (by unfold SD; omega) _) 28 (by unfold SD; omega) _
  have R1 : Regs I i hi loc1 := regs_keep R (by intro y hy; unfold SD at hy; omega) K1
  have n20 : loc1 20 = idx := by simp [hloc1, hex]
  have n23 : loc1 23 = e.2 := by simp [hloc1]
  have n25 : loc1 25 = q := by simp [hloc1, h25]
  have hcell := val_cell I _ μ hT x hx
  rw [← hidx, ← hcur] at hcell
  refine ends_iteSeq (by simp [R1.r8, n20, TT1, TT1', TT2, a3, Limits.Addr, hsp, a0]; push_cast; omega)
    (by simp only [Cond.cost, Expr.cost]; omega) ?_ ?_
  · intro h1
    simp only [Cond.Holds, Expr.val, Op.eval, R1.r8, n20, Nat.cast_ofNat, toNat_lin3,
      Nat.cast_zero] at h1
    have hbot : cur = ⊥ := by
      rcases hcell with ⟨h, -⟩ | ⟨o, -, h, -⟩
      · exact h
      · rw [h] at h1; simp at h1
    refine ends_setN 1 (by simp) (by simp [a5]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
    exact cont _ 1 (keep_upd K1 28 (by unfold SD; omega) _) (by simp [n25]) (by simp [n20])
      (by simp [n23]) (by simp) ⟨fun _ => by rw [hbot]; exact WithBot.bot_lt_coe _, fun _ => rfl⟩
      (Or.inr rfl) _ (by simp only [Cond.cost, Expr.cost]; omega)
  · intro h1
    simp only [Cond.Holds, Expr.val, Op.eval, R1.r8, n20, Nat.cast_ofNat, toNat_lin3,
      Nat.cast_zero] at h1
    obtain ⟨o, ho, hf, hv⟩ : ∃ o : ℕ, cur = (o : WithBot ℕ) ∧
        μ (tableBase I + 3 * idx) = 1 ∧ μ (tableBase I + 3 * idx + 1) = o := by
      rcases hcell with ⟨-, h⟩ | h
      · exact absurd h h1
      · exact h
    refine ends_iteSeq (by simp [R1.r8, n20, TT1, TT1', TT2, TT3, a3, a5, Limits.Addr, hsp]; push_cast; omega)
      (by simp only [Cond.cost, Expr.cost]; omega) ?_ ?_
    · intro h2
      simp only [Cond.Holds, Expr.val, Op.eval, R1.r8, n20, n23, Nat.cast_ofNat, Nat.cast_one,
        toNat_lin3_1] at h2
      rw [hv] at h2
      have hlt : o < e.2 := by exact_mod_cast h2
      refine ends_setN 1 (by simp) (by simp [a5]) (by simp only [Expr.cost, Cond.cost]; omega) ?_
      exact cont _ 1 (keep_upd K1 28 (by unfold SD; omega) _) (by simp [n25]) (by simp [n20])
        (by simp [n23]) (by simp) ⟨fun _ => by rw [ho]; exact_mod_cast hlt, fun _ => rfl⟩
        (Or.inr rfl) _ (by simp only [Cond.cost, Expr.cost]; omega)
    · intro h2
      simp only [Cond.Holds, Expr.val, Op.eval, R1.r8, n20, n23, Nat.cast_ofNat, Nat.cast_one,
        toNat_lin3_1] at h2
      rw [hv] at h2
      have hle : e.2 ≤ o := by
        have : ¬ ((o : ℤ) < (e.2 : ℤ)) := h2
        omega
      refine ends_skipSeq ?_
      refine cont loc1 0 K1 n25 n20 n23 (by simp [hloc1]) ⟨fun h => absurd h (by norm_num),
        fun h => by rw [ho] at h; exact absurd (WithBot.coe_lt_coe.1 h) (not_lt.2 hle)⟩ (Or.inl rfl) _
        (by simp only [Cond.cost, Expr.cost]; omega)

end LawlerCompress.LM35R

end -- Solutions.WIP_LM35B_RDefer

section -- Solutions.WIP_LM35B_RRound
set_option autoImplicit false

namespace LawlerCompress.LM35R
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35B

lemma toNat_job (i f : ℕ) :
    (((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * (i : ℤ) + ((f : ℕ) : ℤ)).toNat = 2 + 3 * i + f := by omega

lemma word_two {m : ℕ} (I : Instance m) (c : ℕ) (hc : 2 ≤ c) :
    2 * (totalWeight I : ℤ) ≤ ((wordBase I : ℤ) ^ c) := by
  have hW : totalWeight I + 2 ≤ wordBase I := by unfold wordBase; omega
  have h1 : (wordBase I) ^ 2 ≤ (wordBase I) ^ c := Nat.pow_le_pow_right (by omega) hc
  have h2 : 2 * totalWeight I ≤ (wordBase I) ^ 2 := by nlinarith
  exact_mod_cast le_trans h2 h1

/-- The cost of one round, as an explicit polynomial. -/
lemma cost_bound (m s B L : ℕ) (hB : 1 ≤ B) (hL : L ≤ m * s * B) :
    60 + (s * (5 + 1 + bT m B) + 5 + 1) + 2 + (L * (3 + 1 + 100) + 3 + 1) + 4 ≤
      (44 * (m * m) + 422 * m + 200) * (1 + s * B) := by
  unfold bT
  have e1 : s * (14 * m + 40) ≤ s * B * (14 * m + 40) := by
    have : s ≤ s * B := Nat.le_mul_of_pos_right s hB
    exact Nat.mul_le_mul_right _ this
  have e2 : L * 104 ≤ m * s * B * 104 := Nat.mul_le_mul_right _ hL
  have e3 : s * (5 + 1 + (14 * m + 30 + B * (3 + 1 + (44 * (m * m) + 300 * m + 100)) + 4)) =
      s * (14 * m + 40) + s * B * (44 * (m * m) + 300 * m + 104) := by ring
  have e4 : (44 * (m * m) + 422 * m + 200) * (1 + s * B) =
      (44 * (m * m) + 422 * m + 200) + s * B * (14 * m + 40) +
        s * B * (44 * (m * m) + 300 * m + 104) + m * s * B * 104 + s * B * (4 * m + 56) := by ring
  rw [e3, e4]
  have : L * (3 + 1 + 100) = L * 104 := by norm_num
  rw [this]
  omega

set_option maxHeartbeats 1000000 in
theorem _root_.LawlerCompress.LM35B.round_bl :
    ∀ m : ℕ, 1 ≤ m → ∃ C c₀ : ℕ, 0 < C ∧ ∀ c : ℕ, c₀ ≤ c →
    ∀ I : Instance m, 1 ≤ I.n → EDD I → ∀ S : ℕ, recordStart I ≤ S → S ≤ wordBase I ^ c →
    ∀ i : ℕ, ∀ hi : i < I.n, ∀ K0 : ℕ,
      recordStart I + 3 * (K0 + m * (cbar I ⟨i, hi⟩).card * (dmax I + 1) ^ (m - 1)) ≤ S →
    ∀ σ : Light.State,
      (σ.loc 1 = (m : ℤ) ∧ σ.loc 2 = (I.n : ℤ) ∧ σ.loc 3 = (header I : ℤ) ∧
        σ.loc 4 = ((header I + 16 : ℕ) : ℤ) ∧ σ.loc 5 = (dmax I : ℤ) ∧
        σ.loc 6 = ((header I + 18 + 5 * I.n : ℕ) : ℤ) ∧
        σ.loc 7 = ((header I + 18 + 5 * I.n + m : ℕ) : ℤ) ∧
        σ.loc 8 = (tableBase I : ℤ) ∧ σ.loc 9 = (tableSize I : ℤ) ∧
        σ.loc 10 = ((tableBase I + 3 * tableSize I : ℕ) : ℤ)) →
      σ.loc 13 = (i : ℤ) →
      (∀ addr < (encode I).length, σ.mem addr = Light.memOf (encode I) addr) →
      (∀ j : Fin I.n, σ.mem (header I + 16 + j.val) = (a I j : ℤ)) →
      (∀ r < m, σ.mem (header I + 18 + 5 * I.n + r) = ((dmax I + 1) ^ r : ℕ)) →
      (∀ x ∈ loads I,
        match algTable I i x with
        | ⊥ => σ.mem (tableBase I + 3 * loadIndex I x) = 0
        | (w : ℕ) => σ.mem (tableBase I + 3 * loadIndex I x) = 1 ∧
            σ.mem (tableBase I + 3 * loadIndex I x + 1) = w) →
      σ.loc 12 = ((recordStart I + 3 * K0 : ℕ) : ℤ) →
      Recs I σ.mem K0 →
      TabP I σ.mem K0 i →
      Light.Ends (limits I c S 2) algorithm2BacklinkProgram 1
        (statements [
          .set 14 (jobField 0 (v 13)), .set 15 (jobField 2 (v 13)),
          .set 16 (jobField 1 (v 13)), .set 24 (k 0),
          .set 17 (M (v 4 +' v 13)),
          .while (v 17 ≤' v 16) (statements [
            .set 25 (k 0),
            .while (v 25 <' v 1) (statements [.store (v 7 +' v 25) (k 0), increment 25]),
            .set 18 (k 0),
            .while (v 18 =' k 0) (statements [
              .set 19 (k 0),
              .while (v 19 <' v 1) (statements [
                .set 20 (k 0), .set 25 (k 0), .set 26 (k 0),
                .while (v 25 <' v 1) (statements [
                  .ite (v 25 =' v 19)
                    (statements [.set 28 (v 17), .set 21 (M (v 6 +' v 25))])
                    (statements [.set 28 (M (v 7 +' v 26)), increment 26]),
                  .set 20 (v 20 +' v 28 *' M (v 6 +' v 25)), increment 25]),
                .set 22 (v 20 -' v 14 *' v 21),
                .ite (M (v 8 +' k 3 *' v 22) =' k 1) (statements [
                  .set 23 (M (v 8 +' k 3 *' v 22 +' k 1) +' v 15),
                  .ite (M (v 8 +' k 3 *' v 20) =' k 0)
                    (appendCandidate true)
                    (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23)
                      (appendCandidate true) .skip)]) .skip,
                increment 19]),
              .set 25 (k 0), .set 27 (k 1),
              .while (v 27 =' k 1)
                (.ite (v 25 <' v 1 -' k 1)
                  (statements [
                    .ite (M (v 7 +' v 25) <' v 5)
                      (statements [.store (v 7 +' v 25) (M (v 7 +' v 25) +' k 1),
                        .set 27 (k 0)])
                      (statements [.store (v 7 +' v 25) (k 0), increment 25])])
                  (statements [.set 18 (k 1), .set 27 (k 0)]))]),
            increment 17]),
          .set 25 (k 0),
          .while (v 25 <' v 24) (statements [
            .set 20 (M (v 10 +' k 3 *' v 25)),
            .set 23 (M (v 10 +' k 3 *' v 25 +' k 1)),
            .set 28 (k 0),
            .ite (M (v 8 +' k 3 *' v 20) =' k 0) (.set 28 (k 1))
              (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23) (.set 28 (k 1)) .skip),
            .ite (v 28 =' k 1) (statements [
              .store (v 8 +' k 3 *' v 20) (k 1),
              .store (v 8 +' k 3 *' v 20 +' k 1) (v 23),
              .store (v 8 +' k 3 *' v 20 +' k 2) (M (v 10 +' k 3 *' v 25 +' k 2))]) .skip,
            increment 25]), increment 13])
        σ (C * (1 + (cbar I ⟨i, hi⟩).card * (dmax I + 1) ^ (m - 1))) (fun τ =>
          (τ.loc 1 = (m : ℤ) ∧ τ.loc 2 = (I.n : ℤ) ∧ τ.loc 3 = (header I : ℤ) ∧
            τ.loc 4 = ((header I + 16 : ℕ) : ℤ) ∧ τ.loc 5 = (dmax I : ℤ) ∧
            τ.loc 6 = ((header I + 18 + 5 * I.n : ℕ) : ℤ) ∧
            τ.loc 7 = ((header I + 18 + 5 * I.n + m : ℕ) : ℤ) ∧
            τ.loc 8 = (tableBase I : ℤ) ∧ τ.loc 9 = (tableSize I : ℤ) ∧
            τ.loc 10 = ((tableBase I + 3 * tableSize I : ℕ) : ℤ)) ∧
          τ.loc 13 = ((i + 1 : ℕ) : ℤ) ∧
          (∀ addr < (encode I).length, τ.mem addr = Light.memOf (encode I) addr) ∧
          (∀ j : Fin I.n, τ.mem (header I + 16 + j.val) = (a I j : ℤ)) ∧
          (∀ r < m, τ.mem (header I + 18 + 5 * I.n + r) = ((dmax I + 1) ^ r : ℕ)) ∧
          (∀ x ∈ loads I,
            match algTable I (i + 1) x with
            | ⊥ => τ.mem (tableBase I + 3 * loadIndex I x) = 0
            | (w : ℕ) => τ.mem (tableBase I + 3 * loadIndex I x) = 1 ∧
                τ.mem (tableBase I + 3 * loadIndex I x + 1) = w) ∧
          (∀ addr < header I + 16, τ.mem addr = σ.mem addr) ∧
          ∃ K' : ℕ, K' ≤ K0 + m * (cbar I ⟨i, hi⟩).card * (dmax I + 1) ^ (m - 1) ∧
            τ.loc 12 = ((recordStart I + 3 * K' : ℕ) : ℤ) ∧
            Recs I τ.mem K' ∧ TabP I τ.mem K' (i + 1)) := by
  intro m hm
  refine ⟨44 * (m * m) + 422 * m + 200, 33 + 4 * m, by positivity, ?_⟩
  intro c hc I hn hedd S hrsS hSw i hi K0 hcap σ hl h13 hin hA hQ htab h12 hrec htp
  obtain ⟨loc, μ⟩ := σ
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10⟩ := hl
  dsimp only at l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 h13 hin hA hQ htab h12 hrec htp
  set lim := limits I c S 2 with hlim
  have hWS : (lim.space : ℤ) ≤ lim.word := by
    simp only [hlim, limits]; exact_mod_cast hSw
  have E : Env I i hi lim μ :=
    { hm := hm, hn := hn, hS := hrsS,
      hW := le_trans (by exact_mod_cast hrsS) hWS, hWS := hWS,
      hW2 := by simp only [hlim, limits]; exact word_two I c (by omega),
      strides := hQ, tab := htab, enc := hin, endp := hA }
  have EB : EnvB I i μ K0 := ⟨hrec, htp⟩
  have hS' := E.hS
  obtain ⟨hpa, had, hcb, -⟩ := lemma_2_1 hm I hn hedd ⟨i, hi⟩
  obtain ⟨eQ, eU, eT, eF, eR, eH⟩ := E.lay
  have hsp := E.space
  have hN := E.tableSize_pos
  have hNR := E.N_le
  have hBl := E.B_le
  have hlen := encode_length I
  have a5 : (1 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 1) (n := 1) (by simp) (by omega); simpa using this
  have a3 : (3 : ℤ) ≤ lim.word := by
    have := E.wordZ (z := 3) (n := 3) (by simp) (by omega); simpa using this
  have a2 : (2 : ℤ) ≤ lim.word := by omega
  have a0 : (0 : ℤ) ≤ lim.word := by omega
  have w3i : |(3 : ℤ) * (i : ℤ)| ≤ lim.word := E.wordZ (n := 3 * i) (by push_cast; ring) (by omega)
  have w3i' : 3 * (i : ℤ) ≤ lim.word := le_trans (le_abs_self _) w3i
  have w23 : |(2 : ℤ) + 3 * (i : ℤ)| ≤ lim.word :=
    E.wordZ (n := 2 + 3 * i) (by push_cast; ring) (by omega)
  have w231 : |(2 : ℤ) + 3 * (i : ℤ) + 1| ≤ lim.word :=
    E.wordZ (n := 2 + 3 * i + 1) (by push_cast; ring) (by omega)
  have w232 : |(2 : ℤ) + 3 * (i : ℤ) + 2| ≤ lim.word :=
    E.wordZ (n := 2 + 3 * i + 2) (by push_cast; ring) (by omega)
  have wA : |((header I + 16 : ℕ) : ℤ) + (i : ℤ)| ≤ lim.word :=
    E.wordZ (n := header I + 16 + i) (by push_cast; ring) (by omega)
  have ep : μ (2 + 3 * i + 0) = (I.p ⟨i, hi⟩ : ℤ) := by
    rw [hin _ (by omega)]; exact encode_p I ⟨i, hi⟩
  have ed : μ (2 + 3 * i + 1) = (I.d ⟨i, hi⟩ : ℤ) := by
    rw [hin _ (by omega)]; exact encode_d I ⟨i, hi⟩
  have ew : μ (2 + 3 * i + 2) = (I.w ⟨i, hi⟩ : ℤ) := by
    rw [hin _ (by omega)]; exact encode_w I ⟨i, hi⟩
  have ea : μ (header I + 16 + i) = (a I ⟨i, hi⟩ : ℤ) := hA ⟨i, hi⟩
  set B' := (dmax I + 1) ^ (m - 1) with hB'
  have hB1 : 1 ≤ B' := Nat.one_le_pow _ _ (by omega)
  have hBN : (dmax I + 1) * B' = tableSize I := by
    rw [hB', tableSize, ← pow_succ']; congr 1; omega
  have hcard : (cbar I ⟨i, hi⟩).card = I.d ⟨i, hi⟩ + 1 - a I ⟨i, hi⟩ := by
    rw [hcb, Nat.card_Icc]
  rw [hcard]
  rw [hcard] at hcap
  set s := I.d ⟨i, hi⟩ + 1 - a I ⟨i, hi⟩ with hs
  have hdd := d_le_dmax I ⟨i, hi⟩
  have hT200 : 200 ≤ (44 * (m * m) + 422 * m + 200) * (1 + s * B') :=
    le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
  simp only [statements_cons, statements_nil, increment]
  refine ends_setN (I.p ⟨i, hi⟩ : ℤ)
    (by show μ ((((2 : ℕ) : ℤ) + ((3 : ℕ) : ℤ) * loc 13 + ((0 : ℕ) : ℤ)).toNat) = _
        rw [h13, toNat_job]; exact ep)
    (by simp [jobField, h13, Limits.Addr, E.hS, a2, a3, w3i, w3i', w23]; omega)
    (by simp only [jobField, Expr.cost]; omega) ?_
  refine ends_setN (I.w ⟨i, hi⟩ : ℤ)
    (by simp only [jobField, Expr.val, Op.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h13]
        rw [toNat_job]; exact ew)
    (by simp [jobField, h13, Limits.Addr, E.hS, a2, a3, w3i, w3i', w23, w232]; omega)
    (by simp only [jobField, Expr.cost]; omega) ?_
  refine ends_setN (I.d ⟨i, hi⟩ : ℤ)
    (by simp only [jobField, Expr.val, Op.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, h13]
        rw [toNat_job]; exact ed)
    (by simp [jobField, h13, Limits.Addr, E.hS, a2, a3, a5, w3i, w3i', w23, w231]; omega)
    (by simp only [jobField, Expr.cost]; omega) ?_
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [jobField, Expr.cost]; omega) ?_
  refine ends_setN (a I ⟨i, hi⟩ : ℤ)
    (by simp only [Expr.val, Op.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, l4, h13, toNat_add_nat]; exact ea)
    (by simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Nat.reduceEqDiff, ↓reduceIte, l4, h13, true_and, Limits.Addr]
        refine ⟨wA, by positivity, ?_⟩
        push_cast; omega)
    (by simp only [jobField, Expr.cost]; omega) ?_
  set loc5 := Function.update (Function.update (Function.update (Function.update
    (Function.update loc 14 (I.p ⟨i, hi⟩ : ℤ)) 15 (I.w ⟨i, hi⟩ : ℤ)) 16 (I.d ⟨i, hi⟩ : ℤ))
    24 0) 17 (a I ⟨i, hi⟩ : ℤ) with hloc5
  have R5 : Regs I i hi loc5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [hloc5, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, h13] <;> rfl
  have hp1 := I.p_pos ⟨i, hi⟩
  have hs_le : s ≤ dmax I + 1 := by omega
  refine ends_seqB (s * (5 + 1 + bT m B') + 5 + 1)
    (t_loop E ⟨hpa, hcb⟩ loc5 R5 K0 EB hcap s ⟨loc5, μ⟩ ⟨a I ⟨i, hi⟩, [], by omega, le_rfl, had,
      keep_refl _ _, by simp [hloc5], by simp [hloc5], fun _ _ => rfl,
      fun q hq => absurd hq (by simp), fun e he => absurd he (by simp), by simp,
      fun x _ r h1 h2 => absurd h2 (by omega),
      ⟨by simp [hloc5, h12], fun _ _ _ => rfl, by simpa using hrec,
        fun q hq => absurd hq (by simp)⟩⟩) ?_
    (by have := cost_bound m s B' 0 hB1 (Nat.zero_le _)
        simp only [jobField, Expr.cost] at this ⊢; omega)
  rintro ⟨loc6, μ6⟩ ⟨t, buf, hn0, hat, htd1, K6, l17, l24, hF6, hB6, hS6, hlen6, hC6, hBL6⟩
  dsimp only at *
  have ht : t = I.d ⟨i, hi⟩ + 1 := by omega
  have hts : t - a I ⟨i, hi⟩ = s := by omega
  rw [hts, ← hB'] at hlen6
  have hL : buf.length ≤ m * tableSize I := by
    rw [← hBN]
    calc buf.length ≤ m * s * B' := hlen6
      _ ≤ m * (dmax I + 1) * B' := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs_le)
      _ = m * ((dmax I + 1) * B') := by ring
  have hcb2 := cost_bound m s B' buf.length hB1 hlen6
  refine ends_setN 0 (by simp) (by simp [a0]) (by simp only [jobField, Expr.cost] at hcb2 ⊢; omega) ?_
  set loc7 := Function.update loc6 25 0 with hloc7
  have K7 : Keep S17 loc5 loc7 := keep_upd K6 25 (by unfold S17; omega) _
  have R7 : Regs I i hi loc7 := regs_keep R5 (by intro y hy; exact hy) K7
  have h24' : loc7 24 = (buf.length : ℤ) := by simp [hloc7, l24]
  have hT0 : TabF I (Tl I i (buf.take 0)) μ6 := by
    intro x hx
    have hxN := loadIndex_lt I x hx
    have h0 := hF6 (tableBase I + 3 * loadIndex I x) (Or.inr ⟨by omega, by omega⟩)
    have h1 := hF6 (tableBase I + 3 * loadIndex I x + 1) (Or.inr ⟨by omega, by omega⟩)
    have := htab x hx
    simp only [List.take_zero, Tl, List.foldl_nil]
    rw [h0, h1]; exact this
  refine ends_seqB (buf.length * (3 + 1 + 100) + 3 + 1)
    (defer_loop E buf μ6 hB6 hS6 hL loc7 R7 h24' (K0 + buf.length) hBL6.2.2.2
      (buf.length - 0) ⟨loc7, μ6⟩
      ⟨0, rfl, Nat.zero_le _, by simp [hloc7], keep_refl _ _, fun _ _ => rfl, hT0,
        tabP_lift htp (by omega) (by omega)
          (fun a h1 h2 => hF6 a (Or.inr ⟨h1, by omega⟩)) (fun a h1 h2 => hBL6.2.1 a h1 h2)⟩) ?_
    (by simp only [jobField, Expr.cost] at hcb2 ⊢; omega)
  rintro ⟨loc8, μ8⟩ ⟨q, hq0, hqL, l25, K8, hF8, hT8, hTP8⟩
  dsimp only at *
  have hq : q = buf.length := by omega
  rw [hq, List.take_length] at hT8
  have K8' : Keep S17 loc5 loc8 :=
    keep_trans K7 (keep_mono K8 (by intro y hy; unfold SD at hy; unfold S17; omega))
  have R8 : Regs I i hi loc8 := regs_keep R5 (by intro y hy; exact hy) K8'
  have wi1 : |(i : ℤ) + 1| ≤ lim.word := E.wordZ (n := i + 1) (by push_cast; ring) (by omega)
  refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [R8.r13]) (by simp [R8.r13, wi1, a5])
    (by simp only [jobField, Expr.cost] at hcb2 ⊢; omega) ?_
  refine ends_skip ?_
  have mem_low : ∀ a, a < Ub I → μ8 a = μ a := fun a ha =>
    (hF8 a (Or.inl (by omega))).trans (hF6 a (Or.inl ha))
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, ?_, ?_, ?_, ?_, ?_,
    K0 + buf.length, by omega, ?_, ?_, hTP8⟩
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r1
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r2
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r3
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r4
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r5
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r6
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r7
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r8
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r9
  · simp only; rw [Function.update_of_ne (by omega)]; exact R8.r10
  · intro addr haddr; simp only; rw [mem_low addr (by omega)]; exact hin addr haddr
  · intro j; simp only; rw [mem_low _ (by have := j.isLt; omega)]; exact hA j
  · intro r hr; simp only; rw [mem_low _ (by omega)]; exact hQ r hr
  · intro x hx
    have := hT8 x hx
    rw [Tl_eq I i hi buf hS6 hcb (by intro x hx r h1 h2; exact hC6 x hx r h1 (by omega)) x hx] at this
    exact this
  · intro addr haddr; simp only; rw [mem_low addr (by omega)]
  · simp only
    rw [Function.update_of_ne (by omega), K8 12 (by unfold SD; omega)]
    simp only [hloc7]; rw [Function.update_of_ne (by omega)]
    exact hBL6.1
  · intro k hk
    obtain ⟨b, x, w, hp⟩ := hBL6.2.2.1 k hk
    exact ⟨b, x, w, pw_transport hp (K0 + buf.length) (Or.inr ⟨by omega, by omega⟩)
      (fun a h1 _ => hF8 a (Or.inr (by omega)))⟩

end LawlerCompress.LM35R

end -- Solutions.WIP_LM35B_RRound

section -- Solutions.WIP_LM35B_S_Scan
set_option autoImplicit false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S

set_option maxHeartbeats 1000000 in
lemma scan_loop_bl {m : ℕ} (I : Instance m) (lim : Limits) (P : Program) (d : ℕ)
    (hw : (recordStart I : ℤ) ≤ lim.word) (hsp : recordStart I ≤ lim.space) (μ : ℕ → ℤ)
    (htab : ∀ x ∈ loads I,
      match algTable I I.n x with
      | ⊥ => μ (tableBase I + 3 * loadIndex I x) = 0
      | (w : ℕ) => μ (tableBase I + 3 * loadIndex I x) = 1 ∧
          μ (tableBase I + 3 * loadIndex I x + 1) = w) :
    ∀ r σ, ScanInv I μ r σ → Ends lim P d
      (.while (v 25 <' v 9) (statements [
            .ite (M (v 8 +' k 3 *' v 25) =' k 1)
              (.ite (v 0 <' M (v 8 +' k 3 *' v 25 +' k 1))
                (statements [.set 0 (M (v 8 +' k 3 *' v 25 +' k 1)),
                  .set 29 (M (v 8 +' k 3 *' v 25 +' k 2))]) .skip) .skip,
            increment 25]))
      σ (r * (3 + 1 + 50) + 3 + 1)
      (fun τ => τ.loc 3 = (header I : ℤ) ∧ τ.loc 0 = (algValue I : ℤ) ∧ τ.mem = μ) := by
  have hRS : tableBase I + 3 * tableSize I ≤ recordStart I := by unfold recordStart; omega
  apply ends_while (ScanInv I μ) 50
  rintro r ⟨loc, μ'⟩ ⟨i, rfl, hi, hμ, l3, l8, l9, l25, V, l0, hV⟩
  dsimp only at *
  subst hμ
  refine ⟨by simp, ?_, ?_⟩
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, l9] at hc
    have hi' : i < tableSize I := by exact_mod_cast hc
    refine ⟨by omega, ?_⟩
    obtain ⟨x, hx, hxi⟩ := loadIndex_surj I i hi'
    have hG := G_succ I i x hx hxi
    have htx := htab x hx
    rw [hxi] at htx
    have e0 : ((tableBase I : ℤ) + 3 * (i : ℤ)).toNat = tableBase I + 3 * i := by omega
    have e1 : ((tableBase I : ℤ) + 3 * (i : ℤ) + 1).toNat = tableBase I + 3 * i + 1 := by omega
    have e2 : ((tableBase I : ℤ) + 3 * (i : ℤ) + 2).toNat = tableBase I + 3 * i + 2 := by omega
    simp only [statements_cons, statements_nil, increment]
    refine ends_seqB 38 (R := fun τ => τ.mem = μ' ∧ τ.loc 3 = (header I : ℤ) ∧
        τ.loc 8 = (tableBase I : ℤ) ∧ τ.loc 9 = (tableSize I : ℤ) ∧ τ.loc 25 = (i : ℤ) ∧
        ∃ V : ℕ, τ.loc 0 = (V : ℤ) ∧ (V : WithBot ℕ) = max 0 (G I (i + 1))) ?_ ?_ (by omega)
    · refine ends_iteB ?_ (by simp) ?_ ?_
      · simp [l8, l25, abs_le, Limits.Addr]; omega
      · intro hc1
        simp only [Cond.Holds, Expr.val, l8, l25, Op.eval] at hc1
        simp only [Nat.cast_ofNat, e0] at hc1
        cases hA : algTable I I.n x with
        | bot =>
          rw [hA] at htx; simp only at htx; rw [htx] at hc1; simp at hc1
        | coe w =>
          rw [hA] at htx; simp only at htx
          obtain ⟨hf, hw1⟩ := htx
          refine ends_iteB ?_ (by simp) ?_ ?_
          · simp [l8, l25, abs_le, Limits.Addr]; omega
          · intro hc2
            simp only [Cond.Holds, Expr.val, l8, l25, Op.eval, l0] at hc2
            simp only [Nat.cast_ofNat, Nat.cast_one, e1] at hc2; rw [hw1] at hc2
            refine ends_setB ?_ (by simp) ?_
            · simp [l8, l25, abs_le, Limits.Addr]; omega
            refine ends_setB ?_ (by simp) ?_
            · simp [l8, l25, abs_le, Limits.Addr]; omega
            refine ends_skip ⟨rfl, ?_, ?_, ?_, ?_, w, ?_, ?_⟩
            · simp [l3]
            · simp [l8]
            · simp [l9]
            · simp [l25]
            · simp [l8, l25, e1, hw1]
            · rw [hG, hA, ← max_assoc, ← hV]
              have : V ≤ w := by exact_mod_cast hc2.le
              exact (max_eq_right (by exact_mod_cast this)).symm
          · intro hc2
            simp only [Cond.Holds, Expr.val, l8, l25, Op.eval, l0] at hc2
            simp only [Nat.cast_ofNat, Nat.cast_one, e1] at hc2; rw [hw1] at hc2
            refine ends_skip ⟨rfl, l3, l8, l9, l25, V, l0, ?_⟩
            rw [hG, hA, ← max_assoc, ← hV]
            have : w ≤ V := by exact_mod_cast not_lt.1 hc2
            exact (max_eq_left (WithBot.coe_le_coe.2 this)).symm
      · intro hc1
        refine ends_skip ⟨rfl, l3, l8, l9, l25, V, l0, ?_⟩
        simp only [Cond.Holds, Expr.val, l8, l25, Op.eval] at hc1
        simp only [Nat.cast_ofNat, e0] at hc1
        cases hA : algTable I I.n x with
        | bot => rw [hG, hA, hV]; simp
        | coe w =>
          rw [hA] at htx; simp only at htx
          exact absurd (by rw [htx.1]; rfl) hc1
    · rintro ⟨loc', μ''⟩ ⟨hμ', k3, k8, k9, k25, V', k0, hV'⟩
      dsimp only at *
      subst hμ'
      refine ends_setB ?_ (by simp) ?_
      · simp [k25, abs_le]; omega
      refine ends_skip ⟨i + 1, by omega, by omega, rfl, ?_, ?_, ?_, ?_, V', ?_, hV'⟩
      · simp [k3]
      · simp [k8]
      · simp [k9]
      · simp [k25]
      · simp [k0]
  · intro hc
    simp only [Cond.Holds, Expr.val, l25, l9] at hc
    have hi' : i = tableSize I := by
      have : ¬ (i < tableSize I) := fun h => hc (by exact_mod_cast h)
      omega
    subst hi'
    exact ⟨l3, by rw [l0, G_final I V hV], rfl⟩

set_option maxHeartbeats 1000000 in
theorem scan_bl :
    ∀ m : ℕ, 1 ≤ m → ∃ C c₀ : ℕ, 0 < C ∧ ∀ c : ℕ, c₀ ≤ c →
    ∀ I : Instance m, 1 ≤ I.n → EDD I → ∀ S : ℕ, recordStart I ≤ S → S ≤ wordBase I ^ c →
    ∀ σ : Light.State,
      σ.loc 3 = (header I : ℤ) → σ.loc 8 = (tableBase I : ℤ) →
      σ.loc 9 = (tableSize I : ℤ) →
      (∀ x ∈ loads I,
        match algTable I I.n x with
        | ⊥ => σ.mem (tableBase I + 3 * loadIndex I x) = 0
        | (w : ℕ) => σ.mem (tableBase I + 3 * loadIndex I x) = 1 ∧
            σ.mem (tableBase I + 3 * loadIndex I x + 1) = w) →
      Light.Ends (limits I c S 2) algorithm2BacklinkProgram 1
        (statements [
          .store (v 3 +' k 5) (v 12),
          .set 0 (k 0), .set 25 (k 0), .set 29 (k 0),
          .while (v 25 <' v 9) (statements [
            .ite (M (v 8 +' k 3 *' v 25) =' k 1)
              (.ite (v 0 <' M (v 8 +' k 3 *' v 25 +' k 1))
                (statements [.set 0 (M (v 8 +' k 3 *' v 25 +' k 1)),
                  .set 29 (M (v 8 +' k 3 *' v 25 +' k 2))]) .skip) .skip,
            increment 25]),
          .store (v 3 +' k 6) (v 29)])
        σ (C * tableSize I) (fun τ => τ.loc 0 = (algValue I : ℤ) ∧
          τ.mem (header I + 5) = σ.loc 12 ∧
          ∀ addr, addr ≠ header I + 5 → addr ≠ header I + 6 → τ.mem addr = σ.mem addr) := by
  intro m hm
  refine ⟨100, 1, by norm_num, ?_⟩
  intro c hc I hn _hedd S hS hSw σ h3 h8 h9 htab
  set lim := limits I c S 2 with hlim
  have hw : (recordStart I : ℤ) ≤ lim.word := by
    simp only [hlim, limits]; exact_mod_cast le_trans hS hSw
  have hsp : recordStart I ≤ lim.space := hS
  have hTS : 1 ≤ tableSize I := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hHB : header I + 7 ≤ tableBase I := by unfold tableBase; omega
  have hRS : tableBase I + 3 * tableSize I ≤ recordStart I := by unfold recordStart; omega
  obtain ⟨loc, μ⟩ := σ
  dsimp only at h3 h8 h9 htab
  simp only [statements_cons, statements_nil]
  refine ends_storeV ?_ ?_ ?_ (by simp; omega) ?_
  · simp [h3, abs_le]; omega
  · simp
  · simp [h3, Limits.Addr]; omega
  intro μ1 hμ1
  have hne : ∀ a, tableBase I ≤ a → μ1 a = μ a := by
    intro a ha; rw [hμ1]; apply Function.update_of_ne; simp [h3]; omega
  have htab1 : ∀ x ∈ loads I,
      match algTable I I.n x with
      | ⊥ => μ1 (tableBase I + 3 * loadIndex I x) = 0
      | (w : ℕ) => μ1 (tableBase I + 3 * loadIndex I x) = 1 ∧
          μ1 (tableBase I + 3 * loadIndex I x + 1) = w := by
    intro x hx
    have h := htab x hx
    have h0 := hne (tableBase I + 3 * loadIndex I x) (by omega)
    have h1 := hne (tableBase I + 3 * loadIndex I x + 1) (by omega)
    rcases hA : algTable I I.n x with _ | w <;> rw [hA] at h <;> simp only at h ⊢ <;>
      simp only [h0, h1] <;> exact h
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc1 hloc1
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc2 hloc2
  refine ends_setV (by simp; omega) (by simp; omega) ?_
  intro loc3 hloc3
  refine ends_seqB (tableSize I * (3 + 1 + 50) + 3 + 1)
    (scan_loop_bl I lim algorithm2BacklinkProgram 1 hw hsp μ1 htab1 (tableSize I - 0) ⟨loc3, μ1⟩
      ⟨0, rfl, Nat.zero_le _, rfl, ?_, ?_, ?_, ?_, 0, ?_, ?_⟩) ?_ (by simp; omega)
  · simp [hloc3, hloc2, hloc1, h3]
  · simp [hloc3, hloc2, hloc1, h8]
  · simp [hloc3, hloc2, hloc1, h9]
  · simp [hloc3, hloc2, hloc1]
  · simp [hloc3, hloc2, hloc1]
  · simp [G]
  rintro ⟨loc4, μ4⟩ ⟨k3, k0, k4⟩
  dsimp only at k3 k0 k4
  subst k4
  refine ends_storeV ?_ (by simp) ?_ (by simp; omega) ?_
  · simp [k3, abs_le]; omega
  · simp [k3, Limits.Addr]; omega
  intro μ5 hμ5
  refine ends_skip ⟨k0, ?_, ?_⟩
  · show μ5 (header I + 5) = loc 12
    have e6 : ((header I : ℤ) + 6).toNat = header I + 6 := by omega
    have e5 : ((header I : ℤ) + 5).toNat = header I + 5 := by omega
    rw [hμ5, Function.update_of_ne (by simp [k3, e6]), hμ1]; simp [h3, e5]
  · intro addr h5 h6
    show μ5 addr = μ addr
    rw [hμ5, Function.update_of_ne (by simp [k3]; omega), hμ1, Function.update_of_ne (by simp [h3]; omega)]

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_S_Scan

section -- Solutions.WIP_LM35_existence
/-!
# Existence clause of `lemma_3_5`

`exists_schedule`: for every instance (EDD not needed) on `m ≥ 1` machines there is a
complete schedule whose on-time weight is at least `algValue I`.  Proof: soundness of the
dynamic program `algTable` (every finite entry is realised by a partial schedule whose
jobs all finish at canonical, hence on-time, completion times), then append all
unscheduled jobs to machine 0.
-/

set_option autoImplicit false

namespace LawlerCompress.LM35
open LawlerCompress.TardyJobs

lemma takeWhile_ne_append {α : Type*} [DecidableEq α] {j : α} :
    ∀ {l : List α}, j ∈ l → ∀ L : List α,
      (l ++ L).takeWhile (· ≠ j) = l.takeWhile (· ≠ j)
  | [], h, _ => by simp at h
  | a :: l, h, L => by
    by_cases ha : a = j
    · subst ha
      rw [List.cons_append, List.takeWhile_cons_of_neg (by simp),
        List.takeWhile_cons_of_neg (by simp)]
    · have hl : j ∈ l := by
        rcases List.mem_cons.1 h with h | h
        · exact absurd h.symm ha
        · exact h
      rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using ha),
        List.takeWhile_cons_of_pos (by simpa using ha), takeWhile_ne_append hl L]

lemma takeWhile_ne_new {α : Type*} [DecidableEq α] {j : α} :
    ∀ {l : List α}, j ∉ l → ∀ L : List α, (l ++ j :: L).takeWhile (· ≠ j) = l
  | [], _, L => by rw [List.nil_append, List.takeWhile_cons_of_neg (by simp)]
  | a :: l, h, L => by
    have ha : a ≠ j := fun e => h (e ▸ List.mem_cons_self)
    have hl : j ∉ l := fun e => h (List.mem_cons_of_mem _ e)
    rw [List.cons_append, List.takeWhile_cons_of_pos (by simpa using ha),
      takeWhile_ne_new hl L]

variable {m : ℕ} {I : Instance m}

lemma completion_append (τ : JobLists I) (L : Fin m → List (Fin I.n)) (j : Fin I.n)
    (hL : ∀ r, j ∉ L r) :
    completion I (fun r => τ r ++ L r) j = completion I τ j := by
  unfold completion
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hj : j ∈ τ r
  · rw [if_pos (List.mem_append_left _ hj), if_pos hj, takeWhile_ne_append hj]
  · rw [if_neg hj, if_neg]
    simp [hj, hL r]

lemma completion_new (τ : JobLists I) (r0 : Fin m) (k : Fin I.n) (hk : ∀ r, k ∉ τ r) :
    completion I (fun r => τ r ++ (if r = r0 then [k] else [])) k =
      ((τ r0).map I.p).sum + I.p k := by
  unfold completion
  rw [Finset.sum_eq_single r0]
  · simp only [if_true]
    rw [if_pos (List.mem_append_right _ (List.mem_singleton_self k)), takeWhile_ne_new (hk r0)]
  · intro r _ hr
    simp [hr, hk r]
  · simp

/-- The invariant realised by a finite table entry. -/
def Realises (I : Instance m) (k : ℕ) (x : Fin m → ℕ) (w : ℕ) (τ : JobLists I) : Prop :=
  (∀ r, ((τ r).map I.p).sum = x r) ∧
  (∀ j, ∑ r, (τ r).count j = if (∃ r, j ∈ τ r) then 1 else 0) ∧
  (∀ r, ∀ j ∈ τ r, j.val < k) ∧
  (∀ j, (∃ r, j ∈ τ r) → completion I τ j ≤ I.d j) ∧
  w = ∑ j, if (∃ r, j ∈ τ r) then I.w j else 0

lemma le_d_of_cbar {j : Fin I.n} {t : ℕ} (h : t ∈ cbar I j) : t ≤ I.d j := by
  unfold cbar at h; rw [Finset.mem_filter] at h
  obtain ⟨-, h⟩ := h
  unfold tbar at h; rw [Finset.mem_filter] at h
  unfold eligible at h; rw [Finset.mem_filter] at h
  exact h.1.2.2

lemma realise_step (k : ℕ) (x : Fin m → ℕ) (w : ℕ) (τ : JobLists I)
    (hR : Realises I k x w τ) (j : Fin I.n) (hjk : j.val = k) (r0 : Fin m)
    (hcb : x r0 + I.p j ∈ cbar I j) :
    Realises I (k + 1) (Function.update x r0 (x r0 + I.p j)) (w + I.w j)
      (fun r => τ r ++ (if r = r0 then [j] else [])) := by
  obtain ⟨hload, hcount, hidx, hon, hw⟩ := hR
  have hjnot : ∀ r, j ∉ τ r := fun r h => by have := hidx r j h; omega
  have hmem : ∀ i, (∃ r, i ∈ τ r ++ (if r = r0 then [j] else [])) ↔ (∃ r, i ∈ τ r) ∨ i = j := by
    intro i
    constructor
    · rintro ⟨r, hr⟩
      rcases List.mem_append.1 hr with h | h
      · exact Or.inl ⟨r, h⟩
      · split_ifs at h <;> simp_all
    · rintro (⟨r, h⟩ | rfl)
      · exact ⟨r, List.mem_append_left _ h⟩
      · exact ⟨r0, by simp⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r
    by_cases hr : r = r0
    · subst hr; simp [hload]
    · simp [hr, hload]
  · intro i
    rw [if_congr (hmem i) rfl rfl]
    simp only [List.count_append]
    rw [Finset.sum_add_distrib, hcount i, Finset.sum_eq_single r0 (by
      intro r _ hr; simp [hr]) (by simp)]
    by_cases hij : i = j
    · subst hij
      have : ¬ ∃ r, i ∈ τ r := fun ⟨r, h⟩ => hjnot r h
      simp [this]
    · have : List.count i [j] = 0 := by simp [List.count_cons, Ne.symm hij]
      simp [hij, this]
  · intro r i hi
    rcases List.mem_append.1 hi with h | h
    · have := hidx r i h; omega
    · split_ifs at h <;> simp_all
  · intro i hi
    rcases (hmem i).1 hi with ⟨r, h⟩ | rfl
    · have hL : ∀ r, i ∉ (if r = r0 then [j] else []) := by
        intro r' h'
        split_ifs at h' <;> simp at h'
        exact hjnot r (h' ▸ h)
      rw [completion_append τ _ i hL]
      exact hon i ⟨r, h⟩
    · rw [completion_new τ r0 i hjnot, hload]
      exact le_d_of_cbar hcb
  · rw [hw, ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    have h1 : ¬ ∃ r, j ∈ τ r := fun ⟨r, h⟩ => hjnot r h
    rw [if_neg h1, if_pos ((hmem j).2 (Or.inr rfl))]
    rw [add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [if_congr (hmem i) rfl rfl]
    simp [hij]

lemma realise (hm : 1 ≤ m) : ∀ (k : ℕ) (x : Fin m → ℕ) (w : ℕ),
    algTable I k x = (w : WithBot ℕ) → ∃ τ : JobLists I, Realises I k x w τ
  | 0, x, w, h => by
    simp only [algTable] at h
    split_ifs at h with hx
    · subst hx
      have hw : w = 0 := by exact_mod_cast h.symm
      subst hw
      refine ⟨fun _ => [], ?_, ?_, ?_, ?_, ?_⟩ <;> simp
    · simp at h
  | k + 1, x, w, h => by
    simp only [algTable] at h
    split_ifs at h with hx
    · split at h
      · obtain ⟨τ, hR⟩ := realise hm k x w h
        exact ⟨τ, hR.1, hR.2.1, fun r j hj => by have := hR.2.2.1 r j hj; omega, hR.2.2.2⟩
      · rename_i j hjk
        have hjv : j.val = k := by
          have h1 := List.getElem?_eq_some_iff.1 hjk
          obtain ⟨hlt, heq⟩ := h1
          rw [← heq]; simp
        rcases max_choice (algTable I k x) (Finset.univ.sup fun r : Fin m =>
            if I.p j ≤ x r ∧ x r ∈ cbar I j then
              algTable I k (Function.update x r (x r - I.p j)) + (I.w j : WithBot ℕ)
            else ⊥) with hmax | hmax
        · rw [hmax] at h
          obtain ⟨τ, hR⟩ := realise hm k x w h
          exact ⟨τ, hR.1, hR.2.1, fun r j hj => by have := hR.2.2.1 r j hj; omega, hR.2.2.2⟩
        · rw [hmax] at h
          have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
          obtain ⟨r0, -, hr0⟩ := Finset.exists_mem_eq_sup _ hne (fun r : Fin m =>
            if I.p j ≤ x r ∧ x r ∈ cbar I j then
              algTable I k (Function.update x r (x r - I.p j)) + (I.w j : WithBot ℕ)
            else ⊥)
          rw [hr0] at h
          split_ifs at h with hc
          · generalize hv : algTable I k (Function.update x r0 (x r0 - I.p j)) = v at h
            cases v with
            | bot => simp at h
            | coe w' =>
              have hw : w = w' + I.w j := by
                have : ((w' + I.w j : ℕ) : WithBot ℕ) = (w : WithBot ℕ) := by
                  rw [← h]; push_cast; rfl
                exact_mod_cast this.symm
              obtain ⟨τ, hR⟩ := realise hm k _ w' hv
              have hcb : (Function.update x r0 (x r0 - I.p j)) r0 + I.p j ∈ cbar I j := by
                simp only [Function.update_self]
                rw [Nat.sub_add_cancel hc.1]; exact hc.2
              have := realise_step k _ w' τ hR j hjv r0 hcb
              have hx' : Function.update (Function.update x r0 (x r0 - I.p j)) r0
                  ((Function.update x r0 (x r0 - I.p j)) r0 + I.p j) = x := by
                funext r
                by_cases hr : r = r0
                · subst hr; simp [Nat.sub_add_cancel hc.1]
                · simp [hr]
              rw [hx', ← hw] at this
              exact ⟨_, this⟩
          · simp at h
    · simp at h

theorem exists_schedule (hm : 1 ≤ m) (I : Instance m) :
    ∃ τ : JobLists I, Schedule I τ ∧ algValue I ≤ onTimeWeight I τ := by
  have hne : (loads I).Nonempty := ⟨0, zero_mem_loads I⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup _ hne (algTable I I.n)
  have h : algTable I I.n x = (algValue I : WithBot ℕ) := by
    rw [← hx]; exact algMaximum_eq_value I
  obtain ⟨τ, -, hcount, -, hon, hw⟩ := realise hm I.n x _ h
  let rest : List (Fin I.n) := (List.finRange I.n).filter (fun j => ¬ ∃ r, j ∈ τ r)
  let r0 : Fin m := ⟨0, hm⟩
  let L : Fin m → List (Fin I.n) := fun r => if r = r0 then rest else []
  refine ⟨fun r => τ r ++ L r, ?_, ?_⟩
  · intro j
    simp only [List.count_append]
    rw [Finset.sum_add_distrib, hcount j, Finset.sum_eq_single r0 (by
      intro r _ hr; simp [L, hr]) (by simp)]
    by_cases hj : ∃ r, j ∈ τ r
    · have : List.count j rest = 0 := List.count_eq_zero.2 (by simp [rest, hj])
      simp [L, hj, this]
    · have : List.count j rest = 1 :=
        List.count_eq_one_of_mem ((List.nodup_finRange _).filter _)
          (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true hj⟩)
      simp [L, hj, this]
  · rw [hw]
    unfold onTimeWeight
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      have hL : ∀ r, j ∉ L r := by
        intro r hr
        simp only [L] at hr
        split_ifs at hr
        · exact (decide_eq_true_iff.1 (List.mem_filter.1 hr).2) h1
        · simp at hr
      rw [completion_append τ L j hL]
      exact hon j h1
    · exact Nat.zero_le _
    · exact le_rfl

end LawlerCompress.LM35

end -- Solutions.WIP_LM35_existence

section -- Solutions.WIP_LM35B_X1
/-!
Combinatorial facts for the extraction phase of `lemma_3_5`.
-/

set_option autoImplicit false

namespace LawlerCompress.LM35B
open LawlerCompress.TardyJobs LawlerCompress.LM35

variable {m : ℕ} {I : Instance m}

lemma realises_mono {k k' : ℕ} {x : Fin m → ℕ} {w : ℕ} {τ : JobLists I}
    (h : Realises I k x w τ) (hk : k ≤ k') : Realises I k' x w τ :=
  ⟨h.1, h.2.1, fun r j hj => by have := h.2.2.1 r j hj; omega, h.2.2.2⟩

lemma realises_nil (b : ℕ) : Realises I b 0 0 (fun _ => []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Total length of a family of lists. -/
def lenJ (τ : JobLists I) : ℕ := ∑ r, (τ r).length

lemma lenJ_step (τ : JobLists I) (r0 : Fin m) (j : Fin I.n) :
    lenJ (fun r => τ r ++ (if r = r0 then [j] else [])) = lenJ τ + 1 := by
  unfold lenJ
  simp only [List.length_append]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single r0 (by intro r _ hr; simp [hr]) (by simp)]
  simp

lemma pairwise_step (τ : JobLists I) (r0 : Fin m) (j : Fin I.n)
    (hs : ∀ r, (τ r).Pairwise (· < ·)) (hlt : ∀ r, ∀ i ∈ τ r, i < j) :
    ∀ r, ((fun r => τ r ++ (if r = r0 then [j] else [])) r).Pairwise (· < ·) := by
  intro r
  simp only
  rw [List.pairwise_append]
  refine ⟨hs r, ?_, ?_⟩
  · split_ifs <;> simp
  · intro a ha b hb
    split_ifs at hb <;> simp at hb
    subst hb; exact hlt r a ha

lemma mem_unique {k : ℕ} {x : Fin m → ℕ} {w : ℕ} {τ : JobLists I}
    (h : Realises I k x w τ) (j : Fin I.n) (r r' : Fin m) (h1 : j ∈ τ r) (h2 : j ∈ τ r') :
    r = r' := by
  by_contra hne
  have hc := h.2.1 j
  rw [if_pos ⟨r, h1⟩] at hc
  have e1 : 1 ≤ (τ r).count j := List.count_pos_iff.2 h1
  have e2 : 1 ≤ (τ r').count j := List.count_pos_iff.2 h2
  have : (τ r).count j + (τ r').count j ≤ ∑ q, (τ q).count j := by
    rw [← Finset.sum_pair (f := fun q => (τ q).count j) hne]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  omega

/-- Position of an element in a strictly sorted list. -/
lemma pos_sorted {n : ℕ} (l : List (Fin n)) (hs : l.Pairwise (· < ·)) (q : ℕ)
    (hq : q < l.length) :
    q = (Finset.univ.filter (fun j' : Fin n => j'.val < (l[q]).val ∧ j' ∈ l)).card := by
  have hnd : l.Nodup := hs.imp (fun h => ne_of_lt h)
  have hset : Finset.univ.filter (fun j' : Fin n => j'.val < (l[q]).val ∧ j' ∈ l) =
      (l.take q).toFinset := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · rintro ⟨hlt, hm⟩
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hm
      have hpq : p < q := by
        by_contra hc
        rcases Nat.lt_or_ge q p with h | h
        · have := List.pairwise_iff_getElem.1 hs q p hq hp h
          exact absurd (Fin.lt_def.1 this) (by omega)
        · have : p = q := by omega
          subst this; omega
      rw [List.mem_iff_getElem]
      exact ⟨p, by simp; omega, by simp⟩
    · intro hm
      rw [List.mem_iff_getElem] at hm
      obtain ⟨p, hp, rfl⟩ := hm
      simp only [List.length_take] at hp
      have hpq : p < q := by omega
      refine ⟨?_, ?_⟩
      · simp only [List.getElem_take]
        exact Fin.lt_def.1 (List.pairwise_iff_getElem.1 hs p q (by omega) hq hpq)
      · simp only [List.getElem_take]; exact List.getElem_mem _
  rw [hset, List.toFinset_card_of_nodup (hnd.sublist (List.take_sublist _ _))]
  simp; omega

lemma card_all {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup) :
    (Finset.univ.filter (fun j' : Fin n => j'.val < n ∧ j' ∈ l)).card = l.length := by
  have : Finset.univ.filter (fun j' : Fin n => j'.val < n ∧ j' ∈ l) = l.toFinset := by
    ext j'; simp [j'.isLt]
  rw [this, List.toFinset_card_of_nodup hnd]

lemma card_succ {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (i : ℕ) (hi : i < n) :
    (Finset.univ.filter (fun j' : Fin n => j'.val < i + 1 ∧ p j')).card =
      (Finset.univ.filter (fun j' : Fin n => j'.val < i ∧ p j')).card +
        (if p ⟨i, hi⟩ then 1 else 0) := by
  split_ifs with hp
  · have : Finset.univ.filter (fun j' : Fin n => j'.val < i + 1 ∧ p j') =
        insert ⟨i, hi⟩ (Finset.univ.filter (fun j' : Fin n => j'.val < i ∧ p j')) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h : j'.val = i
        · left; exact Fin.ext h
        · right; exact ⟨by omega, h2⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨by simp, hp⟩
        · exact ⟨by omega, h2⟩
    rw [this, Finset.card_insert_of_notMem (by simp)]
  · rw [add_zero]
    apply congrArg
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra h
      have : j' = ⟨i, hi⟩ := Fin.ext (by simp only; omega)
      subst this; exact hp h2
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

lemma card_le {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (i : ℕ) :
    (Finset.univ.filter (fun j' : Fin n => j'.val < i ∧ p j')).card ≤ n := by
  have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun j' : Fin n => j'.val < i ∧ p j')
  simpa using this

/-- Schedule and on-time weight of the completed extraction. -/
lemma schedule_of_realises (hm : 1 ≤ m) {x : Fin m → ℕ} {w : ℕ} {τ0 : JobLists I}
    (hR : Realises I I.n x w τ0) :
    let rest : List (Fin I.n) := (List.finRange I.n).filter (fun j => ¬ ∃ r, j ∈ τ0 r)
    let τ : JobLists I := fun r => τ0 r ++ (if r = (⟨0, hm⟩ : Fin m) then rest else [])
    Schedule I τ ∧ w ≤ onTimeWeight I τ := by
  intro rest τ
  obtain ⟨-, hcount, -, hon, hw⟩ := hR
  let r0 : Fin m := ⟨0, hm⟩
  let L : Fin m → List (Fin I.n) := fun r => if r = r0 then rest else []
  refine ⟨?_, ?_⟩
  · intro j
    show ∑ r, (τ0 r ++ L r).count j = 1
    simp only [List.count_append]
    rw [Finset.sum_add_distrib, hcount j, Finset.sum_eq_single r0 (by
      intro r _ hr; simp [L, hr]) (by simp)]
    by_cases hj : ∃ r, j ∈ τ0 r
    · have : List.count j rest = 0 := List.count_eq_zero.2 (by simp [rest, hj])
      simp [L, hj, this]
    · have : List.count j rest = 1 :=
        List.count_eq_one_of_mem ((List.nodup_finRange _).filter _)
          (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true hj⟩)
      simp [L, hj, this]
  · rw [hw]
    show _ ≤ onTimeWeight I (fun r => τ0 r ++ L r)
    unfold onTimeWeight
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso; apply h2
      have hL : ∀ r, j ∉ L r := by
        intro r hr
        simp only [L] at hr
        split_ifs at hr
        · exact (decide_eq_true_iff.1 (List.mem_filter.1 hr).2) h1
        · simp at hr
      rw [completion_append τ0 L j hL]
      exact hon j h1
    · exact Nat.zero_le _
    · exact le_rfl

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_X1

section -- Solutions.WIP_LM35B_X2
/-!
Loops of `extractionBody` (scan, marks, counters).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R

/-- Numeric facts of the extraction run; `out` is the output address. -/
structure XEnv {m : ℕ} (I : Instance m) (lim : Limits) (out : ℕ) : Prop where
  hm : 1 ≤ m
  hn : 1 ≤ I.n
  hout : recordStart I ≤ out
  hsp : out + 2 * I.n ≤ lim.space
  hw : (lim.space : ℤ) ≤ lim.word
  hc : (18 : ℤ) ≤ lim.word

/-- The fixed registers of the extraction. -/
structure XR {m : ℕ} (I : Instance m) (out : ℕ) (loc : ℕ → ℤ) : Prop where
  r1 : loc 1 = (m : ℤ)
  r2 : loc 2 = (I.n : ℤ)
  r3 : loc 3 = (header I : ℤ)
  r4 : loc 4 = ((header I + 16 : ℕ) : ℤ)
  r5 : loc 5 = (tableBase I : ℤ)
  r6 : loc 6 = (tableSize I : ℤ)
  r7 : loc 7 = (out : ℤ)
  r8 : loc 8 = ((header I + 16 + I.n : ℕ) : ℤ)
  r9 : loc 9 = ((header I + 18 + 5 * I.n : ℕ) : ℤ)

section
variable {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ}

lemma XR.keep {loc loc' : ℕ → ℤ} (R : XR I out loc) (h : ∀ y, y < 10 → loc' y = loc y) :
    XR I out loc' :=
  ⟨(h 1 (by norm_num)).trans R.r1, (h 2 (by norm_num)).trans R.r2,
    (h 3 (by norm_num)).trans R.r3, (h 4 (by norm_num)).trans R.r4,
    (h 5 (by norm_num)).trans R.r5, (h 6 (by norm_num)).trans R.r6,
    (h 7 (by norm_num)).trans R.r7, (h 8 (by norm_num)).trans R.r8,
    (h 9 (by norm_num)).trans R.r9⟩

lemma XEnv.lay (E : XEnv I lim out) :
    header I = 2 + 3 * I.n ∧ tableBase I = header I + 18 + 5 * I.n + 2 * m ∧
      tableBase I + 3 * tableSize I ≤ recordStart I ∧ 1 ≤ tableSize I := by
  refine ⟨rfl, rfl, by unfold recordStart; omega, Nat.one_le_pow _ _ (Nat.succ_pos _)⟩

lemma XEnv.wordN (E : XEnv I lim out) {z : ℕ} (hz : z ≤ lim.space) : |(z : ℤ)| ≤ lim.word := by
  rw [abs_of_nonneg (by positivity)]; exact le_trans (by exact_mod_cast hz) E.hw

lemma XEnv.wordZ (E : XEnv I lim out) {z : ℤ} {n : ℕ} (h : z = n) (hz : n ≤ lim.space) :
    |z| ≤ lim.word := by rw [h]; exact E.wordN hz

end

/-! ## Scan of the table -/

/-- The table specification as provided by `BacklinkReady`. -/
def TabSpec {m : ℕ} (I : Instance m) (σ₁ : State) (E : ℕ) : Prop :=
  ∀ x ∈ loads I,
    match algTable I I.n x with
    | ⊥ => σ₁.mem (tableBase I + 3 * loadIndex I x) = 0
    | (w : ℕ) => σ₁.mem (tableBase I + 3 * loadIndex I x) = 1 ∧
        σ₁.mem (tableBase I + 3 * loadIndex I x + 1) = w ∧
        ∃ ptr : ℕ, σ₁.mem (tableBase I + 3 * loadIndex I x + 2) = ptr ∧
          (ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < E) ∧
          PointerWitness I σ₁ ptr I.n x w

/-- Best entry so far. -/
def Best {m : ℕ} (I : Instance m) (σ₁ : State) (E i V ptr : ℕ) : Prop :=
  (ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < E) ∧ (∃ x, PointerWitness I σ₁ ptr I.n x V) ∧
    ∀ y ∈ loads I, loadIndex I y < i → ∀ w' : ℕ, algTable I I.n y = w' → w' ≤ V

def ScanI {m : ℕ} (I : Instance m) (σ₁ : State) (E out : ℕ) (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = tableSize I - i ∧ i ≤ tableSize I ∧ σ.mem = σ₁.mem ∧ XR I out σ.loc ∧
    σ.loc 10 = (i : ℤ) ∧ ∃ V ptr : ℕ, σ.loc 11 = V ∧ σ.loc 12 = ptr ∧ Best I σ₁ E i V ptr

set_option maxHeartbeats 1000000 in
theorem xscan_loop {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ} {P : Program} {d : ℕ}
    (EX : XEnv I lim out) (σ₁ : State) (E : ℕ) (hE : E ≤ out) (htab : TabSpec I σ₁ E) :
    ∀ r σ, ScanI I σ₁ E out r σ → Ends lim P d
      (.while (v 10 <' v 6) (statements [
        .ite (M (v 5 +' k 3 *' v 10) =' k 1)
          (.ite (v 11 <' M (v 5 +' k 3 *' v 10 +' k 1))
            (statements [.set 11 (M (v 5 +' k 3 *' v 10 +' k 1)),
              .set 12 (M (v 5 +' k 3 *' v 10 +' k 2))]) .skip) .skip,
        increment 10]))
      σ (r * (3 + 1 + 60) + 3 + 1)
      (fun τ => τ.mem = σ₁.mem ∧ XR I out τ.loc ∧ ∃ V ptr : ℕ, τ.loc 11 = V ∧ τ.loc 12 = ptr ∧
        Best I σ₁ E (tableSize I) V ptr) := by
  obtain ⟨hH, hTB, hRS, hN⟩ := EX.lay
  have hsp := EX.hsp
  have hout := EX.hout
  have hw := EX.hw
  have hc := EX.hc
  apply ends_while (ScanI I σ₁ E out) 60
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, hμ, R, l10, V, ptr, l11, l12, hB⟩
  dsimp only at *
  subst hμ
  refine ⟨by simp, ?_, ?_⟩
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R.r6] at hcnd
    have hi' : i < tableSize I := by exact_mod_cast hcnd
    refine ⟨by omega, ?_⟩
    obtain ⟨x, hx, hxi⟩ := loadIndex_surj I i hi'
    have htx := htab x hx
    rw [hxi] at htx
    have e0 : ((tableBase I : ℤ) + 3 * (i : ℤ)).toNat = tableBase I + 3 * i := by omega
    have e1 : ((tableBase I : ℤ) + 3 * (i : ℤ) + 1).toNat = tableBase I + 3 * i + 1 := by omega
    have e2 : ((tableBase I : ℤ) + 3 * (i : ℤ) + 2).toNat = tableBase I + 3 * i + 2 := by omega
    have w1 : |(3 : ℤ) * (i : ℤ)| ≤ lim.word := EX.wordZ (n := 3 * i) (by push_cast; ring) (by omega)
    have w2 : |(tableBase I : ℤ) + 3 * (i : ℤ)| ≤ lim.word :=
      EX.wordZ (n := tableBase I + 3 * i) (by push_cast; ring) (by omega)
    have w3 : |(tableBase I : ℤ) + 3 * (i : ℤ) + 1| ≤ lim.word :=
      EX.wordZ (n := tableBase I + 3 * i + 1) (by push_cast; ring) (by omega)
    have w4 : |(tableBase I : ℤ) + 3 * (i : ℤ) + 2| ≤ lim.word :=
      EX.wordZ (n := tableBase I + 3 * i + 2) (by push_cast; ring) (by omega)
    have w5 : |(i : ℤ) + 1| ≤ lim.word := EX.wordZ (n := i + 1) (by push_cast; ring) (by omega)
    simp only [statements_cons, statements_nil, increment]
    refine ends_seqB 50 (R := fun τ => τ.mem = σ₁.mem ∧ XR I out τ.loc ∧ τ.loc 10 = (i : ℤ) ∧
        ∃ V ptr : ℕ, τ.loc 11 = V ∧ τ.loc 12 = ptr ∧ Best I σ₁ E (i + 1) V ptr) ?_ ?_ (by omega)
    · refine ends_iteB ?_ (by simp) ?_ ?_
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, R.r5, l10, l11, Limits.Addr, Nat.cast_ofNat, Nat.cast_one, Function.update_apply, show (5 : ℕ) ≠ 11 by norm_num, show (10 : ℕ) ≠ 11 by norm_num, if_false]; constructorm* _ ∧ _ <;> first | trivial | assumption | omega | (push_cast; omega)
      · intro hc1
        simp only [Cond.Holds, Expr.val, R.r5, l10, Op.eval] at hc1
        simp only [Nat.cast_ofNat, e0] at hc1
        cases hA : algTable I I.n x with
        | bot =>
          rw [hA] at htx; simp only at htx; rw [htx] at hc1; simp at hc1
        | coe w =>
          rw [hA] at htx; simp only at htx
          obtain ⟨hf, hw1, p', hp', hpr, hpw⟩ := htx
          refine ends_iteB ?_ (by simp) ?_ ?_
          · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, R.r5, l10, l11, Limits.Addr, Nat.cast_ofNat, Nat.cast_one, Function.update_apply, show (5 : ℕ) ≠ 11 by norm_num, show (10 : ℕ) ≠ 11 by norm_num, if_false]; constructorm* _ ∧ _ <;> first | trivial | assumption | omega | (push_cast; omega)
          · intro hc2
            simp only [Cond.Holds, Expr.val, R.r5, l10, Op.eval, l11] at hc2
            simp only [Nat.cast_ofNat, Nat.cast_one, e1] at hc2; rw [hw1] at hc2
            refine ends_setN (w : ℤ) (by simp [R.r5, l10, e1, hw1]) ?_ (by simp) ?_
            · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, R.r5, l10, l11, Limits.Addr, Nat.cast_ofNat, Nat.cast_one, Function.update_apply, show (5 : ℕ) ≠ 11 by norm_num, show (10 : ℕ) ≠ 11 by norm_num, if_false]; constructorm* _ ∧ _ <;> first | trivial | assumption | omega | (push_cast; omega)
            refine ends_setN (p' : ℤ) (by simp [R.r5, l10, e2, hp']) ?_ (by simp) ?_
            · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, R.r5, l10, l11, Limits.Addr, Nat.cast_ofNat, Nat.cast_one, Function.update_apply, show (5 : ℕ) ≠ 11 by norm_num, show (10 : ℕ) ≠ 11 by norm_num, if_false]; constructorm* _ ∧ _ <;> first | trivial | assumption | omega | (push_cast; omega)
            refine ends_skip ⟨rfl, R.keep (fun y hy => ?_), ?_, w, p', ?_, ?_, ?_⟩
            · simp [Function.update_apply, show y ≠ 11 by omega, show y ≠ 12 by omega]
            · simp [Function.update_apply, l10]
            · simp
            · simp
            · refine ⟨hpr, ⟨x, hpw⟩, ?_⟩
              intro y hy hyi w' hw'
              by_cases hyx : loadIndex I y = i
              · have := loadIndex_inj I y x hy hx (hyx.trans hxi.symm)
                subst this; rw [hA] at hw'
                have : w = w' := by
                  have h2 := congrArg (WithBot.unbotD 0) hw'; simpa using h2
                omega
              · have := hB.2.2 y hy (by omega) w' hw'
                have : (V : ℤ) < w := hc2
                omega
          · intro hc2
            simp only [Cond.Holds, Expr.val, R.r5, l10, Op.eval, l11] at hc2
            simp only [Nat.cast_ofNat, Nat.cast_one, e1] at hc2; rw [hw1] at hc2
            refine ends_skip ⟨rfl, R, l10, V, ptr, l11, l12, hB.1, hB.2.1, ?_⟩
            intro y hy hyi w' hw'
            by_cases hyx : loadIndex I y = i
            · have := loadIndex_inj I y x hy hx (hyx.trans hxi.symm)
              subst this; rw [hA] at hw'
              have : w = w' := by have h2 := congrArg (WithBot.unbotD 0) hw'; simpa using h2
              have : ¬ ((V : ℤ) < w) := hc2
              omega
            · exact hB.2.2 y hy (by omega) w' hw'
      · intro hc1
        simp only [Cond.Holds, Expr.val, R.r5, l10, Op.eval] at hc1
        simp only [Nat.cast_ofNat, e0] at hc1
        refine ends_skip ⟨rfl, R, l10, V, ptr, l11, l12, hB.1, hB.2.1, ?_⟩
        intro y hy hyi w' hw'
        by_cases hyx : loadIndex I y = i
        · have := loadIndex_inj I y x hy hx (hyx.trans hxi.symm)
          subst this; rw [hw'] at htx; simp only at htx
          exact absurd htx.1 hc1
        · exact hB.2.2 y hy (by omega) w' hw'
    · rintro ⟨loc', μ''⟩ ⟨hμ', R', k10, V', p', k11, k12, hB'⟩
      dsimp only at *
      subst hμ'
      refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [k10]) ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, k10, Nat.cast_one]; constructorm* _ ∧ _ <;> first | trivial | assumption | omega
      refine ends_skip ⟨i + 1, by omega, by omega, rfl, R'.keep (fun y hy => ?_), by simp,
        V', p', ?_, ?_, hB'⟩
      · simp [Function.update_apply, show y ≠ 10 by omega]
      · simp [k11]
      · simp [k12]
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R.r6] at hcnd
    have hi' : i = tableSize I := by
      have : ¬ (i < tableSize I) := fun h => hcnd (by exact_mod_cast h)
      omega
    subst hi'
    exact ⟨rfl, R, V, ptr, l11, l12, hB⟩

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_X2

section -- Solutions.WIP_LM35B_X3
/-!
Loops of `extractionBody` (marks, counters, following the backlinks).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35

lemma XEnv.absle {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ} (EX : XEnv I lim out)
    {z : ℤ} (h0 : -1 ≤ z) (h1 : z ≤ lim.space) : |z| ≤ lim.word := by
  have := EX.hw; have := EX.hc
  rw [abs_le]; constructor <;> omega

/-- Filling `cnt` cells starting at `base` with a constant (marks: −1, counters: 0). -/
def FillI (base cnt : ℕ) (val : ℤ) (loc0 μ : ℕ → ℤ) (r : ℕ) (σ : State) : Prop :=
  ∃ i, r = cnt - i ∧ i ≤ cnt ∧ σ.loc 10 = (i : ℤ) ∧ (∀ y, y ≠ 10 → σ.loc y = loc0 y) ∧
    (∀ a, a < base ∨ base + i ≤ a → σ.mem a = μ a) ∧ ∀ j < i, σ.mem (base + j) = val

set_option maxHeartbeats 1000000 in
theorem xmarks_loop {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ} {P : Program} {d : ℕ}
    (EX : XEnv I lim out) (loc0 μ : ℕ → ℤ) (R : XR I out loc0) :
    ∀ r σ, FillI (header I + 16 + I.n) I.n (-1) loc0 μ r σ → Ends lim P d
      (.while (v 10 <' v 2) (statements [.store (v 8 +' v 10) (k 0 -' k 1), increment 10]))
      σ (r * (3 + 1 + 20) + 3 + 1) (FillI (header I + 16 + I.n) I.n (-1) loc0 μ 0) := by
  obtain ⟨hH, hTB, hRS, hN⟩ := EX.lay
  have hsp := EX.hsp
  have hout := EX.hout
  have hw := EX.hw
  have hc := EX.hc
  apply ends_while (FillI (header I + 16 + I.n) I.n (-1) loc0 μ) 20
  rintro r ⟨loc, μ'⟩ ⟨i, rfl, hi, l10, hK, hF, hZ⟩
  dsimp only at *
  have R' : XR I out loc := R.keep (fun y hy => hK y (by omega))
  refine ⟨by simp, ?_, ?_⟩
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r2] at hcnd
    have hi' : i < I.n := by exact_mod_cast hcnd
    refine ⟨by omega, ?_⟩
    simp only [statements_cons, statements_nil, increment]
    refine ends_storeN (header I + 16 + I.n + i) (-1) (by simp [R'.r8, l10]) (by omega)
      (by simp) ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, R'.r8, l10, true_and, and_true]
      (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; omega) (by push_cast; omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      refine ⟨by omega, by omega, EX.absle (by omega) (by omega)⟩
    refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [l10]) ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l10, Nat.cast_one]
      refine ⟨trivial, by omega, EX.absle (by push_cast; omega) (by push_cast; omega)⟩
    refine ends_skip ⟨i + 1, by omega, by omega, by simp, ?_, ?_, ?_⟩
    · intro y hy; simp [Function.update_apply, hy, hK y hy]
    · intro a ha; simp only; rw [Function.update_of_ne (by omega)]; exact hF a (by omega)
    · intro j hj; simp only
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne (by omega)]; exact hZ j (by omega)
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r2] at hcnd
    have hi' : i = I.n := by
      have : ¬ (i < I.n) := fun h => hcnd (by exact_mod_cast h)
      omega
    exact ⟨i, by omega, hi, l10, hK, hF, hZ⟩

set_option maxHeartbeats 1000000 in
theorem xcnt_loop {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ} {P : Program} {d : ℕ}
    (EX : XEnv I lim out) (loc0 μ : ℕ → ℤ) (R : XR I out loc0) :
    ∀ r σ, FillI (header I + 18 + 5 * I.n) m 0 loc0 μ r σ → Ends lim P d
      (.while (v 10 <' v 1) (statements [.store (v 9 +' v 10) (k 0), increment 10]))
      σ (r * (3 + 1 + 20) + 3 + 1) (FillI (header I + 18 + 5 * I.n) m 0 loc0 μ 0) := by
  obtain ⟨hH, hTB, hRS, hN⟩ := EX.lay
  have hsp := EX.hsp
  have hout := EX.hout
  have hw := EX.hw
  have hc := EX.hc
  apply ends_while (FillI (header I + 18 + 5 * I.n) m 0 loc0 μ) 20
  rintro r ⟨loc, μ'⟩ ⟨i, rfl, hi, l10, hK, hF, hZ⟩
  dsimp only at *
  have R' : XR I out loc := R.keep (fun y hy => hK y (by omega))
  refine ⟨by simp, ?_, ?_⟩
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r1] at hcnd
    have hi' : i < m := by exact_mod_cast hcnd
    refine ⟨by omega, ?_⟩
    simp only [statements_cons, statements_nil, increment]
    refine ends_storeN (header I + 18 + 5 * I.n + i) 0 (by simp [R'.r9, l10]) (by omega)
      (by simp) ?_ ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, R'.r9, l10, true_and, and_true]
      (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; omega) (by push_cast; omega)
    · simp only [Expr.Safe, Expr.val, Op.eval, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
      omega
    refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [l10]) ?_ (by simp) ?_
    · simp only [Expr.Safe, Expr.val, Op.eval, l10, Nat.cast_one]
      refine ⟨trivial, by omega, EX.absle (by push_cast; omega) (by push_cast; omega)⟩
    refine ends_skip ⟨i + 1, by omega, by omega, by simp, ?_, ?_, ?_⟩
    · intro y hy; simp [Function.update_apply, hy, hK y hy]
    · intro a ha; simp only; rw [Function.update_of_ne (by omega)]; exact hF a (by omega)
    · intro j hj; simp only
      by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne (by omega)]; exact hZ j (by omega)
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r1] at hcnd
    have hi' : i = m := by
      have : ¬ (i < m) := fun h => hcnd (by exact_mod_cast h)
      omega
    exact ⟨i, by omega, hi, l10, hK, hF, hZ⟩

lemma ptr_step (rs ptr K : ℕ) (h1 : rs ≤ ptr) (h2 : (ptr - rs) % 3 = 0) (h3 : ptr < rs + 3 * K) :
    ptr + 2 < rs + 3 * K := by omega

/-- The follow loop's postcondition. -/
def FollowPost {m : ℕ} (I : Instance m) (τ0 : JobLists I) (loc μ : ℕ → ℤ) (σ : State) : Prop :=
  (∀ y, y ≠ 12 → σ.loc y = loc y) ∧
  (∀ a, a < header I + 16 + I.n ∨ header I + 16 + I.n + I.n ≤ a → σ.mem a = μ a) ∧
  (∀ j : Fin I.n, ∀ r : Fin m, j ∈ τ0 r → σ.mem (header I + 16 + I.n + j.val) = (r.val : ℤ)) ∧
  (∀ j : Fin I.n, (∀ r, j ∉ τ0 r) →
    σ.mem (header I + 16 + I.n + j.val) = μ (header I + 16 + I.n + j.val))

set_option maxHeartbeats 1000000 in
theorem xfollow {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ} {P : Program} {d : ℕ}
    (EX : XEnv I lim out) (σ₁ : State) (K : ℕ) (hK : recordStart I + 3 * K ≤ out)
    {ptr b : ℕ} {x : Fin m → ℕ} {w : ℕ} (h : PointerWitness I σ₁ ptr b x w) :
    (ptr = 0 ∨ recordStart I ≤ ptr ∧ ptr < recordStart I + 3 * K) → b ≤ I.n →
    ∃ τ0 : JobLists I, Realises I b x w τ0 ∧ (∀ r, (τ0 r).Pairwise (· < ·)) ∧ lenJ τ0 ≤ b ∧
      ∀ loc μ : ℕ → ℤ, XR I out loc → loc 12 = (ptr : ℤ) →
        (∀ a, recordStart I ≤ a → a < recordStart I + 3 * K → μ a = σ₁.mem a) →
        Ends lim P d
          (.while (k 0 <' v 12) (statements [
            .store (v 8 +' M (v 12)) (M (v 12 +' k 1)),
            .set 12 (M (v 12 +' k 2))]))
          ⟨loc, μ⟩ (lenJ τ0 * 40 + 4) (FollowPost I τ0 loc μ) := by
  obtain ⟨hH, hTB, hRS, hN⟩ := EX.lay
  have hsp := EX.hsp
  have hout := EX.hout
  have hw := EX.hw
  have hc := EX.hc
  have hrs0 : 0 < recordStart I := by unfold recordStart; omega
  induction h with
  | nil bound =>
    intro hp hb
    refine ⟨fun _ => [], realises_nil bound, fun _ => List.Pairwise.nil, by simp [lenJ], ?_⟩
    intro loc μ R l12 hμ
    refine ⟨⟨loc, μ⟩, _, Exec.whileFalse (by simp; omega) (by simp [l12]), by simp [lenJ], ?_⟩
    refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun j r hj => by simp at hj, fun _ _ => rfl⟩
  | @cons ptr prev bound w x j r hindex hptr hprev hjob0 hmachine0 hlink0 hpast hcan ih =>
    intro hp hb
    have hjob : σ₁.mem ptr = (j.val : ℤ) := hjob0
    have hmachine : σ₁.mem (ptr + 1) = (r.val : ℤ) := hmachine0
    have hlink : σ₁.mem (ptr + 2) = (prev : ℤ) := hlink0
    clear hjob0 hmachine0 hlink0
    have hprev' : prev = 0 ∨ recordStart I ≤ prev ∧ prev < recordStart I + 3 * K := by
      rcases hprev with h | h
      · exact Or.inl h
      · rcases hp with hp | hp
        · omega
        · exact Or.inr ⟨h.1, by omega⟩
    obtain ⟨τ, hR, hS, hL, hE⟩ := ih hprev' (by omega)
    have hlt : ∀ r', ∀ i ∈ τ r', i < j := fun r' i hi => Fin.lt_def.2 (hR.2.2.1 r' i hi)
    have hjnot : ∀ r', j ∉ τ r' := fun r' hj => by have := hlt r' j hj; omega
    refine ⟨fun r' => τ r' ++ (if r' = r then [j] else []),
      realises_mono (realise_step j.val x w τ hR j rfl r hcan) (by omega),
      pairwise_step τ r j hS hlt, by rw [lenJ_step]; omega, ?_⟩
    intro loc μ R l12 hμ
    have hpos : recordStart I ≤ ptr ∧ ptr + 2 < recordStart I + 3 * K := by
      have h1 := hptr.1
      have h2 : ptr < recordStart I + 3 * K := by
        rcases hp with hp | hp
        · exfalso; rw [hp] at h1; exact absurd h1 (by omega)
        · exact hp.2
      exact ⟨h1, ptr_step _ _ _ h1 hptr.2 h2⟩
    have hq0 : ptr < recordStart I + 3 * K := by linarith [hpos.2]
    have hq1 : ptr + 1 < recordStart I + 3 * K := by linarith [hpos.2]
    have hq1' : recordStart I ≤ ptr + 1 := by linarith [hpos.1]
    have hq2' : recordStart I ≤ ptr + 2 := by linarith [hpos.1]
    have m0 : μ ptr = (j.val : ℤ) := (hμ _ hpos.1 hq0).trans hjob
    have m1 : μ (ptr + 1) = (r.val : ℤ) := (hμ _ hq1' hq1).trans hmachine
    have m2 : μ (ptr + 2) = (prev : ℤ) := (hμ _ hq2' hpos.2).trans hlink
    have hjn := j.isLt
    have hrm := r.isLt
    set A := header I + 16 + I.n + j.val with hA
    -- the body
    have hbody : Ends lim P d (statements [
            .store (v 8 +' M (v 12)) (M (v 12 +' k 1)),
            .set 12 (M (v 12 +' k 2))]) ⟨loc, μ⟩ 14
          (fun σ => σ = ⟨Function.update loc 12 (prev : ℤ),
            Function.update μ A (r.val : ℤ)⟩) := by
      simp only [statements_cons, statements_nil]
      refine ends_storeN A (r.val : ℤ) (by simp [R.r8, l12, m0, hA]) (by omega)
        (by simp [l12, m1]) ?_ ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R.r8, l12, Int.toNat_natCast, m0, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; omega) (by push_cast; omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, l12, Limits.Addr, Nat.cast_one, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; omega) (by push_cast; omega)
      refine ends_setN (prev : ℤ) ?_ ?_ (by simp) ?_
      · simp only [Expr.val, Op.eval, l12, Nat.cast_ofNat]
        rw [show ((ptr : ℤ) + 2).toNat = ptr + 2 by omega,
          Function.update_of_ne (by omega)]; exact m2
      · simp only [Expr.Safe, Expr.val, Op.eval, l12, Limits.Addr, Nat.cast_ofNat, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; omega) (by push_cast; omega)
      exact ends_skip rfl
    obtain ⟨σb, cb, eb, hcb, rfl⟩ := hbody
    have R' : XR I out (Function.update loc 12 (prev : ℤ)) :=
      R.keep (fun y hy => by simp [Function.update_apply, show y ≠ 12 by omega])
    obtain ⟨σe, ce, ee, hce, hpost⟩ := hE (Function.update loc 12 (prev : ℤ)) (Function.update μ A (r.val : ℤ)) R' (by simp)
      (fun a h1 h2 => by rw [Function.update_of_ne (by omega)]; exact hμ a h1 h2)
    refine ⟨σe, _, Exec.whileTrue (by simp; omega) (by simp [l12]; omega) eb ee, ?_, ?_⟩
    · rw [lenJ_step]; simp only [Cond.cost, Expr.cost]; nlinarith
    obtain ⟨p1, p2, p3, p4⟩ := hpost
    refine ⟨fun y hy => by rw [p1 y hy]; simp [Function.update_apply, hy], ?_, ?_, ?_⟩
    · intro a ha; rw [p2 a ha, Function.update_of_ne (by omega)]
    · intro j' r' hj'
      rcases List.mem_append.1 hj' with h | h
      · exact p3 j' r' h
      · split_ifs at h with hrr
        · simp at h; subst h; subst hrr
          rw [p4 j' hjnot]; simp [hA]
        · simp at h
    · intro j' hj'
      have hne : j' ≠ j := by
        intro e; subst e; exact hj' r (by simp)
      have hn' : ∀ r', j' ∉ τ r' := fun r' h => hj' r' (List.mem_append_left _ h)
      rw [p4 j' hn', Function.update_of_ne]
      intro e; apply hne; exact Fin.ext (by omega)

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_X3

section -- Solutions.WIP_LM35B_X4
/-!
Output loops of `extractionBody`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35

section
variable {m : ℕ} {I : Instance m}

def cntJ (τ0 : JobLists I) (r : Fin m) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j' : Fin I.n => j'.val < i ∧ j' ∈ τ0 r)).card

def cntU (τ0 : JobLists I) (i : ℕ) : ℕ :=
  (Finset.univ.filter (fun j' : Fin I.n => j'.val < i ∧ ∀ r, j' ∉ τ0 r)).card

/-- Marks after following the backlinks. -/
def Marks (I : Instance m) (τ0 : JobLists I) (μ : ℕ → ℤ) : Prop :=
  (∀ j : Fin I.n, ∀ r : Fin m, j ∈ τ0 r → μ (header I + 16 + I.n + j.val) = (r.val : ℤ)) ∧
  (∀ j : Fin I.n, (∀ r, j ∉ τ0 r) → μ (header I + 16 + I.n + j.val) = -1)

end

def O1I {m : ℕ} (I : Instance m) (out : ℕ) (τ0 : JobLists I) (loc0 μF : ℕ → ℤ) (r : ℕ)
    (σ : State) : Prop :=
  ∃ i, r = I.n - i ∧ i ≤ I.n ∧ σ.loc 10 = (i : ℤ) ∧
    (∀ y, y ≠ 10 → y ≠ 12 → σ.loc y = loc0 y) ∧
    (∀ a, a < header I + 18 + 5 * I.n ∨ (header I + 18 + 5 * I.n + m ≤ a ∧ a < out) →
      σ.mem a = μF a) ∧
    (∀ r : Fin m, σ.mem (header I + 18 + 5 * I.n + r.val) = (cntJ τ0 r i : ℤ)) ∧
    (∀ j : Fin I.n, j.val < i → ∀ r : Fin m, j ∈ τ0 r →
      σ.mem (out + 2 * j.val) = (r.val : ℤ) ∧ σ.mem (out + 2 * j.val + 1) = (cntJ τ0 r j.val : ℤ))

set_option maxHeartbeats 2000000 in
theorem xout1_loop {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ} {P : Program} {d : ℕ}
    (EX : XEnv I lim out) {b : ℕ} {x : Fin m → ℕ} {w : ℕ} (τ0 : JobLists I)
    (hR : Realises I b x w τ0) (loc0 μF : ℕ → ℤ) (R : XR I out loc0) (hM : Marks I τ0 μF) :
    ∀ r σ, O1I I out τ0 loc0 μF r σ → Ends lim P d
      (.while (v 10 <' v 2) (statements [
        .set 12 (M (v 8 +' v 10)),
        .ite (k 0 ≤' v 12) (statements [
          .store (v 7 +' k 2 *' v 10) (v 12),
          .store (v 7 +' k 2 *' v 10 +' k 1) (M (v 9 +' v 12)),
          .store (v 9 +' v 12) (M (v 9 +' v 12) +' k 1)]) .skip,
        increment 10]))
      σ (r * (3 + 1 + 80) + 3 + 1) (O1I I out τ0 loc0 μF 0) := by
  obtain ⟨hH, hTB, hRS, hN⟩ := EX.lay
  have hsp := EX.hsp
  have hout := EX.hout
  have hw := EX.hw
  have hc := EX.hc
  have hm := EX.hm
  apply ends_while (O1I I out τ0 loc0 μF) 80
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, l10, hK, hF, hC, hO⟩
  dsimp only at *
  have R' : XR I out loc := R.keep (fun y hy => hK y (by omega) (by omega))
  refine ⟨by simp, ?_, ?_⟩
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r2] at hcnd
    have hi' : i < I.n := by exact_mod_cast hcnd
    refine ⟨by omega, ?_⟩
    set Q := header I + 18 + 5 * I.n with hQ
    set mk := header I + 16 + I.n with hmk
    have hmkv : μ (mk + i) = μF (mk + i) := hF _ (Or.inl (by omega))
    simp only [statements_cons, statements_nil, increment]
    by_cases hmark : ∃ r : Fin m, (⟨i, hi'⟩ : Fin I.n) ∈ τ0 r
    · obtain ⟨r0, hr0⟩ := hmark
      have hv : μ (mk + i) = (r0.val : ℤ) := by rw [hmkv]; exact hM.1 _ r0 hr0
      have hr0m := r0.isLt
      have hcQ := hC r0
      refine ends_setN (r0.val : ℤ) (by simp [R'.r8, l10, hv, ← hmk]) ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R'.r8, l10, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      set loc1 := Function.update loc 12 (r0.val : ℤ) with hloc1
      have R1 : XR I out loc1 := R'.keep (fun y hy => by simp [hloc1, Function.update_apply, show y ≠ 12 by omega])
      have k12 : loc1 12 = r0.val := by simp [hloc1]
      have k10 : loc1 10 = i := by simp [hloc1, l10]
      refine ends_iteSeq (by simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, k12, true_and]; (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega))
        (by simp) ?_ ?_
      swap
      · intro hcf; exfalso; apply hcf; simp [k12]
      intro _
      refine ends_assoc ?_
      refine ends_storeN (out + 2 * i) (r0.val : ℤ) (by simp [R1.r7, k10]) (by omega)
        (by simp [k12]) ?_ ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R1.r7, k10, Limits.Addr, true_and, and_true, Nat.cast_ofNat]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      · simp
      have hQr : Function.update μ (out + 2 * i) (r0.val : ℤ) (Q + r0.val) = (cntJ τ0 r0 i : ℤ) := by
        rw [Function.update_of_ne (by omega)]; exact hcQ
      refine ends_assoc ?_
      refine ends_storeN (out + 2 * i + 1) (cntJ τ0 r0 i : ℤ) (by simp [R1.r7, k10])
        (by omega) (by simp [R1.r9, k12, ← hQ, hQr]) ?_ ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R1.r7, k10, Limits.Addr, true_and, and_true, Nat.cast_ofNat, Nat.cast_one]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, R1.r9, k12, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      have hQr2 : Function.update (Function.update μ (out + 2 * i) (r0.val : ℤ)) (out + 2 * i + 1)
          (cntJ τ0 r0 i : ℤ) (Q + r0.val) = (cntJ τ0 r0 i : ℤ) := by
        rw [Function.update_of_ne (by omega)]; exact hQr
      have hcle : cntJ τ0 r0 i ≤ I.n := card_le _ _
      refine ends_assoc ?_
      refine ends_storeN (Q + r0.val) ((cntJ τ0 r0 i + 1 : ℕ) : ℤ) (by simp [R1.r9, k12, ← hQ])
        (by omega) (by simp [R1.r9, k12, ← hQ, hQr2]) ?_ ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R1.r9, k12, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, R1.r9, k12, Limits.Addr, true_and, and_true, Int.toNat_natCast, ← hQ, toNat_add_nat, hQr2, Nat.cast_one]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      refine ends_skipSeq ?_
      refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [k10]) ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, k10, Nat.cast_one, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      refine ends_skip ⟨i + 1, by omega, by omega, by simp, ?_, ?_, ?_, ?_⟩
      · intro y h1 h2; simp [Function.update_apply, h1, h2, hloc1, hK y h1 h2]
      · intro a ha
        simp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hF a ha
      · intro r'
        simp only
        have hsucc := card_succ (fun j' : Fin I.n => j' ∈ τ0 r') i hi'
        by_cases hrr : r' = r0
        · subst hrr
          rw [if_pos hr0] at hsucc
          simp only [← hQ, Function.update_self]
          unfold cntJ; rw [hsucc]
        · have hnot : (⟨i, hi'⟩ : Fin I.n) ∉ τ0 r' := fun h => hrr (mem_unique hR _ _ _ h hr0)
          rw [if_neg hnot] at hsucc
          have hne : Q + r'.val ≠ Q + r0.val := by
            intro e; apply hrr; exact Fin.ext (by omega)
          rw [Function.update_of_ne hne, Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          refine (hC r').trans ?_; unfold cntJ; rw [hsucc]; rfl
      · intro j hj r' hr'
        by_cases hji : j.val = i
        · have hjeq : j = ⟨i, hi'⟩ := Fin.ext hji
          subst hjeq
          have := mem_unique hR _ _ _ hr' hr0
          subst this
          simp only [hji]
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
          · rw [Function.update_of_ne (by omega)]; simp
        · obtain ⟨o1, o2⟩ := hO j (by omega) r' hr'
          dsimp only
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact o1
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact o2
    · have hv : μ (mk + i) = -1 := by
        rw [hmkv]; exact hM.2 _ (fun r h => hmark ⟨r, h⟩)
      refine ends_setN (-1 : ℤ) (by simp [R'.r8, l10, hv, ← hmk]) ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R'.r8, l10, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      set loc1 := Function.update loc 12 (-1 : ℤ) with hloc1
      have k12 : loc1 12 = -1 := by simp [hloc1]
      have k10 : loc1 10 = i := by simp [hloc1, l10]
      refine ends_iteSeq (by simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, k12, true_and]; (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega))
        (by simp) ?_ ?_
      · intro hct; exfalso; simp [k12] at hct
      intro _
      refine ends_skipSeq ?_
      refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [k10]) ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, k10, Nat.cast_one, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      refine ends_skip ⟨i + 1, by omega, by omega, by simp, ?_, hF, ?_, ?_⟩
      · intro y h1 h2; simp [Function.update_apply, h1, h2, hloc1, hK y h1 h2]
      · intro r'
        have hsucc := card_succ (fun j' : Fin I.n => j' ∈ τ0 r') i hi'
        rw [if_neg (fun h => hmark ⟨r', h⟩)] at hsucc
        refine (hC r').trans ?_; unfold cntJ; rw [hsucc]; rfl
      · intro j hj r' hr'
        have hji : j.val ≠ i := by
          intro e; apply hmark; exact ⟨r', by rw [← show j = ⟨i, hi'⟩ from Fin.ext e]; exact hr'⟩
        exact hO j (by omega) r' hr'
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r2] at hcnd
    have hi' : i = I.n := by
      have : ¬ (i < I.n) := fun h => hcnd (by exact_mod_cast h)
      omega
    exact ⟨i, by omega, hi, l10, hK, hF, hC, hO⟩

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_X4

section -- Solutions.WIP_LM35B_X5
/-!
Second output loop of `extractionBody` (unmarked jobs to machine 0).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35

def O2I {m : ℕ} (I : Instance m) (out : ℕ) (τ0 : JobLists I) (L0 : ℕ) (loc0 μ1 : ℕ → ℤ) (r : ℕ)
    (σ : State) : Prop :=
  ∃ i, r = I.n - i ∧ i ≤ I.n ∧ σ.loc 10 = (i : ℤ) ∧
    (∀ y, y ≠ 10 → σ.loc y = loc0 y) ∧
    (∀ a, a < header I + 18 + 5 * I.n ∨ (header I + 18 + 5 * I.n + 1 ≤ a ∧ a < out) →
      σ.mem a = μ1 a) ∧
    σ.mem (header I + 18 + 5 * I.n) = ((L0 + cntU τ0 i : ℕ) : ℤ) ∧
    (∀ j : Fin I.n, ∀ r : Fin m, j ∈ τ0 r →
      σ.mem (out + 2 * j.val) = (r.val : ℤ) ∧ σ.mem (out + 2 * j.val + 1) = (cntJ τ0 r j.val : ℤ)) ∧
    (∀ j : Fin I.n, j.val < i → (∀ r, j ∉ τ0 r) →
      σ.mem (out + 2 * j.val) = 0 ∧ σ.mem (out + 2 * j.val + 1) = ((L0 + cntU τ0 j.val : ℕ) : ℤ))

set_option maxHeartbeats 2000000 in
theorem xout2_loop {m : ℕ} {I : Instance m} {lim : Limits} {out : ℕ} {P : Program} {d : ℕ}
    (EX : XEnv I lim out) (τ0 : JobLists I) (L0 : ℕ) (hL0 : L0 ≤ I.n)
    (loc0 μ1 : ℕ → ℤ) (R : XR I out loc0) (hM : Marks I τ0 μ1) :
    ∀ r σ, O2I I out τ0 L0 loc0 μ1 r σ → Ends lim P d
      (.while (v 10 <' v 2) (statements [
        .ite (M (v 8 +' v 10) <' k 0) (statements [
          .store (v 7 +' k 2 *' v 10) (k 0),
          .store (v 7 +' k 2 *' v 10 +' k 1) (M (v 9)),
          .store (v 9) (M (v 9) +' k 1)]) .skip,
        increment 10]))
      σ (r * (3 + 1 + 60) + 3 + 1) (O2I I out τ0 L0 loc0 μ1 0) := by
  obtain ⟨hH, hTB, hRS, hN⟩ := EX.lay
  have hsp := EX.hsp
  have hout := EX.hout
  have hw := EX.hw
  have hc := EX.hc
  have hm := EX.hm
  apply ends_while (O2I I out τ0 L0 loc0 μ1) 60
  rintro r ⟨loc, μ⟩ ⟨i, rfl, hi, l10, hK, hF, hC, hOm, hOu⟩
  dsimp only at *
  have R' : XR I out loc := R.keep (fun y hy => hK y (by omega))
  refine ⟨by simp, ?_, ?_⟩
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r2] at hcnd
    have hi' : i < I.n := by exact_mod_cast hcnd
    refine ⟨by omega, ?_⟩
    set Q := header I + 18 + 5 * I.n with hQ
    set mk := header I + 16 + I.n with hmk
    have hmkv : μ (mk + i) = μ1 (mk + i) := hF _ (Or.inl (by omega))
    have hUle : cntU τ0 i ≤ I.n := card_le _ _
    simp only [statements_cons, statements_nil, increment]
    by_cases hmark : ∃ r : Fin m, (⟨i, hi'⟩ : Fin I.n) ∈ τ0 r
    · obtain ⟨r0, hr0⟩ := hmark
      have hv : μ (mk + i) = (r0.val : ℤ) := by rw [hmkv]; exact hM.1 _ r0 hr0
      refine ends_iteSeq ?_ (by simp) ?_ ?_
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, R'.r8, l10, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      · intro hct; exfalso
        simp only [Cond.Holds, Expr.val, Op.eval, R'.r8, l10, toNat_add_nat, ← hmk, hv] at hct
        omega
      intro _
      refine ends_skipSeq ?_
      refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [l10]) ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, l10, Nat.cast_one, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      refine ends_skip ⟨i + 1, by omega, by omega, by simp, ?_, hF, ?_, hOm, ?_⟩
      · intro y h1; simp [Function.update_apply, h1, hK y h1]
      · have hsucc := card_succ (fun j' : Fin I.n => ∀ r, j' ∉ τ0 r) i hi'
        rw [if_neg (fun h => h r0 hr0)] at hsucc
        refine hC.trans ?_; unfold cntU; rw [hsucc]; simp
      · intro j hj hu
        have hji : j.val ≠ i := by
          intro e; exact hu r0 (by rw [show j = ⟨i, hi'⟩ from Fin.ext e]; exact hr0)
        exact hOu j (by omega) hu
    · have hu : ∀ r, (⟨i, hi'⟩ : Fin I.n) ∉ τ0 r := fun r h => hmark ⟨r, h⟩
      have hv : μ (mk + i) = -1 := by rw [hmkv]; exact hM.2 _ hu
      refine ends_iteSeq ?_ (by simp) ?_ ?_
      · simp only [Cond.Safe, Expr.Safe, Expr.val, Op.eval, R'.r8, l10, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      swap
      · intro hcf; exfalso; apply hcf
        simp only [Cond.Holds, Expr.val, Op.eval, R'.r8, l10, toNat_add_nat, ← hmk, hv]
        norm_num
      intro _
      refine ends_assoc ?_
      refine ends_storeN (out + 2 * i) 0 (by simp [R'.r7, l10]) (by omega)
        (by simp) ?_ ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R'.r7, l10, Limits.Addr, true_and, and_true, Nat.cast_ofNat]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      · simp only [Expr.Safe, Nat.cast_ofNat, Nat.cast_zero]; omega
      have hQ1 : Function.update μ (out + 2 * i) 0 Q = ((L0 + cntU τ0 i : ℕ) : ℤ) := by
        rw [Function.update_of_ne (by omega)]; exact hC
      refine ends_assoc ?_
      refine ends_storeN (out + 2 * i + 1) ((L0 + cntU τ0 i : ℕ) : ℤ) (by simp [R'.r7, l10])
        (by omega) (by simp [R'.r9, ← hQ, hQ1]) ?_ ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, R'.r7, l10, Limits.Addr, true_and, and_true, Nat.cast_ofNat, Nat.cast_one]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      · simp only [Expr.Safe, Expr.val, Op.eval, R'.r9, Limits.Addr, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      have hQ2 : Function.update (Function.update μ (out + 2 * i) 0) (out + 2 * i + 1)
          ((L0 + cntU τ0 i : ℕ) : ℤ) Q = ((L0 + cntU τ0 i : ℕ) : ℤ) := by
        rw [Function.update_of_ne (by omega)]; exact hQ1
      refine ends_assoc ?_
      refine ends_storeN Q ((L0 + cntU τ0 i + 1 : ℕ) : ℤ) (by simp [R'.r9, ← hQ])
        (by omega) (by simp only [Expr.val, Op.eval, R'.r9, ← hQ, Int.toNat_natCast, hQ2]; push_cast; ring) ?_ ?_ (by simp) ?_
      · simp only [Expr.Safe]
      · simp only [Expr.Safe, Expr.val, Op.eval, R'.r9, Limits.Addr, true_and, and_true, Int.toNat_natCast, ← hQ, hQ2, Nat.cast_one]
        refine ⟨⟨by omega, by push_cast; omega⟩, by omega, EX.absle (by push_cast; omega) (by push_cast; omega)⟩
      refine ends_skipSeq ?_
      refine ends_setN ((i + 1 : ℕ) : ℤ) (by simp [l10]) ?_ (by simp) ?_
      · simp only [Expr.Safe, Expr.val, Op.eval, l10, Nat.cast_one, true_and, and_true]
        (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
      refine ends_skip ⟨i + 1, by omega, by omega, by simp, ?_, ?_, ?_, ?_, ?_⟩
      · intro y h1; simp [Function.update_apply, h1, hK y h1]
      · intro a ha
        dsimp only
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact hF a ha
      · have hsucc := card_succ (fun j' : Fin I.n => ∀ r, j' ∉ τ0 r) i hi'
        rw [if_pos hu] at hsucc
        dsimp only
        simp only [← hQ, Function.update_self]
        unfold cntU; rw [hsucc]; push_cast; ring
      · intro j r' hr'
        have hji : j.val ≠ i := by
          intro e; exact hu r' (by rw [← show j = ⟨i, hi'⟩ from Fin.ext e]; exact hr')
        obtain ⟨o1, o2⟩ := hOm j r' hr'
        dsimp only
        refine ⟨?_, ?_⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact o1
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]; exact o2
      · intro j hj hu'
        dsimp only
        by_cases hji : j.val = i
        · have hjeq : j = ⟨i, hi'⟩ := Fin.ext hji
          subst hjeq
          simp only [hji]
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp
          · rw [Function.update_of_ne (by omega)]; simp
        · obtain ⟨o1, o2⟩ := hOu j (by omega) hu'
          refine ⟨?_, ?_⟩
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact o1
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]; exact o2
  · intro hcnd
    simp only [Cond.Holds, Expr.val, l10, R'.r2] at hcnd
    have hi' : i = I.n := by
      have : ¬ (i < I.n) := fun h => hcnd (by exact_mod_cast h)
      omega
    exact ⟨i, by omega, hi, l10, hK, hF, hC, hOm, hOu⟩

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_X5

section -- Solutions.WIP_LM35B_X6
/-!
The body of `extractionBody`, assembled from the loop lemmas.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35

lemma memOf_encode0 {m : ℕ} (I : Instance m) : Light.memOf (encode I) 0 = (m : ℤ) := by
  simp [Light.memOf, encode]

lemma memOf_encode1 {m : ℕ} (I : Instance m) : Light.memOf (encode I) 1 = (I.n : ℤ) := by
  simp [Light.memOf, encode]

/-- What the extraction body establishes. -/
def BodyPost {m : ℕ} (I : Instance m) (σ₁ : State) (out : ℕ) (σ : State) : Prop :=
  σ.loc 0 = (out : ℤ) ∧
  (∀ a, recordStart I ≤ a → a < out → σ.mem a = σ₁.mem a) ∧
  ∃ τ0 : JobLists I, ∃ x : Fin m → ℕ, ∃ V : ℕ, Realises I I.n x V τ0 ∧
    (∀ r, (τ0 r).Pairwise (· < ·)) ∧ algValue I ≤ V ∧
    (∀ j : Fin I.n, ∀ r : Fin m, j ∈ τ0 r →
      σ.mem (out + 2 * j.val) = (r.val : ℤ) ∧ σ.mem (out + 2 * j.val + 1) = (cntJ τ0 r j.val : ℤ)) ∧
    (∀ (hm : 1 ≤ m), ∀ j : Fin I.n, (∀ r, j ∉ τ0 r) →
      σ.mem (out + 2 * j.val) = 0 ∧
        σ.mem (out + 2 * j.val + 1) = ((cntJ τ0 ⟨0, hm⟩ I.n + cntU τ0 j.val : ℕ) : ℤ))

def bodyT {m : ℕ} (I : Instance m) : ℕ := 400 + tableSize I * 64 + m * 24 + I.n * 300

set_option maxHeartbeats 4000000 in
theorem xbody {m : ℕ} {I : Instance m} {lim : Limits} {P : Program} (K : ℕ)
    (EX : XEnv I lim (recordStart I + 3 * K)) (σ₁ : State)
    (henc : ∀ addr < (encode I).length, σ₁.mem addr = Light.memOf (encode I) addr)
    (hh1 : σ₁.mem (header I + 1) = header I + 16)
    (hh2 : σ₁.mem (header I + 2) = tableBase I)
    (hh3 : σ₁.mem (header I + 3) = tableSize I)
    (hh5 : σ₁.mem (header I + 5) = recordStart I + 3 * K)
    (htab : TabSpec I σ₁ (recordStart I + 3 * K)) :
    Ends lim P 1 extractionBody ⟨frame [], σ₁.mem⟩ (bodyT I)
      (BodyPost I σ₁ (recordStart I + 3 * K)) := by
  set out := recordStart I + 3 * K with hout_def
  obtain ⟨hH, hTB, hRS, hN⟩ := EX.lay
  have hsp := EX.hsp
  have hout := EX.hout
  have hw := EX.hw
  have hc := EX.hc
  have hm := EX.hm
  have hn := EX.hn
  have hlen := encode_length I
  have e0 : σ₁.mem 0 = m := (henc 0 (by omega)).trans (memOf_encode0 I)
  have e1 : σ₁.mem 1 = I.n := (henc 1 (by omega)).trans (memOf_encode1 I)
  unfold extractionBody bodyT
  -- the twelve initialisations
  have t2 : ((header I : ℤ) + 2).toNat = header I + 2 := by omega
  have t3 : ((header I : ℤ) + 3).toNat = header I + 3 := by omega
  have t5 : ((header I : ℤ) + 5).toNat = header I + 5 := by omega
  have t1 : ((header I : ℤ) + 1).toNat = header I + 1 := by omega
  refine ends_setN (m : ℤ) (by simp [e0]) (by simp [Limits.Addr]; omega) (by simp only [Expr.cost]; omega) ?_
  refine ends_setN (I.n : ℤ) (by simp [e1]) (by simp [Limits.Addr]; omega) (by simp only [Expr.cost]; omega) ?_
  refine ends_setN (header I : ℤ) (by simp [hH]) ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, true_and, and_true, Nat.cast_ofNat]
    try simp only [Function.update_self]
    (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
  refine ends_setN ((header I + 16 : ℕ) : ℤ) (by simp only [Expr.val, Op.eval, Function.update_self, Nat.cast_ofNat, Nat.cast_one, t1, hh1]; push_cast; ring) ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_self, Limits.Addr, true_and, and_true, Nat.cast_ofNat, Nat.cast_one]
    (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
  refine ends_setN (tableBase I : ℤ) (by simp only [Expr.val, Op.eval, Function.update_apply, Nat.cast_ofNat]; simp [t2, hh2]) ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, true_and, and_true, Nat.cast_ofNat]
    try simp
    (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
  refine ends_setN (tableSize I : ℤ) (by simp only [Expr.val, Op.eval, Function.update_apply, Nat.cast_ofNat]; simp [t3, hh3]) ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, true_and, and_true, Nat.cast_ofNat]
    try simp
    (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
  refine ends_setN (out : ℤ) (by simp only [Expr.val, Op.eval, Function.update_apply, Nat.cast_ofNat]; simp [t5, hh5, hout_def]) ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, Limits.Addr, true_and, and_true, Nat.cast_ofNat]
    try simp
    (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
  refine ends_setN ((header I + 16 + I.n : ℕ) : ℤ) (by simp) ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, true_and, and_true]
    try simp
    (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
  refine ends_setN ((header I + 18 + 5 * I.n : ℕ) : ℤ) (by simp; try ring) ?_ (by simp only [Expr.cost]; omega) ?_
  · simp only [Expr.Safe, Expr.val, Op.eval, Function.update_apply, true_and, and_true]
    try simp
    (try constructorm* _ ∧ _) <;> first | trivial | omega | (push_cast; omega) | exact EX.absle (by push_cast; try omega) (by push_cast; try omega)
  refine ends_setN 0 (by simp) (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  refine ends_setN 0 (by simp) (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  refine ends_setV (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  intro loc1 hloc1
  have R1 : XR I out loc1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [hloc1, Function.update_apply]
  have l10 : loc1 10 = 0 := by simp [hloc1]
  have l11 : loc1 11 = 0 := by simp [hloc1]
  have l12 : loc1 12 = 0 := by simp [hloc1]
  -- the scan
  refine ends_seqB (tableSize I * (3 + 1 + 60) + 3 + 1)
    (xscan_loop EX σ₁ out le_rfl htab (tableSize I) ⟨loc1, σ₁.mem⟩
      ⟨0, by simp, by omega, rfl, R1, by simp [l10], 0, 0, by simp [l11], by simp [l12],
        Or.inl rfl, ⟨0, PointerWitness.nil _⟩, fun y _ h => absurd h (by omega)⟩) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro ⟨loc2, μ2⟩ ⟨hμ2, R2, V, ptr, l2_11, l2_12, hB⟩
  dsimp only at hμ2 R2 l2_11 l2_12
  subst hμ2
  -- marks
  refine ends_setN 0 (by simp) (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  set loc3 := Function.update loc2 10 0 with hloc3
  have R3 : XR I out loc3 := R2.keep (fun y hy => by simp [hloc3, Function.update_apply, show y ≠ 10 by omega])
  refine ends_seqB (I.n * (3 + 1 + 20) + 3 + 1)
    (xmarks_loop EX loc3 σ₁.mem R3 I.n ⟨loc3, σ₁.mem⟩
      ⟨0, by simp, by omega, by simp [hloc3], fun _ _ => rfl, fun _ _ => rfl,
        fun j h => absurd h (by omega)⟩) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro ⟨loc4, μ4⟩ ⟨i4, hi4, hi4', l4_10, hK4, hF4, hZ4⟩
  dsimp only at *
  have hi4n : i4 = I.n := by omega
  subst hi4n
  -- counters
  refine ends_setN 0 (by simp) (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  set loc5 := Function.update loc4 10 0 with hloc5
  have R4 : XR I out loc4 := R3.keep (fun y hy => hK4 y (by omega))
  have R5 : XR I out loc5 := R4.keep (fun y hy => by simp [hloc5, Function.update_apply, show y ≠ 10 by omega])
  refine ends_seqB (m * (3 + 1 + 20) + 3 + 1)
    (xcnt_loop EX loc5 μ4 R5 m ⟨loc5, μ4⟩
      ⟨0, by simp, by omega, by simp [hloc5], fun _ _ => rfl, fun _ _ => rfl,
        fun j h => absurd h (by omega)⟩) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro ⟨loc6, μ6⟩ ⟨i6, hi6, hi6', l6_10, hK6, hF6, hZ6⟩
  dsimp only at *
  have hi6m : i6 = m := by omega
  subst i6
  have R6 : XR I out loc6 := R5.keep (fun y hy => hK6 y (by omega))
  -- follow
  obtain ⟨hBp, ⟨xB, hBw⟩, hBmax⟩ := hB
  obtain ⟨τ0, hR, hS, hL, hE⟩ := xfollow EX σ₁ K le_rfl hBw hBp le_rfl
  have l6_12 : loc6 12 = ptr := by
    rw [hK6 12 (by omega), hloc5, Function.update_of_ne (by omega), hK4 12 (by omega), hloc3,
      Function.update_of_ne (by omega)]; exact l2_12
  have hμ6rec : ∀ a, recordStart I ≤ a → a < recordStart I + 3 * K → μ6 a = σ₁.mem a := by
    intro a h1 h2
    rw [hF6 a (Or.inr (by omega)), hF4 a (Or.inr (by omega))]
  refine ends_seqB (lenJ τ0 * 40 + 4) (hE loc6 μ6 R6 l6_12 hμ6rec) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro ⟨loc7, μ7⟩ ⟨hK7, hF7, hM7a, hM7b⟩
  dsimp only at *
  have R7 : XR I out loc7 := R6.keep (fun y hy => hK7 y (by omega))
  have hMarks : Marks I τ0 μ7 := by
    refine ⟨hM7a, fun j hj => ?_⟩
    rw [hM7b j hj, hF6 _ (Or.inl (by omega)), hZ4 j.val j.isLt]
  have hCnt0 : ∀ r : Fin m, μ7 (header I + 18 + 5 * I.n + r.val) = 0 := by
    intro r
    rw [hF7 _ (Or.inr (by omega)), hZ6 r.val r.isLt]
  -- first output loop
  refine ends_setN 0 (by simp) (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  set loc8 := Function.update loc7 10 0 with hloc8
  refine ends_seqB (I.n * (3 + 1 + 80) + 3 + 1)
    (xout1_loop EX τ0 hR loc8 μ7 (R7.keep (fun y hy => by simp [hloc8, Function.update_apply, show y ≠ 10 by omega]))
      hMarks I.n ⟨loc8, μ7⟩
      ⟨0, by simp, by omega, by simp [hloc8], fun _ _ _ => rfl, fun _ _ => rfl,
        fun r => by show μ7 _ = _; rw [hCnt0 r]; simp [cntJ], fun j h => absurd h (by omega)⟩) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro ⟨loc9, μ9⟩ ⟨i9, hi9, hi9', l9_10, hK9, hF9, hC9, hO9⟩
  dsimp only at *
  have hi9n : i9 = I.n := by omega
  subst hi9n
  have R9 : XR I out loc9 := (R7.keep (fun y hy => by simp [hloc8, Function.update_apply, show y ≠ 10 by omega])).keep
    (fun y hy => hK9 y (by omega) (by omega))
  -- second output loop
  refine ends_setN 0 (by simp) (by simp; omega) (by simp only [Expr.cost]; omega) ?_
  set loc10 := Function.update loc9 10 0 with hloc10
  have R10 : XR I out loc10 := R9.keep (fun y hy => by simp [hloc10, Function.update_apply, show y ≠ 10 by omega])
  set r0 : Fin m := ⟨0, hm⟩ with hr0
  have hMarks9 : Marks I τ0 μ9 := by
    refine ⟨fun j r h => ?_, fun j h => ?_⟩
    · rw [hF9 _ (Or.inl (by omega))]; exact hMarks.1 j r h
    · rw [hF9 _ (Or.inl (by omega))]; exact hMarks.2 j h
  have hL0 : cntJ τ0 r0 I.n ≤ I.n := card_le _ _
  refine ends_seqB (I.n * (3 + 1 + 60) + 3 + 1)
    (xout2_loop EX τ0 (cntJ τ0 r0 I.n) hL0 loc10 μ9 R10 hMarks9 I.n ⟨loc10, μ9⟩
      ⟨0, by simp, by omega, by simp [hloc10], fun _ _ => rfl, fun _ _ => rfl,
        by have := hC9 r0; simp only [hr0] at this; simpa [cntU] using this,
        fun j r h => hO9 j j.isLt r h, fun j h => absurd h (by omega)⟩) ?_ (by simp only [Expr.cost, Cond.cost]; omega)
  rintro ⟨loc11, μ11⟩ ⟨i11, hi11, hi11', l11_10, hK11, hF11, hC11, hOm11, hOu11⟩
  dsimp only at *
  have hi11n : i11 = I.n := by omega
  subst hi11n
  have R11 : XR I out loc11 := R10.keep (fun y hy => hK11 y (by omega))
  -- return
  refine ends_setN (out : ℤ) (by simp [R11.r7]) (by simp) (by simp only [Expr.cost]; omega) ?_
  refine ends_skip ⟨by simp, ?_, τ0, xB, V, hR, hS, ?_, hOm11, fun hm' j hj => ?_⟩
  · intro a h1 h2
    show μ11 a = _
    rw [hF11 a (Or.inr (by omega)), hF9 a (Or.inr (by omega)), hF7 a (Or.inr (by omega)),
      hF6 a (Or.inr (by omega)), hF4 a (Or.inr (by omega))]
  · have hne : (loads I).Nonempty := ⟨0, zero_mem_loads I⟩
    obtain ⟨y, hy, hyx⟩ := Finset.exists_mem_eq_sup _ hne (algTable I I.n)
    have h : algTable I I.n y = (algValue I : WithBot ℕ) := by
      rw [← hyx]; exact algMaximum_eq_value I
    exact hBmax y hy (loadIndex_lt I y hy) _ h
  · exact hOu11 j j.isLt hj

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_X6

section -- Solutions.WIP_LM35B_XSpec
/-!
`extract_bl`: procedure 1 of `algorithm2BacklinkProgram` (extraction of a schedule).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace LawlerCompress.LM35B
open Light LawlerCompress.TardyJobs LawlerCompress.LM34S LawlerCompress.LM34R LawlerCompress.LM35

lemma x_dmax_pos {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : 1 ≤ dmax I := by
  have h1 : I.d ⟨0, hn⟩ ≤ dmax I := Finset.le_sup (f := I.d) (Finset.mem_univ _)
  have := I.p_pos ⟨0, hn⟩; have := I.p_le_d ⟨0, hn⟩; omega

lemma x_tableSize_le {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) :
    tableSize I ≤ 2 ^ m * dmax I ^ m := by
  unfold tableSize; rw [← mul_pow]
  exact Nat.pow_le_pow_left (by have := x_dmax_pos I hn; omega) m

lemma x_time {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) :
    0 + 2 + bodyT I ≤ (702 + 64 * 2 ^ m + 24 * m) * (I.n + dmax I ^ m) := by
  have hN := x_tableSize_le I hn
  unfold bodyT
  have h1 : 1 ≤ dmax I ^ m := Nat.one_le_pow _ _ (x_dmax_pos I hn)
  have e : (702 + 64 * 2 ^ m + 24 * m) * (I.n + dmax I ^ m) =
      702 * I.n + 702 * dmax I ^ m + 64 * (2 ^ m * I.n) + 64 * (2 ^ m * dmax I ^ m) +
        24 * (m * I.n) + 24 * (m * dmax I ^ m) := by ring
  rw [e]
  have : m ≤ m * I.n := Nat.le_mul_of_pos_right _ hn
  omega

set_option maxHeartbeats 2000000 in
theorem extract_bl :
    ∀ m : ℕ, 1 ≤ m → ∃ C c₀ : ℕ, 0 < C ∧ ∀ c : ℕ, c₀ ≤ c →
    ∀ I : Instance m, 1 ≤ I.n → ∀ Sr S : ℕ, Sr + 2 * I.n ≤ S → S ≤ wordBase I ^ c →
    ∀ σ₁ : Light.State, BacklinkReady I Sr σ₁ →
      Light.Ends (limits I c S 2) algorithm2BacklinkProgram 0 (.call 1 [] 0) σ₁
        (C * (I.n + dmax I ^ m)) (fun σ₂ =>
          RecordsPreserved I σ₁ σ₂ ∧
          ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I S τ σ₂ ∧
            algValue I ≤ onTimeWeight I τ) := by
  intro m hm
  refine ⟨702 + 64 * 2 ^ m + 24 * m, 5, by positivity, ?_⟩
  intro c hc I hn Sr S hS hSW σ₁ hBR
  obtain ⟨K, henc, hh0, hh1, hh2, hh3, hh4, hh5, hKS, hrecs, htab⟩ := hBR
  set lim := limits I c S 2 with hlim
  have hW2 := wordBase_ge I
  have EX : XEnv I lim (recordStart I + 3 * K) := by
    refine ⟨hm, hn, by omega, by simp [hlim, limits]; omega, ?_, ?_⟩
    · simp only [hlim, limits]; exact_mod_cast hSW
    · simp only [hlim, limits]
      have h1 : 2 ^ 5 ≤ wordBase I ^ 5 := Nat.pow_le_pow_left hW2 5
      have h2 : wordBase I ^ 5 ≤ wordBase I ^ c := Nat.pow_le_pow_right (by omega) hc
      have : (18 : ℕ) ≤ wordBase I ^ c := by norm_num at h1; omega
      exact_mod_cast this
  have htab' : TabSpec I σ₁ (recordStart I + 3 * K) := fun x hx => htab x hx
  have hbody := xbody (P := algorithm2BacklinkProgram) K EX σ₁ henc
    (by rw [hh1]; try push_cast; try ring) hh2 hh3 (by rw [hh5]; try push_cast; try ring) htab'
  refine ends_call (bodyT I) (by simp) rfl (by simp [hlim, limits]) ?_ (by simpa using x_time I hn)
  simp only [List.map_nil]
  refine ends_mono hbody le_rfl ?_
  rintro σ' ⟨h0, hrec, τ0, x, V, hR, hS, hV, hOm, hOu⟩
  set out := recordStart I + 3 * K with hout
  obtain ⟨hsch, hon⟩ := schedule_of_realises hm hR
  set r0 : Fin m := ⟨0, hm⟩ with hr0
  set rest : List (Fin I.n) := (List.finRange I.n).filter (fun j => ¬ ∃ r, j ∈ τ0 r) with hrest
  refine ⟨?_, _, hsch, ?_, le_trans hV hon⟩
  · intro addr h1 h2
    rw [hh5] at h2
    exact hrec addr h1 (by push_cast at h2; omega)
  · refine ⟨by simp [h0], by simp [h0]; omega, ?_⟩
    intro r q
    simp only [Function.update_self, h0, Int.toNat_natCast, List.get_eq_getElem]
    have hq := q.isLt
    by_cases hql : q.val < (τ0 r).length
    · rw [List.getElem_append_left hql]
      have hmem : (τ0 r)[q.val] ∈ τ0 r := List.getElem_mem _
      obtain ⟨o1, o2⟩ := hOm _ r hmem
      refine ⟨o1, ?_⟩
      rw [o2]
      have := pos_sorted (τ0 r) (hS r) q.val hql
      unfold cntJ
      rw [← this]
    · have hr : r = r0 := by
        by_contra hne
        apply hql
        have : q.val < (τ0 r ++ (if r = r0 then rest else [])).length := hq
        simp only [hne, if_false, List.append_nil] at this
        exact this
      subst hr
      have hq' : q.val - (τ0 r0).length < rest.length := by
        have : q.val < (τ0 r0 ++ (if r0 = r0 then rest else [])).length := hq
        simp only [if_true, List.length_append] at this
        omega
      rw [List.getElem_append_right (by omega)]
      simp only [if_true]
      set j := rest[q.val - (τ0 r0).length] with hj
      have hjm : j ∈ rest := List.getElem_mem _
      have hju : ∀ r, j ∉ τ0 r := by
        intro r h
        have := (List.mem_filter.1 hjm).2
        simp only [decide_eq_true_eq] at this
        exact this ⟨r, h⟩
      obtain ⟨o1, o2⟩ := hOu hm j hju
      refine ⟨by rw [o1]; simp [hr0], ?_⟩
      rw [o2]
      have hrs : rest.Pairwise (· < ·) := (List.pairwise_lt_finRange I.n).filter _
      have hpos := pos_sorted rest hrs _ hq'
      have hnd : (τ0 r0).Nodup := (hS r0).imp (fun h => ne_of_lt h)
      have hL0 : cntJ τ0 r0 I.n = (τ0 r0).length := card_all _ hnd
      have hU : cntU τ0 j.val =
          (Finset.univ.filter (fun j' : Fin I.n => j'.val < j.val ∧ j' ∈ rest)).card := by
        unfold cntU
        congr 1
        apply Finset.filter_congr
        intro j' _
        simp only [hrest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          not_exists]
      rw [hL0, hU, ← hpos]
      push_cast
      omega

end LawlerCompress.LM35B

end -- Solutions.WIP_LM35B_XSpec

section -- Solutions.WIP_LM35B_F
set_option autoImplicit false

namespace LawlerCompress.LM35F
open Light LawlerCompress.TardyJobs LawlerCompress.LM35B

section Rules
variable {lim : Limits} {P : Program}

lemma exec_skip_inv {d : ℕ} {σ σ' : State} {c : ℕ} (h : Exec lim P d .skip σ σ' c) :
    σ' = σ ∧ c = 0 := by
  cases h; exact ⟨rfl, rfl⟩

lemma exec_statements_append {d : ℕ} : ∀ (l1 l2 : List Stmt) {σ σ' σ'' : State} {c1 c2 : ℕ},
    Exec lim P d (statements l1) σ σ' c1 → Exec lim P d (statements l2) σ' σ'' c2 →
    Exec lim P d (statements (l1 ++ l2)) σ σ'' (c1 + c2)
  | [], l2, σ, σ', σ'', c1, c2, h1, h2 => by
      have h1' : Exec lim P d .skip σ σ' c1 := h1
      obtain ⟨rfl, rfl⟩ := exec_skip_inv h1'
      simpa using h2
  | s :: l, l2, σ, σ', σ'', c1, c2, h1, h2 => by
      have h1' : Exec lim P d (.seq s (statements l)) σ σ' c1 := h1
      cases h1' with
      | seq ha hb =>
        have := Exec.seq ha (exec_statements_append l l2 hb h2)
        rw [← Nat.add_assoc] at this
        exact this

lemma ends_append {d : ℕ} (l1 l2 : List Stmt) {σ : State} {T1 T2 : ℕ} {Q1 Q2 : State → Prop}
    (h1 : Ends lim P d (statements l1) σ T1 Q1)
    (h2 : ∀ τ, Q1 τ → Ends lim P d (statements l2) τ T2 Q2) :
    Ends lim P d (statements (l1 ++ l2)) σ (T1 + T2) Q2 := by
  obtain ⟨σ1, c1, e1, hc1, q1⟩ := h1
  obtain ⟨σ2, c2, e2, hc2, q2⟩ := h2 σ1 q1
  exact ⟨σ2, c1 + c2, exec_statements_append l1 l2 e1 e2, by omega, q2⟩

lemma ends_single {d : ℕ} {s : Stmt} {σ : State} {T : ℕ} {Q : State → Prop}
    (h : Ends lim P d s σ T Q) : Ends lim P d (statements [s]) σ T Q := by
  obtain ⟨σ1, c1, e1, hc1, q1⟩ := h
  exact ⟨σ1, c1 + 0, Exec.seq e1 Exec.skip, by omega, q1⟩

lemma ends_mono {d : ℕ} {s : Stmt} {σ : State} {T T' : ℕ} {Q Q' : State → Prop}
    (h : Ends lim P d s σ T Q) (hT : T ≤ T') (hQ : ∀ τ, Q τ → Q' τ) :
    Ends lim P d s σ T' Q' := by
  obtain ⟨σ1, c1, e1, hc1, q1⟩ := h
  exact ⟨σ1, c1, e1, by omega, hQ _ q1⟩

/-- A counted loop with an invariant indexed by the round. -/
lemma ends_while_count {d : ℕ} (c : Cond) (body : Stmt) (n : ℕ) (Inv : ℕ → State → Prop)
    (T : ℕ → ℕ)
    (hsafe : ∀ i σ, i ≤ n → Inv i σ → c.Safe lim σ)
    (hholds : ∀ i σ, i ≤ n → Inv i σ → (c.Holds σ ↔ i < n))
    (hbody : ∀ i σ, i < n → Inv i σ → Ends lim P d body σ (T i) (Inv (i + 1))) :
    ∀ i σ, i ≤ n → Inv i σ →
      Ends lim P d (.while c body) σ
        ((∑ j ∈ Finset.Ico i n, (c.cost + 1 + T j)) + (c.cost + 1)) (Inv n) := by
  suffices H : ∀ q i σ, n - i = q → i ≤ n → Inv i σ →
      Ends lim P d (.while c body) σ
        ((∑ j ∈ Finset.Ico i n, (c.cost + 1 + T j)) + (c.cost + 1)) (Inv n) by
    intro i σ hi hinv; exact H _ i σ rfl hi hinv
  intro q
  induction q with
  | zero =>
    intro i σ hq hi hinv
    have hin : i = n := by omega
    subst hin
    refine ⟨σ, c.cost + 1, Exec.whileFalse (hsafe i σ hi hinv) ?_, by simp, hinv⟩
    rw [hholds i σ hi hinv]; omega
  | succ q ih =>
    intro i σ hq hi hinv
    have hlt : i < n := by omega
    obtain ⟨σ1, c1, e1, hc1, q1⟩ := hbody i σ hlt hinv
    obtain ⟨σ2, c2, e2, hc2, q2⟩ := ih (i + 1) σ1 (by omega) (by omega) q1
    refine ⟨σ2, c.cost + 1 + c1 + c2,
      Exec.whileTrue (hsafe i σ hi hinv) ((hholds i σ hi hinv).2 hlt) e1 e2, ?_, q2⟩
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    omega

/-- Calling procedure 0 without arguments. -/
lemma ends_entry {σ : State} {body : Stmt} {T : ℕ} {Q' Q : State → Prop}
    (hP : P[0]? = some body) (hdepth : 0 < lim.depth)
    (h : Ends lim P 1 body ⟨frame [], σ.mem⟩ T Q')
    (hQ : ∀ τ, Q' τ → Q ⟨Function.update σ.loc 0 (τ.loc 0), τ.mem⟩) :
    Ends lim P 0 entry σ (T + 2) Q := by
  obtain ⟨σ1, c1, e1, hc1, q1⟩ := h
  refine ⟨_, _, Exec.call (args := []) (x := 0) (by simp) hP hdepth e1, ?_, hQ _ q1⟩
  simp; omega

end Rules


/-! ## The phases of `algorithmBody false` -/

def setupL : List Stmt := [
          .set 1 (M (k 0)), .set 2 (M (k 1)),
          .set 3 (k 2 +' k 3 *' v 2), .set 5 (M (v 3)),
          .set 6 (v 3 +' k 18 +' k 5 *' v 2),
          .set 7 (v 6 +' v 1), .set 8 (v 7 +' v 1),
          .set 9 (k 1), .set 25 (k 0),
          .while (v 25 <' v 1) (statements [
            .store (v 6 +' v 25) (v 9), .set 9 (v 9 *' (v 5 +' k 1)), increment 25]),
          .set 10 (v 8 +' k 3 *' v 9),
          .set 11 (v 10 +' k 3 *' v 1 *' v 9), .set 12 (v 11),
          .store (v 3 +' k 2) (v 8), .store (v 3 +' k 3) (v 9),
          .store (v 3 +' k 4) (v 11), .set 25 (k 0),
          .while (v 25 <' v 9) (statements [
            .store (v 8 +' k 3 *' v 25) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 1) (k 0),
            .store (v 8 +' k 3 *' v 25 +' k 2) (k 0), increment 25]),
          .store (v 8) (k 1), .set 13 (k 0)]

def roundL : List Stmt := [
          .set 14 (jobField 0 (v 13)), .set 15 (jobField 2 (v 13)),
          .set 16 (jobField 1 (v 13)), .set 24 (k 0),
          .set 17 (M (v 4 +' v 13)),
          .while (v 17 ≤' v 16) (statements [
            .set 25 (k 0),
            .while (v 25 <' v 1) (statements [.store (v 7 +' v 25) (k 0), increment 25]),
            .set 18 (k 0),
            .while (v 18 =' k 0) (statements [
              .set 19 (k 0),
              .while (v 19 <' v 1) (statements [
                .set 20 (k 0), .set 25 (k 0), .set 26 (k 0),
                .while (v 25 <' v 1) (statements [
                  .ite (v 25 =' v 19)
                    (statements [.set 28 (v 17), .set 21 (M (v 6 +' v 25))])
                    (statements [.set 28 (M (v 7 +' v 26)), increment 26]),
                  .set 20 (v 20 +' v 28 *' M (v 6 +' v 25)), increment 25]),
                .set 22 (v 20 -' v 14 *' v 21),
                .ite (M (v 8 +' k 3 *' v 22) =' k 1) (statements [
                  .set 23 (M (v 8 +' k 3 *' v 22 +' k 1) +' v 15),
                  .ite (M (v 8 +' k 3 *' v 20) =' k 0)
                    (appendCandidate true)
                    (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23)
                      (appendCandidate true) .skip)]) .skip,
                increment 19]),
              .set 25 (k 0), .set 27 (k 1),
              .while (v 27 =' k 1)
                (.ite (v 25 <' v 1 -' k 1)
                  (statements [
                    .ite (M (v 7 +' v 25) <' v 5)
                      (statements [.store (v 7 +' v 25) (M (v 7 +' v 25) +' k 1),
                        .set 27 (k 0)])
                      (statements [.store (v 7 +' v 25) (k 0), increment 25])])
                  (statements [.set 18 (k 1), .set 27 (k 0)]))]),
            increment 17]),
          .set 25 (k 0),
          .while (v 25 <' v 24) (statements [
            .set 20 (M (v 10 +' k 3 *' v 25)),
            .set 23 (M (v 10 +' k 3 *' v 25 +' k 1)),
            .set 28 (k 0),
            .ite (M (v 8 +' k 3 *' v 20) =' k 0) (.set 28 (k 1))
              (.ite (M (v 8 +' k 3 *' v 20 +' k 1) <' v 23) (.set 28 (k 1)) .skip),
            .ite (v 28 =' k 1) (statements [
              .store (v 8 +' k 3 *' v 20) (k 1),
              .store (v 8 +' k 3 *' v 20 +' k 1) (v 23),
              .store (v 8 +' k 3 *' v 20 +' k 2) (M (v 10 +' k 3 *' v 25 +' k 2))]) .skip,
            increment 25]), increment 13]

def scanL : List Stmt := [
          .store (v 3 +' k 5) (v 12),
          .set 0 (k 0), .set 25 (k 0), .set 29 (k 0),
          .while (v 25 <' v 9) (statements [
            .ite (M (v 8 +' k 3 *' v 25) =' k 1)
              (.ite (v 0 <' M (v 8 +' k 3 *' v 25 +' k 1))
                (statements [.set 0 (M (v 8 +' k 3 *' v 25 +' k 1)),
                  .set 29 (M (v 8 +' k 3 *' v 25 +' k 2))]) .skip) .skip,
            increment 25]),
          .store (v 3 +' k 6) (v 29)]

lemma body_split : algorithmBody true =
    statements ([.call 2 [] 4] ++ setupL ++ [.while (v 13 <' v 2) (statements roundL)] ++ scanL) :=
  rfl

lemma dmax_pos {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : 1 ≤ dmax I := by
  have h1 : I.d ⟨0, hn⟩ ≤ dmax I := Finset.le_sup (f := I.d) (Finset.mem_univ _)
  have := I.p_pos ⟨0, hn⟩; have := I.p_le_d ⟨0, hn⟩; omega

lemma tableSize_le {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : tableSize I ≤ 2 ^ m * dmax I ^ m := by
  unfold tableSize; rw [← mul_pow]
  exact Nat.pow_le_pow_left (by have := dmax_pos I hn; omega) m

lemma sum_dite {n : ℕ} (f : Fin n → ℕ) :
    (∑ i ∈ Finset.Ico 0 n, (if h : i < n then f ⟨i, h⟩ else 0)) = ∑ j : Fin n, f j := by
  rw [← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range]
  simp

lemma rounds_sum {m : ℕ} (I : Instance m) (Cr : ℕ) :
    (∑ j : Fin I.n, (4 + Cr * (1 + (cbar I j).card * (dmax I + 1) ^ (m - 1)))) =
      4 * I.n + Cr * I.n + Cr * (dmax I + 1) ^ (m - 1) * ∑ j : Fin I.n, (cbar I j).card := by
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add, mul_comm, mul_left_comm]
  ring

def Kt (m Cp Cs Cr Cf : ℕ) : ℕ := Cp + Cs * 2 ^ m + Cr + Cr * m * 2 ^ m + Cf * 2 ^ m + 10

set_option maxHeartbeats 1000000 in
lemma time_ok (m : ℕ) (hm : 1 ≤ m) (Cp Cs Cr Cf : ℕ) (I : Instance m) (hn : 1 ≤ I.n)
    (hedd : EDD I) :
    ⌊(Cp : ℝ) * I.n * (1 + Real.log I.n)⌋₊ + Cs * tableSize I +
      ((∑ j : Fin I.n, (4 + Cr * (1 + (cbar I j).card * (dmax I + 1) ^ (m - 1)))) + 4) +
      Cf * tableSize I + 2 ≤ timeBound I (Kt m Cp Cs Cr Cf) := by
  obtain ⟨_, -, h23⟩ := lemma_2_3 m hm
  obtain ⟨-, hcard, -⟩ := h23 I hn hedd
  rw [rounds_sum]
  unfold timeBound
  apply Nat.le_floor
  have hd1 : (1 : ℝ) ≤ (dmax I : ℝ) := by exact_mod_cast dmax_pos I hn
  have hn1 : (1 : ℝ) ≤ I.n := by exact_mod_cast hn
  have hgdef : ((sizeTerm I : ℕ) : ℝ) = I.n + (dmax I : ℝ) ^ (m + 1) := by simp [sizeTerm]
  have hdm : (dmax I : ℝ) ^ m ≤ (dmax I : ℝ) ^ (m + 1) := pow_le_pow_right₀ hd1 (by omega)
  have hng : (I.n : ℝ) ≤ sizeTerm I := by rw [hgdef]; have := pow_nonneg (le_trans zero_le_one hd1) (m+1); linarith
  have hdg : (dmax I : ℝ) ^ (m + 1) ≤ sizeTerm I := by rw [hgdef]; linarith
  have hg1 : (1 : ℝ) ≤ sizeTerm I := le_trans hn1 hng
  have hdg' : (dmax I : ℝ) ≤ sizeTerm I :=
    le_trans (by simpa using pow_le_pow_right₀ hd1 (show 1 ≤ m + 1 by omega)) hdg
  have hlogd : Real.log (dmax I) ≤ Real.log (sizeTerm I) := Real.log_le_log (by linarith) hdg'
  have hlogn : Real.log I.n ≤ Real.log (sizeTerm I) := Real.log_le_log (by linarith) hng
  have hlogd0 : 0 ≤ Real.log (dmax I) := Real.log_nonneg hd1
  have hlogn0 : 0 ≤ Real.log I.n := Real.log_nonneg hn1
  have hL1 : 1 ≤ 1 + Real.log (sizeTerm I) := by have := Real.log_nonneg hg1; linarith
  generalize hL : 1 + Real.log (sizeTerm I) = L at *
  generalize hG : ((sizeTerm I : ℕ) : ℝ) = g at *
  have hgL : g ≤ g * L := by nlinarith
  have hfl : (⌊(Cp : ℝ) * I.n * (1 + Real.log I.n)⌋₊ : ℝ) ≤ Cp * (g * L) := by
    refine le_trans (Nat.floor_le (by positivity)) ?_
    have : (I.n : ℝ) * (1 + Real.log I.n) ≤ g * L :=
      mul_le_mul hng (by linarith) (by positivity) (by linarith)
    have hCp : (0 : ℝ) ≤ Cp := by positivity
    have := mul_le_mul_of_nonneg_left this hCp
    linarith
  have hN : (tableSize I : ℝ) ≤ 2 ^ m * (g * L) := by
    have h' : (tableSize I : ℝ) ≤ 2 ^ m * (dmax I : ℝ) ^ m := by exact_mod_cast tableSize_le I hn
    have : (2 : ℝ) ^ m * (dmax I : ℝ) ^ m ≤ 2 ^ m * (g * L) :=
      mul_le_mul_of_nonneg_left (le_trans hdm (le_trans hdg hgL)) (by positivity)
    linarith
  have hE : ((dmax I : ℝ) + 1) ^ (m - 1) ≤ 2 ^ m * (dmax I : ℝ) ^ (m - 1) := by
    have h1 : ((dmax I : ℝ) + 1) ^ (m - 1) ≤ (2 * dmax I) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at h1
    have h2 : (2 : ℝ) ^ (m - 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (m - 1) * (dmax I : ℝ) ^ (m - 1) ≤ 2 ^ m * (dmax I : ℝ) ^ (m - 1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  generalize hX : (∑ j : Fin I.n, ((cbar I j).card : ℝ)) = x at hcard
  have hx0 : 0 ≤ x := by rw [← hX]; positivity
  have hpowm : (dmax I : ℝ) ^ (m - 1) * (dmax I : ℝ) ^ 2 = (dmax I : ℝ) ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  have hEx : ((dmax I : ℝ) + 1) ^ (m - 1) * x ≤ 2 ^ m * m * (g * L) := by
    calc ((dmax I : ℝ) + 1) ^ (m - 1) * x ≤ (2 ^ m * (dmax I : ℝ) ^ (m - 1)) *
          (m * (dmax I : ℝ) ^ 2 * (1 + Real.log (dmax I))) :=
          mul_le_mul hE hcard hx0 (by positivity)
      _ = 2 ^ m * m * ((dmax I : ℝ) ^ (m - 1) * (dmax I : ℝ) ^ 2 * (1 + Real.log (dmax I))) := by ring
      _ ≤ 2 ^ m * m * (g * L) := by
          rw [hpowm]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hdg (by linarith) (by positivity) (by linarith)
  have hCs : (0 : ℝ) ≤ Cs := by positivity
  have hCr : (0 : ℝ) ≤ Cr := by positivity
  have hCf : (0 : ℝ) ≤ Cf := by positivity
  have e1 := mul_le_mul_of_nonneg_left hN hCs
  have e2 := mul_le_mul_of_nonneg_left hN hCf
  have e3 := mul_le_mul_of_nonneg_left hEx hCr
  have e4 : (I.n : ℝ) ≤ g * L := le_trans hng hgL
  have e5 : (1 : ℝ) ≤ g * L := le_trans hg1 hgL
  have e6 : (Cr : ℝ) * I.n ≤ Cr * (g * L) := mul_le_mul_of_nonneg_left e4 hCr
  simp only [Kt]
  push_cast
  rw [hX]
  linarith [e1, e2, e3, e4, e5, e6, hfl]


def Ks (m : ℕ) : ℕ := 28 + 2 * m + 3 * (1 + m) * 2 ^ m

lemma space_ok {m : ℕ} (I : Instance m) (hn : 1 ≤ I.n) : recordStart I ≤ baseSpace I (Ks m) := by
  have hN := tableSize_le I hn
  have hd : 1 ≤ dmax I ^ m := Nat.one_le_pow _ _ (dmax_pos I hn)
  unfold recordStart tableBase header baseSpace Ks
  have h1 : 3 * tableSize I + 3 * m * tableSize I ≤ 3 * (1 + m) * 2 ^ m * dmax I ^ m := by
    have := Nat.mul_le_mul_left (3 * (1 + m)) hN
    nlinarith
  have h2 : 2 * m ≤ 2 * m * I.n := Nat.le_mul_of_pos_right _ hn
  have h3 : (28 + 2 * m + 3 * (1 + m) * 2 ^ m) * (I.n + dmax I ^ m) =
      28 * I.n + 2 * m * I.n + 3 * (1 + m) * 2 ^ m * I.n + 28 * dmax I ^ m +
        2 * m * dmax I ^ m + 3 * (1 + m) * 2 ^ m * dmax I ^ m := by ring
  rw [h3]
  omega

lemma timeBound_mono {m : ℕ} (I : Instance m) {C C' : ℕ} (h : C ≤ C') :
    timeBound I C ≤ timeBound I C' := by
  unfold timeBound
  apply Nat.floor_mono
  have h1 : (0 : ℝ) ≤ sizeTerm I * (1 + Real.log (sizeTerm I)) := by
    apply mul_nonneg (by positivity)
    have : (0 : ℝ) ≤ Real.log (sizeTerm I) := Real.log_natCast_nonneg _
    linarith
  have h2 : (C : ℝ) ≤ C' := by exact_mod_cast h
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 h1

lemma baseSpace_mono {m : ℕ} (I : Instance m) {C C' : ℕ} (h : C ≤ C') :
    baseSpace I C ≤ baseSpace I C' := Nat.mul_le_mul_right _ h


/-! ## Record budget -/

def Kr {m : ℕ} (I : Instance m) (i : ℕ) : ℕ :=
  if h : i < I.n then m * (cbar I ⟨i, h⟩).card * (dmax I + 1) ^ (m - 1) else 0

def Kpre {m : ℕ} (I : Instance m) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, Kr I j

lemma Kpre_succ {m : ℕ} (I : Instance m) (i : ℕ) : Kpre I (i + 1) = Kpre I i + Kr I i := by
  unfold Kpre; rw [Finset.sum_range_succ]

lemma Kpre_mono {m : ℕ} (I : Instance m) {i j : ℕ} (h : i ≤ j) : Kpre I i ≤ Kpre I j :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 h)

lemma Kpre_n {m : ℕ} (I : Instance m) :
    Kpre I I.n = m * (dmax I + 1) ^ (m - 1) * ∑ j : Fin I.n, (cbar I j).card := by
  unfold Kpre Kr
  rw [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < I.n then
    m * (cbar I ⟨i, h⟩).card * (dmax I + 1) ^ (m - 1) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  simp [j.2]; ring

lemma card_le_dmax {m : ℕ} (I : Instance m) (j : Fin I.n) : (cbar I j).card ≤ dmax I := by
  unfold cbar
  refine le_trans (Finset.card_filter_le _ _) ?_
  simp only [Nat.card_Icc]
  have := I.p_pos j; omega

/-- The job-loop invariant with backlinks (round `i` done). -/
def InvB {m : ℕ} (I : Instance m) (i : ℕ) (τ : State) : Prop :=
  (τ.loc 1 = (m : ℤ) ∧ τ.loc 2 = (I.n : ℤ) ∧ τ.loc 3 = (header I : ℤ) ∧
    τ.loc 4 = ((header I + 16 : ℕ) : ℤ) ∧ τ.loc 5 = (dmax I : ℤ) ∧
    τ.loc 6 = ((header I + 18 + 5 * I.n : ℕ) : ℤ) ∧
    τ.loc 7 = ((header I + 18 + 5 * I.n + m : ℕ) : ℤ) ∧
    τ.loc 8 = (tableBase I : ℤ) ∧ τ.loc 9 = (tableSize I : ℤ) ∧
    τ.loc 10 = ((tableBase I + 3 * tableSize I : ℕ) : ℤ)) ∧
  τ.loc 13 = (i : ℤ) ∧
  (∀ addr < (encode I).length, τ.mem addr = Light.memOf (encode I) addr) ∧
  (∀ j : Fin I.n, τ.mem (header I + 16 + j.val) = (a I j : ℤ)) ∧
  (∀ r < m, τ.mem (header I + 18 + 5 * I.n + r) = ((dmax I + 1) ^ r : ℕ)) ∧
  (∀ x ∈ loads I,
    match algTable I i x with
    | ⊥ => τ.mem (tableBase I + 3 * loadIndex I x) = 0
    | (w : ℕ) => τ.mem (tableBase I + 3 * loadIndex I x) = 1 ∧
        τ.mem (tableBase I + 3 * loadIndex I x + 1) = w) ∧
  (τ.mem (header I) = (dmax I : ℤ) ∧
    τ.mem (header I + 1) = ((header I + 16 : ℕ) : ℤ) ∧
    τ.mem (header I + 2) = (tableBase I : ℤ) ∧
    τ.mem (header I + 3) = (tableSize I : ℤ) ∧
    τ.mem (header I + 4) = (recordStart I : ℤ)) ∧
  ∃ K : ℕ, K ≤ Kpre I i ∧ τ.loc 12 = ((recordStart I + 3 * K : ℕ) : ℤ) ∧
    Recs I τ.mem K ∧ TabP I τ.mem K i

lemma header_lt {m : ℕ} (I : Instance m) : header I + 16 < tableBase I := by
  unfold tableBase; omega

lemma tableBase_lt_rs {m : ℕ} (I : Instance m) :
    tableBase I + 3 * tableSize I ≤ recordStart I := by
  unfold recordStart; omega

lemma loadIndex_zero' {m : ℕ} (I : Instance m) : loadIndex I 0 = 0 := by
  simp [loadIndex]

lemma tabP_init {m : ℕ} (I : Instance m) (μ : ℕ → ℤ)
    (htab : ∀ x ∈ loads I,
      match algTable I 0 x with
      | ⊥ => μ (tableBase I + 3 * loadIndex I x) = 0
      | (w : ℕ) => μ (tableBase I + 3 * loadIndex I x) = 1 ∧
          μ (tableBase I + 3 * loadIndex I x + 1) = w)
    (h2 : μ (tableBase I + 2) = 0) : TabP I μ 0 0 := by
  intro x hx h1
  have ht := htab x hx
  by_cases hx0 : x = 0
  · subst hx0
    have e : algTable I 0 (0 : Fin m → ℕ) = ((0 : ℕ) : WithBot ℕ) := by simp [algTable]
    rw [e] at ht
    refine ⟨0, ht.2, 0, ?_, Or.inl rfl, PointerWitness.nil 0⟩
    rw [loadIndex_zero']; simpa using h2
  · have e : algTable I 0 x = ⊥ := by simp [algTable, hx0]
    rw [e] at ht
    simp only at ht
    rw [ht] at h1; exact absurd h1 (by norm_num)

lemma ready_of {m : ℕ} (I : Instance m) (Sr : ℕ) (τ τ' : State) (hinv : InvB I I.n τ)
    (hKb : recordStart I + 3 * Kpre I I.n ≤ Sr)
    (h5 : τ'.mem (header I + 5) = τ.loc 12)
    (hfr : ∀ a, a ≠ header I + 5 → a ≠ header I + 6 → τ'.mem a = τ.mem a)
    (σ₁ : State) (hm : σ₁.mem = τ'.mem) : BacklinkReady I Sr σ₁ := by
  obtain ⟨-, -, henc, -, -, htab, ⟨g0, g1, g2, g3, g4⟩, K, hK, h12, hrec, htp⟩ := hinv
  have hlen : (encode I).length = header I := by simp [encode, header]; ring
  have hhb := header_lt I
  have hrs := tableBase_lt_rs I
  have hN : 1 ≤ tableSize I := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have fr : ∀ a, a ≠ header I + 5 → a ≠ header I + 6 → σ₁.mem a = τ.mem a := by
    intro a h1 h2; rw [hm]; exact hfr a h1 h2
  have frR : ∀ a, recordStart I ≤ a → a < recordStart I + 3 * K →
      (⟨fun _ => 0, σ₁.mem⟩ : State).mem a = τ.mem a := by
    intro a h1 _; exact fr a (by omega) (by omega)
  refine ⟨K, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro addr ha; rw [fr addr (by omega) (by omega)]; exact henc addr ha
  · rw [fr _ (by omega) (by omega)]; exact g0
  · rw [fr _ (by omega) (by omega), g1]; push_cast; ring
  · rw [fr _ (by omega) (by omega)]; exact g2
  · rw [fr _ (by omega) (by omega)]; exact g3
  · rw [fr _ (by omega) (by omega)]; exact g4
  · rw [hm, h5, h12]; push_cast; ring
  · omega
  · intro k hk
    obtain ⟨b, x, w, hpw⟩ := hrec k hk
    refine ⟨b, x, w, ?_⟩
    have := pw_congr (I := I) ⟨fun _ => 0, τ.mem⟩ σ₁ hpw K (Or.inr ⟨by omega, by omega⟩)
      (fun a h1 h2 => fr a (by omega) (by omega))
    exact this
  · intro x hx
    have hlt := LM34S.loadIndex_lt I x hx
    have c0 := fr (tableBase I + 3 * loadIndex I x) (by omega) (by omega)
    have c1 := fr (tableBase I + 3 * loadIndex I x + 1) (by omega) (by omega)
    have c2 := fr (tableBase I + 3 * loadIndex I x + 2) (by omega) (by omega)
    have ht := htab x hx
    rcases hA : algTable I I.n x with _ | w
    · rw [hA] at ht; simp only at ht ⊢; rw [c0]; exact ht
    · rw [hA] at ht; simp only at ht ⊢
      obtain ⟨w', hw', ptr, hp, hpr, hpw⟩ := htp x hx ht.1
      have hww : w' = w := by rw [ht.2] at hw'; exact_mod_cast hw'.symm
      subst hww
      refine ⟨by rw [c0]; exact ht.1, by rw [c1]; exact ht.2, ptr, by rw [c2]; exact hp, hpr, ?_⟩
      exact pw_congr (I := I) ⟨fun _ => 0, τ.mem⟩ σ₁ hpw K hpr
        (fun a h1 h2 => fr a (by omega) (by omega))

lemma br_mono {m : ℕ} (I : Instance m) {S S' : ℕ} (h : S ≤ S') (σ : State)
    (hb : BacklinkReady I S σ) : BacklinkReady I S' σ := by
  obtain ⟨K, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hb
  exact ⟨K, h1, h2, h3, h4, h5, h6, h7, by omega, h9, h10⟩

lemma space_sched {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) (hedd : EDD I) (C : ℕ)
    (hC1 : Ks m + 2 ≤ C) (hC2 : 3 * m * m * 2 ^ m ≤ C) :
    ((recordStart I + 3 * Kpre I I.n + 2 * I.n : ℕ) : ℝ) ≤ scheduleSpace I C := by
  obtain ⟨_, -, h23⟩ := lemma_2_3 m hm
  obtain ⟨-, hcard, -⟩ := h23 I hn hedd
  have h1 : recordStart I + 2 * I.n ≤ baseSpace I C := by
    have := space_ok I hn
    have h2 : baseSpace I (Ks m + 2) ≤ baseSpace I C := baseSpace_mono I hC1
    unfold baseSpace at *
    have hX : I.n ≤ I.n + dmax I ^ m := by omega
    generalize I.n + dmax I ^ m = X at *
    have e : (Ks m + 2) * X = Ks m * X + 2 * X := by ring
    omega
  rw [Kpre_n]
  unfold scheduleSpace
  have hd1 : (1 : ℝ) ≤ (dmax I : ℝ) := by exact_mod_cast dmax_pos I hn
  have hlogd0 : 0 ≤ Real.log (dmax I) := Real.log_nonneg hd1
  have hE : ((dmax I : ℝ) + 1) ^ (m - 1) ≤ 2 ^ m * (dmax I : ℝ) ^ (m - 1) := by
    have h1 : ((dmax I : ℝ) + 1) ^ (m - 1) ≤ (2 * dmax I) ^ (m - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at h1
    have h2 : (2 : ℝ) ^ (m - 1) ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (m - 1) * (dmax I : ℝ) ^ (m - 1) ≤ 2 ^ m * (dmax I : ℝ) ^ (m - 1) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  generalize hX : (∑ j : Fin I.n, ((cbar I j).card : ℝ)) = x at hcard
  have hx0 : 0 ≤ x := by rw [← hX]; positivity
  have hpowm : (dmax I : ℝ) ^ (m - 1) * (dmax I : ℝ) ^ 2 = (dmax I : ℝ) ^ (m + 1) := by
    rw [← pow_add]; congr 1; omega
  have hEx : ((dmax I : ℝ) + 1) ^ (m - 1) * x ≤
      2 ^ m * m * ((dmax I : ℝ) ^ (m + 1) * (1 + Real.log (dmax I))) := by
    calc ((dmax I : ℝ) + 1) ^ (m - 1) * x ≤ (2 ^ m * (dmax I : ℝ) ^ (m - 1)) *
          (m * (dmax I : ℝ) ^ 2 * (1 + Real.log (dmax I))) :=
          mul_le_mul hE hcard hx0 (by positivity)
      _ = 2 ^ m * m * ((dmax I : ℝ) ^ (m - 1) * (dmax I : ℝ) ^ 2 * (1 + Real.log (dmax I))) := by
          ring
      _ = 2 ^ m * m * ((dmax I : ℝ) ^ (m + 1) * (1 + Real.log (dmax I))) := by rw [hpowm]
  have hC2' : (3 * m * m * 2 ^ m : ℝ) ≤ C := by exact_mod_cast hC2
  have hY : 0 ≤ (dmax I : ℝ) ^ (m + 1) * (1 + Real.log (dmax I)) := by positivity
  have h1' : ((recordStart I + 2 * I.n : ℕ) : ℝ) ≤ (baseSpace I C : ℝ) := by exact_mod_cast h1
  push_cast at h1' ⊢
  rw [hX]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have e3 : 3 * ((m : ℝ) * ((dmax I : ℝ) + 1) ^ (m - 1) * x) ≤
      (3 * m * m * 2 ^ m : ℝ) * ((dmax I : ℝ) ^ (m + 1) * (1 + Real.log (dmax I))) := by
    have := mul_le_mul_of_nonneg_left hEx (show (0 : ℝ) ≤ 3 * m by positivity)
    linarith
  have e4 := mul_le_mul_of_nonneg_right hC2' hY
  linarith

lemma S_le_word {m : ℕ} (hm : 1 ≤ m) (I : Instance m) (hn : 1 ≤ I.n) :
    recordStart I + 3 * Kpre I I.n + 2 * I.n ≤ wordBase I ^ (m + 5) := by
  obtain ⟨h1, h2, h3, h4⟩ := LM34P.wordBase_facts hm I hn
  have hrs := LM34P.recordStart_le hm I hn
  set B := wordBase I
  have hsum : ∑ j : Fin I.n, (cbar I j).card ≤ I.n * dmax I := by
    calc ∑ j : Fin I.n, (cbar I j).card ≤ ∑ _j : Fin I.n, dmax I :=
          Finset.sum_le_sum fun j _ => card_le_dmax I j
      _ = I.n * dmax I := by simp
  have hB' : (dmax I + 1) ^ (m - 1) ≤ B ^ (m - 1) := Nat.pow_le_pow_left h3 _
  have hK : Kpre I I.n ≤ B ^ (m + 2) := by
    rw [Kpre_n]
    have e1 : m * (dmax I + 1) ^ (m - 1) * ∑ j : Fin I.n, (cbar I j).card ≤
        B * B ^ (m - 1) * (B * B) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul (by omega) hB')
      exact le_trans hsum (Nat.mul_le_mul (by omega) (by omega))
    have e2 : B * B ^ (m - 1) * (B * B) = B ^ (m + 2) := by
      rw [show m + 2 = (m - 1) + 3 by omega, pow_add]; ring
    omega
  have hB2 : B ^ (m + 4) = B ^ (m + 2) * (B * B) := by
    rw [show m + 4 = (m + 2) + 2 by omega, pow_add]; ring
  have hB5 : B ^ (m + 5) = B ^ (m + 4) * B := by rw [pow_succ]
  have hBm : 1 ≤ B ^ (m + 2) := Nat.one_le_pow _ _ (by omega)
  have : 36 ≤ B * B := by nlinarith
  have e5 : 4 * B ^ (m + 2) ≤ B ^ (m + 4) := by rw [hB2]; nlinarith
  have e6 : 2 * B ^ (m + 4) ≤ B ^ (m + 5) := by rw [hB5]; nlinarith
  nlinarith

theorem lemma_3_5 :
    ∃ D : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ I : Instance m, 1 ≤ I.n → EDD I →
      (∃ τ : JobLists I, Schedule I τ ∧ algValue I ≤ onTimeWeight I τ) ∧
      ∃ S : ℕ, (S : ℝ) ≤ scheduleSpace I C ∧
        Light.Ends (limits I c S D) algorithm2BacklinkProgram 0 entry (start I)
          (timeBound I C) (fun σ₁ =>
            BacklinkReady I S σ₁ ∧ σ₁.loc 0 = (algValue I : ℤ) ∧
            Light.Ends (limits I c S D) algorithm2BacklinkProgram 0 (.call 1 [] 0) σ₁
              (C * (I.n + dmax I ^ m)) (fun σ₂ =>
                RecordsPreserved I σ₁ σ₂ ∧
                ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I S τ σ₂ ∧
                  algValue I ≤ onTimeWeight I τ)) := by
  refine ⟨2, fun m hm => ?_⟩
  obtain ⟨Cp, cp, -, hpre⟩ := pre_bl m hm
  obtain ⟨Cs, cs, -, hsetup⟩ := setup_bl m hm
  obtain ⟨Cr, cr, -, hround⟩ := round_bl m hm
  obtain ⟨Cf, cf, -, hscan⟩ := scan_bl m hm
  obtain ⟨Cx, cx, -, hext⟩ := extract_bl m hm
  refine ⟨Kt m Cp Cs Cr Cf + Ks m + 2 + 3 * m * m * 2 ^ m + Cx,
    cp + cs + cr + cf + cx + m + 5, by unfold Kt; omega, by omega, fun I hn hedd => ?_⟩
  refine ⟨LM35.exists_schedule hm I, recordStart I + 3 * Kpre I I.n + 2 * I.n,
    space_sched hm I hn hedd _ (by omega) (by omega), ?_⟩
  set C := Kt m Cp Cs Cr Cf + Ks m + 2 + 3 * m * m * 2 ^ m + Cx with hC
  set c := cp + cs + cr + cf + cx + m + 5 with hc
  set S := recordStart I + 3 * Kpre I I.n + 2 * I.n with hSdef
  set Sr := recordStart I + 3 * Kpre I I.n with hSr
  have hSw : S ≤ wordBase I ^ c := le_trans (S_le_word hm I hn)
    (Nat.pow_le_pow_right (by have := (LM34P.wordBase_facts hm I hn).2.2.2; omega) (by omega))
  have hrsS : recordStart I ≤ S := by omega
  set lim := limits I c S 2 with hlim
  let T : ℕ → ℕ := fun i =>
    if h : i < I.n then Cr * (1 + (cbar I ⟨i, h⟩).card * (dmax I + 1) ^ (m - 1)) else 0
  have h01 : Ends lim algorithm2BacklinkProgram 1 (statements ([.call 2 [] 4] ++ setupL))
      (start I) (⌊(Cp : ℝ) * I.n * (1 + Real.log I.n)⌋₊ + Cs * tableSize I) (InvB I 0) := by
    refine ends_append _ _ (ends_single (hpre c (by omega) I hn hedd S hrsS hSw)) ?_
    rintro τ ⟨h4, hB, hB1, hA, hin⟩
    have hA' : ∀ j : Fin I.n, τ.mem (header I + 16 + j.val) = (a I j : ℤ) := by
      intro j; rw [hA j, lemma_3_1 hm I hn hedd j]
    refine ends_mono (hsetup c (by omega) I hn hedd S hrsS hSw τ h4 hB hB1 hA' hin) le_rfl ?_
    rintro σ ⟨hl, h13, henc, hend, hstr, htab, h12, g0, g1, g2, g3, g4, gt⟩
    exact ⟨hl, by simpa using h13, henc, hend, hstr, htab, ⟨g0, g1, g2, g3, g4⟩, 0,
      Nat.zero_le _, by simpa using h12, fun k hk => absurd hk (by omega),
      tabP_init I σ.mem htab gt⟩
  have hloop : ∀ τ, InvB I 0 τ → Ends lim algorithm2BacklinkProgram 1
      (statements [.while (v 13 <' v 2) (statements roundL)]) τ
      ((∑ j ∈ Finset.Ico 0 I.n, ((v 13 <' v 2).cost + 1 + T j)) + ((v 13 <' v 2).cost + 1))
      (InvB I I.n) := by
    intro τ hτ
    refine ends_single (ends_while_count _ _ I.n (InvB I) T ?_ ?_ ?_ 0 τ (Nat.zero_le _) hτ)
    · intro i σ _ _; simp
    · rintro i σ _ ⟨hl, h13, -⟩
      simp [h13, hl.2.1]
    · rintro i σ hi ⟨hl, h13, hin, hA, hQ, htab, ⟨g0, g1, g2, g3, g4⟩, K, hK, h12, hrec, htp⟩
      have hKr : Kr I i = m * (cbar I ⟨i, hi⟩).card * (dmax I + 1) ^ (m - 1) := by
        simp [Kr, hi]
      have hcap : recordStart I + 3 * (K + m * (cbar I ⟨i, hi⟩).card * (dmax I + 1) ^ (m - 1))
          ≤ S := by
        have h1 := Kpre_succ I i
        have h2 := Kpre_mono I (show i + 1 ≤ I.n by omega)
        omega
      have := hround c (by omega) I hn hedd S hrsS hSw i hi K hcap σ hl h13 hin hA hQ htab h12
        hrec htp
      simp only [T, dif_pos hi]
      refine ends_mono this le_rfl ?_
      rintro τ ⟨hl', h13', hin', hA', hQ', htab', hfr, K', hK', h12', hrec', htp'⟩
      have h1 := Kpre_succ I i
      refine ⟨hl', h13', hin', hA', hQ', htab', ⟨?_, ?_, ?_, ?_, ?_⟩, K', by omega, h12', hrec',
        htp'⟩
      · rw [hfr _ (by omega)]; exact g0
      · rw [hfr _ (by omega)]; exact g1
      · rw [hfr _ (by omega)]; exact g2
      · rw [hfr _ (by omega)]; exact g3
      · rw [hfr _ (by omega)]; exact g4
  have h012 := ends_append _ _ h01 hloop
  have hall := ends_append _ _ h012 (fun τ (hτ : InvB I I.n τ) =>
    ends_mono (hscan c (by omega) I hn hedd S hrsS hSw τ hτ.1.2.2.1 hτ.1.2.2.2.2.2.2.2.1
      hτ.1.2.2.2.2.2.2.2.2.1 hτ.2.2.2.2.2.1) le_rfl
      (Q' := fun τ' => τ'.loc 0 = (algValue I : ℤ) ∧
        ∀ σ₁ : State, σ₁.mem = τ'.mem → BacklinkReady I Sr σ₁)
      (fun τ' h => ⟨h.1, fun σ₁ hm => ready_of I Sr τ τ' hτ le_rfl h.2.1 h.2.2 σ₁ hm⟩))
  have hall' : Ends lim algorithm2BacklinkProgram 1 (algorithmBody true) (start I)
      (⌊(Cp : ℝ) * I.n * (1 + Real.log I.n)⌋₊ + Cs * tableSize I +
        ((∑ j ∈ Finset.Ico 0 I.n, ((v 13 <' v 2).cost + 1 + T j)) + ((v 13 <' v 2).cost + 1)) +
        Cf * tableSize I) (fun τ' => τ'.loc 0 = (algValue I : ℤ) ∧
        ∀ σ₁ : State, σ₁.mem = τ'.mem → BacklinkReady I Sr σ₁) := by
    rw [body_split]; exact hall
  have hent := ends_entry (P := algorithm2BacklinkProgram) (σ := start I)
    (Q := fun σ₁ => BacklinkReady I S σ₁ ∧ σ₁.loc 0 = (algValue I : ℤ) ∧
            Light.Ends lim algorithm2BacklinkProgram 0 (.call 1 [] 0) σ₁
              (C * (I.n + dmax I ^ m)) (fun σ₂ =>
                RecordsPreserved I σ₁ σ₂ ∧
                ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I S τ σ₂ ∧
                  algValue I ≤ onTimeWeight I τ))
    (by rfl) (by simp [hlim, limits]) hall' (by
      rintro τ' ⟨h0, hbr⟩
      have hbr1 := hbr ⟨Function.update (start I).loc 0 (τ'.loc 0), τ'.mem⟩ rfl
      refine ⟨br_mono I (by omega) _ hbr1, by simp [h0], ?_⟩
      refine ends_mono (hext c (by omega) I hn Sr S (by omega) hSw _ hbr1) ?_ (fun _ h => h)
      exact Nat.mul_le_mul_right _ (by omega))
  refine ends_mono hent ?_ (fun _ h => h)
  refine le_trans ?_ (le_trans (time_ok m hm Cp Cs Cr Cf I hn hedd) (timeBound_mono I (by omega)))
  have hcost : (v 13 <' v 2).cost + 1 = 4 := rfl
  rw [hcost]
  have hsplit : (∑ j ∈ Finset.Ico 0 I.n, (4 + T j)) =
      ∑ j : Fin I.n, (4 + Cr * (1 + (cbar I j).card * (dmax I + 1) ^ (m - 1))) := by
    rw [← sum_dite]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < I.n := (Finset.mem_Ico.1 hi).2
    simp [T, hi']
  rw [hsplit]

end LawlerCompress.LM35F

end -- Solutions.WIP_LM35B_F

open LawlerCompress.TardyJobs in
theorem solution :
    ∃ D : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ C c : ℕ, 0 < C ∧ 0 < c ∧
    ∀ I : Instance m, 1 ≤ I.n → EDD I →
      (∃ τ : JobLists I, Schedule I τ ∧ algValue I ≤ onTimeWeight I τ) ∧
      ∃ S : ℕ, (S : ℝ) ≤ scheduleSpace I C ∧
        Light.Ends (limits I c S D) algorithm2BacklinkProgram 0 entry (start I)
          (timeBound I C) (fun σ₁ =>
            BacklinkReady I S σ₁ ∧ σ₁.loc 0 = (algValue I : ℤ) ∧
            Light.Ends (limits I c S D) algorithm2BacklinkProgram 0 (.call 1 [] 0) σ₁
              (C * (I.n + dmax I ^ m)) (fun σ₂ =>
                RecordsPreserved I σ₁ σ₂ ∧
                ∃ τ : JobLists I, Schedule I τ ∧ OutputSchedule I S τ σ₂ ∧
                  algValue I ≤ onTimeWeight I τ)) :=
  LawlerCompress.LM35F.lemma_3_5
