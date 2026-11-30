-- Prove2me | solution 1 for SignFreeOracle.OTMKit.otm_of_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:10:04.141311+00:00
-- url     : https://prove2.me/submissions/90ae9641-0e87-44f1-89e4-e5351ebec5e3

import Mathlib
import Definitions.hex_23.hex_d0.Def_OAIQWRHT004
import Definitions.hex_21.hex_d2.Def_QAdvFew_PoQOracle_OTM


section

namespace OAI

section OAICompat434
theorem dite_eq_left {α : Sort _} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : p) :
    (if hp : p then a hp else b hp) = a h := dif_pos h
theorem dite_eq_right {α : Sort _} {p : Prop} {_ : Decidable p} {a : p → α} {b : ¬p → α} (h : ¬p) :
    (if hp : p then a hp else b hp) = b h := dif_neg h
end OAICompat434

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime
open Turing

lemma exec_add {α : Type*} (step : α → Option α) (s t : ℕ) (a : α) :
    exec step (s+t) a = (exec step s a).bind (exec step t) := by
  induction s generalizing a with
  | zero => simp [exec]
  | succ s ih =>
    simp only [Nat.succ_add,exec,ih,Option.bind_assoc]

lemma exec_trans {α : Type*} {step : α → Option α} {s t : ℕ} {a b c : α}
    (h : exec step s a = some b) (h' : exec step t b = some c) :
    exec step (s+t) a = some c := by rw [exec_add,h,Option.bind_some,h']

lemma exec_positive_congr {α : Type*} {step : α → Option α} {t : ℕ} (ht : 0<t)
    {a b : α} (h : step a = step b) : exec step t a = exec step t b := by
  cases t with
  | zero => omega
  | succ t => simp only [exec,h]

namespace OneToZero
variable {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]

theorem statement_time (M : Λ → TM1.Stmt Γ Λ σ) (q : TM1.Stmt Γ Λ σ) (v : σ) (T : Tape Γ) :
    ∃ t, 0<t ∧ t ≤ weight q ∧
      exec (TM0.step (TM1to0.tr M)) t ⟨(some q,v),T⟩ =
        some (TM1to0.trCfg M (TM1.stepAux q v T)) := by
  induction q generalizing v T with
  | move d q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih v (T.move d)
    refine ⟨t+1,by omega,by simpa [weight] using Nat.add_le_add_right hb 1,?_⟩
    simpa only [exec,TM0.step,TM1to0.tr,TM1to0.trAux,
      Option.map_some,Option.bind_some,TM1.stepAux] using he
  | write f q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih v (T.write (f T.head v))
    refine ⟨t+1,by omega,by simpa [weight] using Nat.add_le_add_right hb 1,?_⟩
    simpa only [exec,TM0.step,TM1to0.tr,TM1to0.trAux,
      Option.map_some,Option.bind_some,TM1.stepAux] using he
  | load f q ih =>
    obtain ⟨t,ht,hb,he⟩ := ih (f T.head v) T
    refine ⟨t,ht,by simp only [weight]; omega,?_⟩
    rw [exec_positive_congr ht (by rfl : TM0.step (TM1to0.tr M)
      ⟨(some (.load f q),v),T⟩ = TM0.step (TM1to0.tr M) ⟨(some q,f T.head v),T⟩)]
    exact he
  | branch f q r ihq ihr =>
    cases hh : f T.head v with
    | false =>
      obtain ⟨t,ht,hb,he⟩ := ihr v T
      refine ⟨t,ht,by simp only [weight]; omega,?_⟩
      rw [exec_positive_congr ht (by simp only [TM0.step,TM1to0.tr,TM1to0.trAux,hh,Bool.cond_false] :
        TM0.step (TM1to0.tr M) ⟨(some (.branch f q r),v),T⟩ =
        TM0.step (TM1to0.tr M) ⟨(some r,v),T⟩)]
      simpa [TM1.stepAux,hh] using he
    | true =>
      obtain ⟨t,ht,hb,he⟩ := ihq v T
      refine ⟨t,ht,by simp only [weight]; omega,?_⟩
      rw [exec_positive_congr ht (by simp only [TM0.step,TM1to0.tr,TM1to0.trAux,hh,Bool.cond_true] :
        TM0.step (TM1to0.tr M) ⟨(some (.branch f q r),v),T⟩ =
        TM0.step (TM1to0.tr M) ⟨(some q,v),T⟩)]
      simpa [TM1.stepAux,hh] using he
  | goto f =>
    refine ⟨1,by omega,by simp [weight],?_⟩
    simp [exec,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]
  | halt =>
    refine ⟨1,by omega,by simp [weight],?_⟩
    simp [exec,TM0.step,TM1to0.tr,TM1to0.trAux,TM1.stepAux,TM1to0.trCfg,Tape.write_self]

theorem execution_time (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hs : TM1.Supports M S) (C : ℕ) (hC : ∀ l ∈ S, weight (M l) ≤ C)
    (t : ℕ) (a b : TM1.Cfg Γ Λ σ) (ha : a.l ∈ Finset.insertNone S)
    (hr : exec (TM1.step M) t a = some b) :
    ∃ u ≤ C*t, exec (TM0.step (TM1to0.tr M)) u (TM1to0.trCfg M a) =
      some (TM1to0.trCfg M b) := by
  induction t generalizing a with
  | zero =>
    simp only [exec,Option.some.injEq] at hr
    subst b
    exact ⟨0, by omega, rfl⟩
  | succ t ih =>
    obtain ⟨l,v,T⟩ := a
    cases l with
    | none => simp [exec,TM1.step] at hr
    | some l =>
      have hl : l ∈ S := Finset.some_mem_insertNone.mp ha
      have hnext : (TM1.stepAux (M l) v T).l ∈ Finset.insertNone S :=
        TM1.step_supports M hs (by rfl) ha
      change exec (TM1.step M) t (TM1.stepAux (M l) v T) = some b at hr
      obtain ⟨u,hu,he⟩ := ih _ hnext hr
      obtain ⟨v',_,hv',hv⟩ := statement_time M (M l) v T
      refine ⟨v'+u,?_,exec_trans hv he⟩
      have := hC l hl
      linarith

end OneToZero
end RationalHitting.TMTime

namespace RationalHitting.StackLanguage
open Turing
open RationalHitting.TMTime
variable {K : Type} [DecidableEq K]

theorem eval_compiles {p : Program K} {s v : Store K} {t : ℕ}
    (h : Eval p s v t) (main : Program K) (ps : List (Program K)) :
    exec (TM2.step (machine main)) t (cfg (p::ps) s) = some (cfg ps v) := by
  induction h generalizing ps with
  | skip s => rfl
  | push k b s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | drop k s => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump]
  | transfer a b s =>
    cases hh : s a with
    | nil => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
    | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,transfer,hh]
  | @seq p q s u v t w hp hq ihp ihq =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.seq p q::ps) s) =
        some (cfg (p::q::ps) s) := by rfl
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (q::ps)) (ihq ps))
  | @branchNone k p q r s v t hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (p::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchFalse k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (q::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @branchTrue k p q r s v t ls hh h ih =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.branch k p q r::ps) s) =
        some (cfg (r::ps) s) := by simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
    exact exec_trans h₁ (ih ps)
  | @whileNil k p s hh =>
    simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hh]
  | @whileCons k p s u v t w hh hp hw ihp ihw =>
    have h₁ : exec (TM2.step (machine main)) 1 (cfg (.loop k p::ps) s) =
        some (cfg (p::.loop k p::ps) s) := by
      cases hv : s k with
      | nil => exact (hh hv).elim
      | cons x xs => simp [exec,cfg,machine,instruction,TM2.step,TM2.stepAux,jump,hv]
    simpa only [Nat.add_assoc] using exec_trans h₁ (exec_trans (ihp (.loop k p::ps)) (ihw ps))

lemma root_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) : successors (p::ps) ⊆ S := by
  cases p with
  | skip | push k b | drop k | transfer a b => simpa [successors] using hs (exit_mem _ _)
  | seq a b => simpa [successors] using hs (by simp [locations])
  | branch k a b c =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations]),hs (by simp [locations])⟩
  | loop k a =>
    simp only [successors,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hs (by simp [locations]),hs (by simp [locations])⟩

lemma locations_closed (p : Program K) (ps : List (Program K)) (S : Finset (List (Program K)))
    (hs : locations p ps ⊆ S) (hk : successors ps ⊆ S) :
    ∀ l ∈ locations p ps, successors l ⊆ S := by
  induction p generalizing ps S with
  | skip | push k b | drop k | transfer a b =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact root_closed _ _ _ hs
    · exact hk
  | seq a b iha ihb =>
    have hb : locations b ps ⊆ S := fun l hl => hs (by simp [locations,hl])
    have ha : locations a (b::ps) ⊆ S := fun l hl => hs (by simp [locations,hl])
    have hb' := ihb ps S hb hk
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|hl|hl
    · exact root_closed _ _ _ hs
    · exact iha (b::ps) S ha (hb' _ (entry_mem b ps)) l hl
    · exact hb' l hl
  | branch k a b c iha ihb ihc =>
    intro l hl
    simp only [locations,Finset.mem_insert,Finset.mem_union] at hl
    rcases hl with rfl|(hl|hl)|hl
    · exact root_closed _ _ _ hs
    · exact iha ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihb ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
    · exact ihc ps S (fun x hx => hs (by simp [locations,hx])) hk l hl
  | loop k a ih =>
    intro l hl
    simp only [locations,Finset.mem_insert] at hl
    rcases hl with rfl|rfl|hl
    · exact root_closed _ _ _ hs
    · exact hk
    · exact ih _ S (fun x hx => hs (by simp [locations,hx])) (root_closed _ _ _ hs) l hl

lemma instruction_supported (S : Finset (Labels K)) (ps : List (Program K))
    (h : ∀ q ∈ successors ps, some q ∈ S) : TM2.SupportsStmt S (instruction ps) := by
  cases ps with
  | nil => trivial
  | cons p ps =>
    cases p <;> simp only [instruction,TM2.SupportsStmt,jump,successors,
      Finset.mem_insert,Finset.mem_singleton] at * <;> aesop

theorem machine_supported (p : Program K) : TM2.Supports (machine p) (support p) := by
  constructor
  · exact Finset.mem_insert_self _ _
  · intro q hq
    simp only [support,Finset.mem_insert,Finset.mem_image] at hq
    rcases hq with rfl|⟨ps,hps,rfl⟩
    · simp only [machine,jump,TM2.SupportsStmt]
      intro v
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨[p],entry_mem p [],rfl⟩)
    · apply instruction_supported
      intro qs hqs
      have hh := locations_closed p [] (locations p []) (fun _ h => h)
        (by simp [successors]) ps hps hqs
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨qs,hh,rfl⟩)

theorem complete_run {p : Program K} {s v : Store K} {t : ℕ} (h : Eval p s v t) :
    exec (TM2.step (machine p)) (t+2) ⟨some none,none,s⟩ = some ⟨none,none,v⟩ := by
  have he : exec (TM2.step (machine p)) 1 ⟨some none,none,s⟩ = some (cfg [p] s) := rfl
  have hf : exec (TM2.step (machine p)) 1 (cfg [] v) = some ⟨none,none,v⟩ := rfl
  simpa only [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    exec_trans he (exec_trans (eval_compiles h p []) hf)

end RationalHitting.StackLanguage

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.StackToOne
open Turing Turing.TM2to1
open TM2to1.Λ'
open Function
variable {K : Type*} {Γ : K → Type*} {Λ σ : Type*}
variable [DecidableEq K] (M : Λ → TM2.Stmt Γ Λ σ)

lemma go_time {k} (o q v) {S : List (Γ k)} {L : ListBlank (∀ k, Option (Γ k))}
    (hL : L.map (proj k) = ListBlank.mk (S.map some).reverse) (n) (H : n ≤ S.length) :
    exec (TM1.step (tr M)) n ⟨some (go k o q), v, Tape.mk' ∅ (addBottom L)⟩ =
      some ⟨some (go k o q),v,(Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply exec_trans (ih (by omega))
    simp only [exec,TM1.step,Option.bind_some,TM1.stepAux,tr,
      Tape.mk'_nth_nat,Tape.move_right_n_head,addBottom_nth_snd]
    rw [stk_nth_val _ hL,List.getElem?_eq_getElem (by simpa using H)]
    simp only [Option.isNone_some,Bool.cond_false]
    rw [iterate_succ_apply']

lemma return_time {q v} {L : ListBlank (∀ k, Option (Γ k))} (n : ℕ) :
    exec (TM1.step (tr M)) n
      ⟨some (ret q), v, (Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ =
      some ⟨some (ret q),v,Tape.mk' ∅ (addBottom L)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : TM1.step (tr M)
        ⟨some (ret q),v,(Tape.move Dir.right)^[n+1] (Tape.mk' ∅ (addBottom L))⟩ =
        some ⟨some (ret q),v,(Tape.move Dir.right)^[n] (Tape.mk' ∅ (addBottom L))⟩ := by
      simp only [TM1.step]
      congr 1
      rw [tr,TM1.stepAux,Tape.move_right_n_head,Tape.mk'_nth_nat,
        addBottom_nth_succ_fst,TM1.stepAux,iterate_succ',Function.comp_apply,Tape.move_right_left]
      rfl
    rw [exec,hstep,Option.bind_some]
    exact ih

lemma stackWeight_run.{v_1, v_2, v_3, v_4} {K : Type v_1}
  {Γ : K → Type v_2} {Λ : Type v_3} {σ : Type v_4} [DecidableEq K] {k : K}
  (o : Turing.TM2to1.StAct K Γ σ k) (q : Turing.TM2.Stmt Γ Λ σ) :
  RationalHitting.TMTime.StackToOne.stackWeight (Turing.TM2to1.stRun o q) =
    RationalHitting.TMTime.StackToOne.stackWeight q + 1 := by cases o <;> rfl

lemma stWrite_length.{v_1, v_2, v_4} {K : Type v_1} {Γ : K → Type v_2}
  {σ : Type v_4} [DecidableEq K] {k : K} (o : Turing.TM2to1.StAct K Γ σ k) (v : σ)
  (l : List (Γ k)) : (Turing.TM2to1.stWrite v l o).length ≤ l.length + 1 := by
  cases o <;> simp [stWrite,List.length_tail] ; omega

lemma updated_length {k : K} (o : StAct K Γ σ k) (v : σ)
    (S : ∀ k, List (Γ k)) (L : ℕ) (hS : ∀ k, (S k).length ≤ L) :
    ∀ j, (update S k (stWrite v (S k) o) j).length ≤ L+1 := by
  intro j
  by_cases h : j = k
  · subst j
    rw [Function.update_self]
    exact (stWrite_length o v (S k)).trans (Nat.add_le_add_right (hS k) 1)
  · rw [Function.update_of_ne h]
    exact (hS j).trans (by omega)

theorem continuation_time (q : TM2.Stmt Γ Λ σ) (v : σ)
    (S : ∀ k, List (Γ k)) (T : ListBlank (∀ k, Option (Γ k))) (L : ℕ)
    (hT : ∀ k, T.map (proj k) = ListBlank.mk ((S k).map some).reverse)
    (hS : ∀ k, (S k).length ≤ L) :
    ∃ u b, u ≤ stackWeight q*(2*(L+stackWeight q)+3) ∧
      TrCfg (TM2.stepAux q v S) b ∧
      exec (TM1.step (tr M)) u (TM1.stepAux (trNormal q) v (Tape.mk' ∅ (addBottom T))) = some b := by
  induction q using stmtStRec generalizing v S T L with
  | run k o q ih =>
    have hg := go_time M o q v (hT k) (S k).length le_rfl
    obtain ⟨T',hT',hact⟩ := tr_respects_aux₂ (Λ := Λ) hT o
    have hactStep : exec (TM1.step (tr M)) 1
        ⟨some (go k o q),v,(Tape.move Dir.right)^[(S k).length] (Tape.mk' ∅ (addBottom T))⟩ =
        some ⟨some (ret q),stVar v (S k) o,
          (Tape.move Dir.right)^[(stWrite v (S k) o).length] (Tape.mk' ∅ (addBottom T'))⟩ := by
      simp only [exec,TM1.step,Option.bind_some,tr,TM1.stepAux,
        Tape.move_right_n_head,Tape.mk'_nth_nat,addBottom_nth_snd,
        stk_nth_val _ (hT k),List.getElem?_eq_none (le_of_eq List.length_reverse),
        Option.isNone_none,Bool.cond_true]
      rw [hact]
      simp only [TM1.stepAux,Function.update_self]
    have hr := return_time M (q := q) (v := stVar v (S k) o) (L := T') (stWrite v (S k) o).length
    obtain ⟨u,b,hu,hb,he⟩ := ih _ _ _ (L+1) hT' (updated_length o v S L hS)
    refine ⟨(S k).length+1+(stWrite v (S k) o).length+1+u,b,?_,?_,?_⟩
    · rw [stackWeight_run]
      have hl := hS k
      have hs := stWrite_length o v (S k)
      linarith
    · simpa only [step_run] using hb
    · simp only [trNormal_run,TM1.stepAux]
      rw [show (S k).length+1+(stWrite v (S k) o).length+1+u =
        (S k).length+1+(stWrite v (S k) o).length+(1+u) by omega]
      apply exec_trans (exec_trans (exec_trans hg hactStep) hr)
      change exec (TM1.step (tr M)) (1+u) _ = some b
      rw [exec_add]
      simpa only [exec,TM1.step,Option.bind_some,exec_zero,tr,TM1.stepAux,
        Tape.mk'_head,addBottom_head_fst,Bool.cond_true] using he
  | load f q ih => simpa only [TM2.stepAux,trNormal,TM1.stepAux,stackWeight] using ih (f v) S T L hT hS
  | branch f q r iq ir =>
    cases hh : f v with
    | false =>
      obtain ⟨u,b,hu,hb,he⟩ := ir v S T L hT hS
      refine ⟨u,b,?_,?_,?_⟩
      · simp only [stackWeight]
        apply hu.trans
        exact Nat.mul_le_mul (Nat.le_max_right _ _) (by omega)
      · simpa [TM2.stepAux,hh] using hb
      · simpa [trNormal,TM1.stepAux,hh] using he
    | true =>
      obtain ⟨u,b,hu,hb,he⟩ := iq v S T L hT hS
      refine ⟨u,b,?_,?_,?_⟩
      · simp only [stackWeight]
        apply hu.trans
        exact Nat.mul_le_mul (Nat.le_max_left _ _) (by omega)
      · simpa [TM2.stepAux,hh] using hb
      · simpa [trNormal,TM1.stepAux,hh] using he
  | goto f => exact ⟨0,_,by simp [stackWeight],TrCfg.mk T hT,rfl⟩
  | halt => exact ⟨0,_,by simp [stackWeight],TrCfg.mk T hT,rfl⟩

lemma statement_length (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (L : ℕ) (hS : ∀ k, (S k).length ≤ L) :
    ∀ k, ((TM2.stepAux q v S).stk k).length ≤ L+stackWeight q := by
  induction q using stmtStRec generalizing v S L with
  | run k o q ih =>
    rw [step_run,stackWeight_run]
    intro j
    exact (ih _ _ (L+1) (updated_length o v S L hS) j).trans_eq (by omega)
  | load f q ih => exact ih (f v) S L hS
  | branch f q r iq ir =>
    cases hh : f v with
    | false =>
      simp only [TM2.stepAux,hh,Bool.cond_false,stackWeight]
      exact fun j => (ir v S L hS j).trans (by omega)
    | true =>
      simp only [TM2.stepAux,hh,Bool.cond_true,stackWeight]
      exact fun j => (iq v S L hS j).trans (by omega)
  | goto => simpa [TM2.stepAux,stackWeight] using hS
  | halt => simpa [TM2.stepAux,stackWeight] using hS

theorem step_time (l : Λ) (v : σ) (S : ∀ k, List (Γ k))
    (a : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (L C : ℕ)
    (ha : TrCfg ⟨some l,v,S⟩ a) (hS : ∀ k, (S k).length ≤ L)
    (hC : stackWeight (M l)+1 ≤ C) :
    ∃ u b, u ≤ C*(2*(L+C)+4) ∧ TrCfg (TM2.stepAux (M l) v S) b ∧
      exec (TM1.step (tr M)) u a = some b := by
  obtain ⟨T,hT⟩ := ha
  obtain ⟨u,b,hu,hb,he⟩ := continuation_time M (M l) v S T L hT hS
  refine ⟨u+1,b,?_,hb,?_⟩
  · have hm : 2*(L+stackWeight (M l))+3 ≤ 2*(L+C)+4 := by omega
    have hm' : stackWeight (M l)*(2*(L+stackWeight (M l))+3) ≤
        stackWeight (M l)*(2*(L+C)+4) := Nat.mul_le_mul_left _ hm
    calc u+1 ≤ (stackWeight (M l)+1)*(2*(L+C)+4) := by linarith
         _ ≤ _ := Nat.mul_le_mul_right _ hC
  · simpa only [exec,TM1.step,tr,Option.map_some,Option.bind_some] using he

theorem execution_time [Inhabited Λ] (F : Finset Λ) (hF : TM2.Supports M F)
    (C : ℕ) (hC : ∀ l ∈ F, stackWeight (M l)+1 ≤ C)
    (t : ℕ) (a b : TM2.Cfg Γ Λ σ)
    (a' : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ) (L : ℕ)
    (ha : a.l ∈ Finset.insertNone F) (hS : ∀ k, (a.stk k).length ≤ L)
    (htr : TrCfg a a') (hr : exec (TM2.step M) t a = some b) :
    ∃ u b', u ≤ C*t*(2*(L+C*t)+4) ∧ TrCfg b b' ∧
      exec (TM1.step (tr M)) u a' = some b' := by
  induction t generalizing L a a' with
  | zero =>
    simp only [exec,Option.some.injEq] at hr
    subst b
    exact ⟨0,a',by omega,htr,rfl⟩
  | succ t ih =>
    obtain ⟨l,v,S⟩ := a
    cases l with
    | none => simp [exec,TM2.step] at hr
    | some l =>
      have hl := Finset.some_mem_insertNone.mp ha
      obtain ⟨u₀,c',hu₀,hc',he₀⟩ := step_time M l v S a' L C htr hS (hC l hl)
      have hnext : (TM2.stepAux (M l) v S).l ∈ Finset.insertNone F :=
        TM2.step_supports M hF (by rfl) ha
      have hlen : ∀ k, ((TM2.stepAux (M l) v S).stk k).length ≤ L+C := by
        intro k
        exact (statement_length (M l) v S L hS k).trans (by have := hC l hl; omega)
      change exec (TM2.step M) t (TM2.stepAux (M l) v S) = some b at hr
      obtain ⟨u,b',hu,hb',he⟩ := ih _ _ (L+C) hnext hlen hc' hr
      refine ⟨u₀+u,b',?_,hb',exec_trans he₀ he⟩
      have hu₀' : u₀ ≤ C*(2*(L+C*(t+1))+4) := by
        apply hu₀.trans
        apply Nat.mul_le_mul_left
        have : C ≤ C*(t+1) := by simpa using Nat.mul_le_mul_left C (show 1 ≤ t+1 by omega)
        omega
      have hu' : u ≤ C*t*(2*(L+C*(t+1))+4) := by
        convert hu using 1 ; ring
      calc u₀+u ≤ C*(2*(L+C*(t+1))+4)+C*t*(2*(L+C*(t+1))+4) := Nat.add_le_add hu₀' hu'
           _ = _ := by ring

theorem halts (a : TM2.Cfg Γ Λ σ) (a' : TM1.Cfg (Γ' K Γ) (Λ' K Γ Λ σ) σ)
    (htr : TrCfg a a') (ha : TM2.step M a = none) : TM1.step (tr M) a' = none := by
  obtain ⟨l,v,S⟩ := a
  cases l with
  | none => cases htr; rfl
  | some l => simp [TM2.step] at ha

end RationalHitting.TMTime.StackToOne

namespace RationalHitting.TMTime.FiniteStates
open Turing
variable {Γ Λ : Type*} [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ]

lemma stateDecode_encode (S : Finset Λ) (q : Λ) (hq : q∈S) :
    stateDecode S (stateEncode S q)=q := by
  by_cases h : q=default
  · simp [stateEncode,stateDecode,h]
  · simp [stateEncode,stateDecode,h,hq]

lemma step_cfg (M : TM0.Machine Γ Λ) (S : Finset Λ) (a : TM0.Cfg Γ Λ) (ha : a.q∈S) :
    TM0.step (machine M S) (cfg S a) = (TM0.step M a).map (cfg S) := by
  rcases a with ⟨q,T⟩
  simp only [TM0.step,machine,cfg,stateDecode_encode S q ha,Option.map_map]
  rfl

lemma execution (M : TM0.Machine Γ Λ) (S : Finset Λ) (hs : TM0.Supports M (S : Set Λ))
    (t : ℕ) (a b : TM0.Cfg Γ Λ) (ha : a.q∈S)
    (hr : exec (TM0.step M) t a=some b) :
    exec (TM0.step (machine M S)) t (cfg S a)=some (cfg S b) := by
  induction t generalizing a with
  | zero => simpa [exec] using congrArg (Option.map (cfg S)) hr
  | succ t ih =>
    cases he : TM0.step M a with
    | none => simp [exec,he] at hr
    | some c =>
      have hc : c.q∈S := TM0.step_supports M hs he ha
      have hr' : exec (TM0.step M) t c=some b := by simpa [exec,he] using hr
      simp only [exec,step_cfg M S a ha,he,Option.map_some,Option.bind_some]
      exact ih c hc hr'

lemma run_support.{v_1, v_2} {Γ : Type v_1} {Λ : Type v_2}
  [Inhabited Γ] [Inhabited Λ] [DecidableEq Λ] (M : Turing.TM0.Machine Γ Λ) (S : Finset Λ)
  (hs : Turing.TM0.Supports M ↑S) (t : ℕ) (a b : Turing.TM0.Cfg Γ Λ) (ha : a.q ∈ S)
  (hr : RationalHitting.TMTime.exec (Turing.TM0.step M) t a = some b) : b.q ∈ S := by
  induction t generalizing a with
  | zero => simp only [exec,Option.some.injEq] at hr; subst b; exact ha
  | succ t ih =>
    cases he : TM0.step M a with
    | none => simp [exec,he] at hr
    | some c => exact ih c (TM0.step_supports M hs he ha) (by simpa [exec,he] using hr)

theorem finite_machine (M : TM0.Machine Γ Λ) (S : Finset Λ)
    (hs : TM0.Supports M (S : Set Λ)) :
    ∃ (m : ℕ) (G : TM0.Machine Γ (Fin (m+1))), ∀ (l : List Γ) (t : ℕ) (a : TM0.Cfg Γ Λ),
      exec (TM0.step M) t (TM0.init l)=some a → TM0.step M a=none →
      ∃ b : TM0.Cfg Γ (Fin (m+1)), exec (TM0.step G) t (TM0.init l)=some b ∧
        TM0.step G b=none ∧ b.Tape=a.Tape := by
  refine ⟨Fintype.card ↥S,machine M S,?_⟩
  intro l t a hr hh
  have hi : (TM0.init l).q∈S := hs.1
  refine ⟨cfg S a,?_,?_,rfl⟩
  · simpa only [cfg_init] using execution M S hs t (TM0.init l) a hi hr
  · rw [step_cfg M S a (run_support M S hs t _ _ hi hr),hh,Option.map_none]

end RationalHitting.TMTime.FiniteStates

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.StackLanguage.Compiler
open Turing RationalHitting.TMTime
open scoped BigOperators
variable {K : Type} [DecidableEq K]

lemma stackConstant_bound (p : Program K) (l : Labels K) (hl : l∈support p) :
    StackToOne.stackWeight (machine p l)+1 ≤ stackConstant p := by
  have hh : StackToOne.stackWeight (machine p l)+1 ≤ ∑ j ∈ support p, (StackToOne.stackWeight (machine p j)+1) :=
    Finset.single_le_sum (f:=fun j => StackToOne.stackWeight (machine p j)+1) (fun _ _ => Nat.zero_le _) hl
  unfold stackConstant
  omega

lemma tapeSupported (p : Program K) :
    TM1.Supports (TM2to1.tr (machine p)) (tapeSupport p) :=
  TM2to1.tr_supports (machine p) (machine_supported p)

end RationalHitting.StackLanguage.Compiler

namespace RationalHitting.TMTime.Alphabet
open Turing
open TM1 TM1to1
variable {Γ Λ σ : Type*} [Inhabited Γ]
variable {n : ℕ} (enc : Γ → List.Vector Bool n) (dec : List.Vector Bool n → Γ)
variable (enc0 : enc default = List.Vector.replicate n false)
variable (encdec : ∀ a, dec (enc a) = a)

include encdec

theorem continuation_time (M : Λ → TM1.Stmt Γ Λ σ) (q : TM1.Stmt Γ Λ σ)
    (v : σ) (L R : ListBlank Γ) :
    ∃ t ≤ writesWeight q,
      exec (TM1.step (TM1to1.tr enc dec M)) t
        (TM1.stepAux (TM1to1.trNormal dec q) v (TM1to1.trTape' enc0 L R)) =
        some (TM1to1.trCfg enc enc0 (TM1.stepAux q v (Tape.mk' L R))) := by
  induction q generalizing v L R with
  | move d q ih =>
    cases d <;>
      simp only [trNormal,stepAux_move,stepAux,Tape.move_left_mk',Tape.move_right_mk',
        trTape'_move_left enc0,trTape'_move_right enc0,writesWeight] <;> apply ih
  | write f q ih =>
    simp only [trNormal,stepAux_read dec enc0 encdec,stepAux]
    obtain ⟨a,R,rfl⟩ := R.exists_cons
    obtain ⟨t,ht,he⟩ := ih v L (R.cons (f a v))
    refine ⟨t+1,by simpa [writesWeight] using Nat.add_le_add_right ht 1,?_⟩
    rw [exec]
    simp only [TM1.step,Option.bind_some,TM1to1.tr,Tape.mk'_head,ListBlank.head_cons,
      stepAux_write,stepAux_move,trTape'_move_left enc0,ListBlank.head_cons,
      ListBlank.tail_cons]
    simpa only [Tape.write_mk',trTape_mk',ListBlank.cons_head_tail,ListBlank.tail_cons] using he
  | load f q ih =>
    simp only [trNormal,stepAux_read dec enc0 encdec,stepAux,Tape.mk'_head,writesWeight]
    apply ih
  | branch p q r ihq ihr =>
    simp only [trNormal,stepAux_read dec enc0 encdec,stepAux,Tape.mk'_head]
    cases h : p R.head v with
    | false =>
      simp only [Bool.cond_false]
      obtain ⟨t,ht,he⟩ := ihr v L R
      exact ⟨t,ht.trans (Nat.le_max_right _ _),he⟩
    | true =>
      simp only [Bool.cond_true]
      obtain ⟨t,ht,he⟩ := ihq v L R
      exact ⟨t,ht.trans (Nat.le_max_left _ _),he⟩
  | goto f =>
    refine ⟨0,by simp [writesWeight],?_⟩
    simp only [exec,trNormal,stepAux_read dec enc0 encdec,stepAux,trCfg,trTape_mk',Option.map_some,Tape.mk'_head]
  | halt =>
    refine ⟨0,by simp [writesWeight],?_⟩
    simp only [exec,trNormal,stepAux,trCfg,trTape_mk',Option.map_none]

theorem execution_time [Inhabited Λ] (M : Λ → TM1.Stmt Γ Λ σ) (S : Finset Λ)
    (hs : TM1.Supports M S) (C : ℕ) (hC : ∀ l ∈ S, writesWeight (M l)+1 ≤ C)
    (t : ℕ) (a b : TM1.Cfg Γ Λ σ) (ha : a.l ∈ Finset.insertNone S)
    (hr : exec (TM1.step M) t a = some b) :
    ∃ u ≤ C*t, exec (TM1.step (TM1to1.tr enc dec M)) u
      (TM1to1.trCfg enc enc0 a) = some (TM1to1.trCfg enc enc0 b) := by
  induction t generalizing a with
  | zero =>
    simp only [exec,Option.some.injEq] at hr
    subst b
    exact ⟨0,by omega,rfl⟩
  | succ t ih =>
    obtain ⟨l,v,T⟩ := a
    cases l with
    | none => simp [exec,TM1.step] at hr
    | some l =>
      obtain ⟨L,R,rfl⟩ := T.exists_mk'
      have hl : l ∈ S := Finset.some_mem_insertNone.mp ha
      have hn : (TM1.stepAux (M l) v (Tape.mk' L R)).l ∈ Finset.insertNone S :=
        TM1.step_supports M hs (by rfl) ha
      change exec (TM1.step M) t (TM1.stepAux (M l) v (Tape.mk' L R)) = some b at hr
      obtain ⟨u,hu,he⟩ := ih _ hn hr
      obtain ⟨w,hw,hwx⟩ := continuation_time enc dec enc0 encdec M (M l) v L R
      have hx : exec (TM1.step (TM1to1.tr enc dec M)) (w+1)
          (TM1to1.trCfg enc enc0 ⟨some l,v,Tape.mk' L R⟩) =
          some (TM1to1.trCfg enc enc0 (TM1.stepAux (M l) v (Tape.mk' L R))) := by
        simpa only [exec,TM1.step,trCfg,Option.map_some,Option.bind_some,tr,trTape_mk'] using hwx
      refine ⟨(w+1)+u,?_,exec_trans hx he⟩
      have hb := hC l hl
      linarith

omit encdec in
theorem halts.{v_1, v_2, v_3} {Γ : Type v_1} {Λ : Type v_2} {σ : Type v_3}
  [Inhabited Γ] {n : ℕ} (enc : Γ → List.Vector Bool n) (dec : List.Vector Bool n → Γ)
  (enc0 : enc default = List.Vector.replicate n false) (_encdec : ∀ (a : Γ), dec (enc a) = a)
  (M : Λ → Turing.TM1.Stmt Γ Λ σ) (a : Turing.TM1.Cfg Γ Λ σ) (ha : Turing.TM1.step M a = none) :
  Turing.TM1.step (Turing.TM1to1.tr enc dec M) (Turing.TM1to1.trCfg enc enc0 a) = none := by
  rcases a with ⟨l,v,T⟩
  cases l <;> simp_all [TM1.step,trCfg]

end RationalHitting.TMTime.Alphabet

namespace RationalHitting.TMTime.Alphabet
open Turing
lemma compiled_init {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    {b : ℕ} (enc : Γ → List.Vector Bool b) (h0 : enc default=List.Vector.replicate b false)
    (w : List Γ) :
    TM1to1.trCfg enc h0 (TM1.init w : TM1.Cfg Γ Λ σ)=
      TM1.init (w.flatMap (fun a => (enc a).toList)) := by
  simp [TM1to1.trCfg,TM1.init,Tape.mk₁,Tape.mk₂,TM1to1.trTape_mk',TM1to1.trTape']
  rfl
end RationalHitting.TMTime.Alphabet

namespace RationalHitting.StackLanguage.Compiler
open Turing RationalHitting.TMTime
open scoped BigOperators
variable {K : Type} [DecidableEq K] [Fintype K]

theorem binary_compilation (p : Program K) :
    ∃ (b : ℕ) (enc : TapeAlphabet K → List.Vector Bool b)
      (dec : List.Vector Bool b → TapeAlphabet K)
      (h0 : enc default=List.Vector.replicate b false),
      (∀ a,dec (enc a)=a) ∧
      ∃ (m : ℕ) (G : TM0.Machine Bool (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ (k : K) (w : List Bool) (v : Store K) (t : ℕ),
        Eval p (Function.update (fun _ => []) k w) v t →
        ∃ u ≤ C*(w.length+t+3)^2, ∃ a,
          exec (TM0.step G) u (TM0.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)))=some a ∧
          TM0.step G a=none ∧
          ∃ c : TM1.Cfg (TapeAlphabet K) (TapeLabels K) (Option Bool),
            TM2to1.TrCfg (⟨none,none,v⟩ : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool)) c ∧
            a.Tape=TM1to1.trTape h0 c.Tape := by
  classical
  obtain ⟨b,enc,dec,h0,hd⟩ := TM1to1.exists_enc_dec (Γ:=TapeAlphabet K)
  let M := TM2to1.tr (machine p)
  let F := tapeSupport p
  have hF : TM1.Supports M F := tapeSupported p
  let N := TM1to1.tr enc dec M
  let H := TM1to1.trSupp M F
  have hH : TM1.Supports N H := TM1to1.tr_supports enc dec M hF
  let A := stackConstant p
  let B := 1+∑ l ∈ F, (Alphabet.writesWeight (M l)+1)
  let D := 1+∑ l ∈ H, OneToZero.weight (N l)
  have hA : 1≤A := by simp [A,stackConstant]
  have hB : 1≤B := by simp [B]
  have hD : 1≤D := by simp [D]
  have hbnd : ∀ l ∈ F, Alphabet.writesWeight (M l)+1≤B := by
    intro l hl
    have hh := Finset.single_le_sum (f:=fun j => Alphabet.writesWeight (M j)+1)
      (fun _ _ => Nat.zero_le _) hl
    exact hh.trans (Nat.le_add_left _ _)
  have hdnd : ∀ l ∈ H, OneToZero.weight (N l)≤D := by
    intro l hl
    have hh := Finset.single_le_sum (f:=fun j => OneToZero.weight (N j))
      (fun _ _ => Nat.zero_le _) hl
    exact hh.trans (Nat.le_add_left _ _)
  let S := TM1to0.trStmts N H
  have hs : TM0.Supports (TM1to0.tr N) (S : Set (TM1to0.Λ' N)) := TM1to0.tr_supports N hH
  obtain ⟨m,G,hG⟩ := FiniteStates.finite_machine (TM1to0.tr N) S hs
  refine ⟨b,enc,dec,h0,hd,m,G,10*D*B*(A+1)^2,by positivity,?_⟩
  intro k w v t he
  let a₂ : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool) := TM2.init k w
  let b₂ : TM2.Cfg (fun _ : K => Bool) (Labels K) (Option Bool) := ⟨none,none,v⟩
  let a₁ : TM1.Cfg (TapeAlphabet K) (TapeLabels K) (Option Bool) := TM1.init (TM2to1.trInit k w)
  have hr : exec (TM2.step (machine p)) (t+2) a₂=some b₂ := complete_run he
  have hlen : ∀ j, (a₂.stk j).length≤w.length := by
    intro j
    simp only [a₂,TM2.init]
    by_cases hj : j=k <;> simp [hj]
  obtain ⟨u,c,hu,htr,hx⟩ := StackToOne.execution_time (machine p) (support p)
    (machine_supported p) A (stackConstant_bound p) (t+2) a₂ b₂ a₁ w.length
    (Finset.some_mem_insertNone.mpr (machine_supported p).1) hlen
    (TM2to1.trCfg_init (Γ:=fun _ : K => Bool) (Λ:=Labels K) (σ:=Option Bool) k w) hr
  have hhal : TM1.step M c=none := StackToOne.halts (machine p) b₂ c htr rfl
  obtain ⟨u',hu',hx'⟩ := Alphabet.execution_time enc dec h0 hd M F hF B hbnd u a₁ c
    (Finset.some_mem_insertNone.mpr hF.1) hx
  have hi : TM1to1.trCfg enc h0 a₁ =
      TM1.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)) :=
    Alphabet.compiled_init enc h0 _
  rw [hi] at hx'
  have hh' := Alphabet.halts enc dec h0 hd M c hhal
  obtain ⟨u'',hu'',hx''⟩ := OneToZero.execution_time N H hH D hdnd u'
    (TM1.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)))
    (TM1to1.trCfg enc h0 c) (Finset.some_mem_insertNone.mpr hH.1) hx'
  have hz : TM1to0.trCfg N (TM1.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)))=
      TM0.init ((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)) := rfl
  rw [hz] at hx''
  obtain ⟨a,ha,hh,htape⟩ := hG _ u'' _ hx'' (OneToZero.halts N _ hh')
  refine ⟨u'',?_,a,ha,hh,c,htr,htape⟩
  have hx₁ : t+2≤w.length+t+3 := by omega
  have hx₂ : w.length+A*(t+2)≤(A+1)*(w.length+t+3) := by linarith only [Nat.zero_le (A*w.length)]
  have hx₃ : 2*(w.length+A*(t+2))+4≤4*(A+1)*(w.length+t+3) := by nlinarith only [hx₂,hA,Nat.zero_le w.length,Nat.zero_le t]
  calc u'' ≤ D*u' := hu''
       _ ≤ D*(B*u) := Nat.mul_le_mul_left _ hu'
       _ ≤ D*(B*(A*(t+2)*(2*(w.length+A*(t+2))+4))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
       _ ≤ D*(B*(A*(w.length+t+3)*(4*(A+1)*(w.length+t+3)))) :=
         Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx₁) hx₃))
       _ ≤ 10*D*B*(A+1)^2*(w.length+t+3)^2 := by nlinarith [Nat.zero_le (D*B*(w.length+t+3)^2)]

end RationalHitting.StackLanguage.Compiler

namespace RationalHitting.TMTime.OneToZero
open Turing
open scoped BigOperators

lemma supports_univ {Γ Λ σ : Type*} [Fintype Λ] (q : TM1.Stmt Γ Λ σ) :
    TM1.SupportsStmt Finset.univ q := by
  induction q <;> simp_all [TM1.SupportsStmt]

theorem finite_compiler {Γ Λ σ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited σ]
    [Fintype Λ] [Fintype σ] (M : Λ → TM1.Stmt Γ Λ σ) :
    ∃ (m : ℕ) (G : TM0.Machine Γ (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ (w : List Γ) (t : ℕ) (a : TM1.Cfg Γ Λ σ),
        exec (TM1.step M) t (TM1.init w)=some a → TM1.step M a=none →
        ∃ u≤C*t, ∃ b : TM0.Cfg Γ (Fin (m+1)),
          exec (TM0.step G) u (TM0.init w)=some b ∧ TM0.step G b=none ∧ b.Tape=a.Tape := by
  classical
  let F : Finset Λ := Finset.univ
  have hs : TM1.Supports M F := ⟨Finset.mem_univ _,fun q _ => supports_univ (M q)⟩
  let S := TM1to0.trStmts M F
  have hs' : TM0.Supports (TM1to0.tr M) (S : Set (TM1to0.Λ' M)) := TM1to0.tr_supports M hs
  obtain ⟨m,G,hG⟩ := FiniteStates.finite_machine (TM1to0.tr M) S hs'
  let C := 1+∑ q∈F, weight (M q)
  have hC : ∀ q∈F, weight (M q)≤C := by
    intro q hq
    exact (Finset.single_le_sum (f:=fun q => weight (M q)) (fun _ _ => Nat.zero_le _) hq).trans (Nat.le_add_left _ _)
  refine ⟨m,G,C,by simp [C],?_⟩
  intro w t a hr hh
  obtain ⟨u,hu,hx⟩ := execution_time M F hs C hC t (TM1.init w) a
    (Finset.some_mem_insertNone.mpr hs.1) hr
  have hi : TM1to0.trCfg M (TM1.init w)=TM0.init w := rfl
  rw [hi] at hx
  obtain ⟨b,hb,hhb,ht⟩ := hG w u _ hx (halts M a hh)
  exact ⟨u,hu,b,hb,hhb,ht⟩

end RationalHitting.TMTime.OneToZero

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.InputAdapter
open Turing

lemma stepAux_writeBits (bs : List Bool) (q : Stmt) (v : V) (L R : List A) :
    TM1.stepAux (writeBits bs q) v (Tape.mk₂ L R)=
      TM1.stepAux q v (Tape.mk₂ ((bs.map bit).reverse++L) (R.drop bs.length)) := by
  induction bs generalizing L R with
  | nil => simp [writeBits]
  | cons b bs ih =>
    simp only [writeBits,TM1.stepAux,write₂,right₂,ih,List.map_cons,List.reverse_cons,
      List.append_assoc,List.singleton_append,List.length_cons]
    have hd : R.tail.drop bs.length = R.drop (bs.length+1) := by
      rw [←List.drop_one,List.drop_drop]
      simp [Nat.add_comm]
    rw [hd]

lemma scan_right (F : Q → Stmt) (q : Q) (v : V) (l L R : List A)
    (h : ∀ a∈l, ∀ L R, TM1.step F (⟨some q,v,Tape.mk₂ L (a::R)⟩ : Cfg)=
      some ⟨some q,v,Tape.mk₂ (a::L) R⟩) :
    exec (TM1.step F) l.length (⟨some q,v,Tape.mk₂ L (l++R)⟩ : Cfg)=
      some ⟨some q,v,Tape.mk₂ (l.reverse++L) R⟩ := by
  induction l generalizing L R with
  | nil => simp []
  | cons a l ih =>
    have hs := h a (by simp) L (l++R)
    simp only [List.cons_append,List.length_cons,exec,hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using ih (a::L) R (fun b hb => h b (by simp [hb]))

lemma scan_left (F : Q → Stmt) (q r : Q) (v : V) (l L R : List A)
    (hF : F q=leftTo q r) (hl : ∀ a∈l, a≠3) :
    exec (TM1.step F) (l.length+1) (⟨some q,v,Tape.mk₂ (l++3::L) R⟩ : Cfg)=
      some ⟨some r,v,Tape.mk₂ L (3::l.reverse++R)⟩ := by
  induction l generalizing R with
  | nil =>
    simp [exec,TM1.step,hF,leftTo,jump,TM1.stepAux,Tape.mk₂]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hh := ih (a::R) (fun b hb => hl b (by simp [hb]))
    have hs : TM1.step F (⟨some q,v,Tape.mk₂ ((a::l)++3::L) R⟩ : Cfg)=
        some ⟨some q,v,Tape.mk₂ (l++3::L) (a::R)⟩ := by
      simp [TM1.step,hF,leftTo,TM1.stepAux,beq_eq_false_iff_ne.mpr ha,jump]
    change (TM1.step F _).bind (exec (TM1.step F) (l.length+1)) = _
    rw [hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using hh

lemma process (code : Bool → Bool → List Bool) (x f b : Bool) (xs out : List Bool) (k : ℕ) :
    exec (TM1.step (M code)) (2*k+2*out.length+(code f x).length+7)
      (invariant (x::xs) k out f b)=
      some (invariant xs (k+1) (out++code f x) false x) := by
  let X := xs.map raw
  let O := out.map bit
  let Z := List.replicate (k+1) (0:A)
  let c := code f x
  let C := c.map bit
  have h1 : exec (TM1.step (M code)) 1 (invariant (x::xs) k out f b)=
      some (state 2 f x (3::X) (Z++3::O++[3])) := by
    cases x <;> simp [exec,TM1.step,TM1.stepAux,M,invariant,state,raw,jump,move,X,O,Z,
      List.replicate_succ]
  have h2 : exec (TM1.step (M code)) Z.length (state 2 f x (3::X) (Z++3::O++[3]))=
      some (state 2 f x (Z.reverse++3::X) (3::O++[3])) := by
    simp only [state,List.append_assoc,List.cons_append]
    apply scan_right
    intro a ha L R
    have ha0 : a=0 := by simpa [Z] using ha
    subst a
    simp [TM1.step,TM1.stepAux,M,jump,move]
  have h3 : exec (TM1.step (M code)) 1 (state 2 f x (Z.reverse++3::X) (3::O++[3]))=
      some (state 3 f x (3::Z.reverse++3::X) (O++[3])) := by
    simp [exec,state,TM1.step,TM1.stepAux,M,jump,move]
  have h4 : exec (TM1.step (M code)) O.length (state 3 f x (3::Z.reverse++3::X) (O++[3]))=
      some (state 3 f x (O.reverse++3::Z.reverse++3::X) [3]) := by
    simp only [state,List.append_assoc,List.cons_append]
    apply scan_right
    intro a ha L R
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    simp [TM1.step,TM1.stepAux,M,jump,move,beq_eq_false_iff_ne.mpr (bit_ne_three y)]
  have h5 : exec (TM1.step (M code)) 1 (state 3 f x (O.reverse++3::Z.reverse++3::X) [3])=
      some (state 4 false x (C.reverse++O.reverse++3::Z.reverse++3::X) [3]) := by
    cases f <;> cases x <;>
      simp [exec,state,TM1.step,M,TM1.stepAux,stepAux_writeBits,write₂,head₂,jump,
        List.append_assoc,C,c]
  have h6 : exec (TM1.step (M code)) ((O++C).length+1)
      (state 4 false x (C.reverse++O.reverse++3::Z.reverse++3::X) [3])=
      some (state 5 false x (Z.reverse++3::X) (3::(O++C)++[3])) := by
    have hn : ∀ a ∈ (O++C).reverse, a≠3 := by
      intro a ha
      rcases List.mem_append.mp (List.mem_reverse.mp ha) with ho|hc
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ho
        exact bit_ne_three y
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hc
        exact bit_ne_three y
    simpa only [state,List.reverse_reverse,List.reverse_append,List.append_assoc,List.cons_append,
      List.length_reverse,List.length_append,Nat.add_comm] using
      scan_left (M code) 4 5 (false,x) (O++C).reverse (Z.reverse++3::X) [3] rfl hn
  have h7 : exec (TM1.step (M code)) (Z.length+1)
      (state 5 false x (Z.reverse++3::X) (3::(O++C)++[3]))=
      some (invariant xs (k+1) (out++code f x) false x) := by
    have hn : ∀ a∈Z.reverse, a≠3 := by
      intro a ha
      have ha0 : a=0 := by simpa [Z] using ha
      subst a
      decide
    have hh := scan_left (M code) 5 1 (false,x) Z.reverse X (3::(O++C)++[3]) rfl hn
    dsimp [state,invariant,X,Z,O,C,c] at hh ⊢
    simp only [List.reverse_replicate,List.map_append] at hh ⊢
    simp only [List.cons_append,List.append_assoc] at hh ⊢
    exact hh
  have he := exec_trans (exec_trans (exec_trans (exec_trans (exec_trans
    (exec_trans h1 h2) h3) h4) h5) h6) h7
  have ht : 2*k+2*out.length+(code f x).length+7 =
      1+Z.length+1+O.length+1+((O++C).length+1)+(Z.length+1) := by
    simp [Z,O,C,c,List.length_append]
    omega
  rw [ht]
  exact he

lemma all_process (code : Bool → Bool → List Bool) (xs out : List Bool) (k : ℕ) (f b : Bool) :
    ∃ f' b', exec (TM1.step (M code)) (cost code f xs k out.length)
      (invariant xs k out f b)=
      some (invariant [] (k+xs.length) (out++emit code f xs) f' b') := by
  induction xs generalizing out k f b with
  | nil => exact ⟨f,b,by simp [cost,emit]⟩
  | cons x xs ih =>
    obtain ⟨f',b',hh⟩ := ih (out++code f x) (k+1) false x
    refine ⟨f',b',?_⟩
    have he := exec_trans (process code x f b xs out k) hh
    simpa [cost,emit,List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using he

lemma emit_length (code : Bool → Bool → List Bool) (B : ℕ)
    (hb : ∀ f x, (code f x).length≤B) (f : Bool) (xs : List Bool) :
    (emit code f xs).length≤B*xs.length := by
  induction xs generalizing f with
  | nil => simp [emit]
  | cons x xs ih =>
    simp only [emit,List.length_append,List.length_cons]
    have hh := ih false
    have hc := hb f x
    linarith

lemma cost_bound (code : Bool → Bool → List Bool) (B : ℕ)
    (hb : ∀ f x, (code f x).length≤B) (f : Bool) (xs : List Bool) (k L : ℕ) :
    cost code f xs k L ≤ xs.length*(2*(k+xs.length)+2*(L+B*xs.length)+B+7) := by
  induction xs generalizing f k L with
  | nil => simp [cost]
  | cons x xs ih =>
    have hh := ih false (k+1) (L+(code f x).length)
    have hc := hb f x
    simp only [cost,List.length_cons]
    calc
      _ ≤ 2*k+2*L+(code f x).length+7 +
          xs.length*(2*((k+1)+xs.length)+2*((L+(code f x).length)+B*xs.length)+B+7) :=
        Nat.add_le_add_left hh _
      _ ≤ 2*(k+(xs.length+1))+2*(L+B*(xs.length+1))+B+7 +
          xs.length*(2*(k+(xs.length+1))+2*(L+B*(xs.length+1))+B+7) := by
        apply Nat.add_le_add
        · nlinarith
        · apply Nat.mul_le_mul_left
          linarith
      _ = _ := by ring

lemma clear_blanks (O : List A) (k : ℕ) :
    Tape.mk₂ (List.replicate k (0:A)) (O++[0])=Tape.mk₁ O := by
  unfold Tape.mk₂ Tape.mk₁
  have hL : ListBlank.mk (List.replicate k (0:A))=ListBlank.mk [] :=
    Quotient.sound (Or.inr ⟨k,by simp⟩)
  have hR : ListBlank.mk (O++[(0:A)])=ListBlank.mk O :=
    Quotient.sound (Or.inr ⟨1,by rfl⟩)
  rw [hL,hR]
  rfl

lemma scan_six_zero (code : Bool → Bool → List Bool) (f b : Bool) (L R : List A) :
    TM1.step (M code) (state 6 f b L (0::R))=some (state 6 f b (0::L) R) := by
  simp [state,TM1.step,TM1.stepAux,M,jump,move]

lemma enter_finish (code : Bool → Bool → List Bool) (out : List Bool) (k : ℕ) (f b : Bool) :
    exec (TM1.step (M code)) 1 (invariant [] k out f b)=
      some (state 6 f b [] (List.replicate (k+2) 0++3::out.map bit++[3])) := by
  simp [exec,invariant,state,TM1.step,M,TM1.stepAux,left_empty,jump,List.replicate_succ]

lemma finish (code : Bool → Bool → List Bool) (out : List Bool) (k : ℕ) (f b : Bool) :
    exec (TM1.step (M code)) (k+2*out.length+7) (invariant [] k out f b)=
      some ⟨none,(f,b),Tape.mk₁ (out.map bit)⟩ := by
  let O := out.map bit
  let Z := List.replicate (k+2) (0:A)
  have h1 : exec (TM1.step (M code)) 1 (invariant [] k out f b)=
      some (state 6 f b [] (Z++3::O++[3])) := by
    simpa only [Z,O] using enter_finish code out k f b
  have h2 : exec (TM1.step (M code)) Z.length (state 6 f b [] (Z++3::O++[3]))=
      some (state 6 f b Z.reverse (3::O++[3])) := by
    have hh := scan_right (M code) 6 (f,b) Z [] (3::O++[3]) (by
      intro a ha L R
      have ha0 : a=0 := by simpa [Z] using ha
      subst a
      exact scan_six_zero code f b L R)
    dsimp [state] at hh ⊢
    simpa only [List.append_nil,List.append_assoc,List.cons_append] using hh

  have h3 : exec (TM1.step (M code)) 1 (state 6 f b Z.reverse (3::O++[3]))=
      some (state 7 f b (3::Z.reverse) (O++[3])) := by
    simp [exec,state,TM1.step,TM1.stepAux,M,jump,move]
  have h4 : exec (TM1.step (M code)) O.length (state 7 f b (3::Z.reverse) (O++[3]))=
      some (state 7 f b (O.reverse++3::Z.reverse) [3]) := by
    apply scan_right
    intro a ha L R
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp ha
    simp [TM1.step,TM1.stepAux,M,jump,move,beq_eq_false_iff_ne.mpr (bit_ne_three y)]
  have h5 : exec (TM1.step (M code)) 1 (state 7 f b (O.reverse++3::Z.reverse) [3])=
      some (state 8 f b (O.reverse++3::Z.reverse) [0]) := by
    simp [exec,state,TM1.step,TM1.stepAux,M,jump]
  have h6 : exec (TM1.step (M code)) (O.length+1)
      (state 8 f b (O.reverse++3::Z.reverse) [0])=
      some (state 9 f b Z.reverse (3::O++[0])) := by
    simpa [state,List.reverse_reverse] using
      scan_left (M code) 8 9 (f,b) O.reverse Z.reverse [0] rfl (by
        intro a ha
        obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ha)
        exact bit_ne_three y)
  have h7 : exec (TM1.step (M code)) 1 (state 9 f b Z.reverse (3::O++[0]))=
      some (⟨none,(f,b),Tape.mk₁ O⟩ : Cfg) := by
    have hc : Tape.mk₂ (0::Z.reverse) (O++[0])=Tape.mk₁ O := by
      have hz : Z.reverse=List.replicate (k+2) (0:A) := by simp only [Z,List.reverse_replicate]
      rw [hz,←List.replicate_succ]
      exact clear_blanks O (k+3)
    simp [exec,state,TM1.step,TM1.stepAux,M,hc]
  have he := exec_trans (exec_trans (exec_trans (exec_trans (exec_trans
    (exec_trans h1 h2) h3) h4) h5) h6) h7
  have ht : k+2*out.length+7 = 1+Z.length+1+O.length+1+(O.length+1)+1 := by
    simp [Z,O]
    omega
  rw [ht]
  exact he

lemma scan_zero_raw (code : Bool → Bool → List Bool) (x : Bool) (v : V) (L R : List A) :
    TM1.step (M code) (⟨some 0,v,Tape.mk₂ L (raw x::R)⟩ : Cfg)=
      some ⟨some 0,v,Tape.mk₂ (raw x::L) R⟩ := by
  simp [TM1.step,TM1.stepAux,M,jump,move,beq_eq_false_iff_ne.mpr (raw_ne_zero x)]

lemma start_markers (code : Bool → Bool → List Bool) (w : List Bool) (v : V) :
    exec (TM1.step (M code)) 1 (⟨some 0,v,Tape.mk₂ (w.map raw) []⟩ : Cfg)=
      some (invariant w 0 [] true false) := by
  simp [exec,TM1.step,M,TM1.stepAux,jump,state,invariant,Tape.mk₂]

lemma start (code : Bool → Bool → List Bool) (w : List Bool) (v : V) :
    exec (TM1.step (M code)) (w.length+1) (⟨some 0,v,Tape.mk₁ (w.map raw)⟩ : Cfg)=
      some (invariant w.reverse 0 [] true false) := by
  have hh := scan_right (M code) 0 v (w.map raw) [] [] (by
    intro a ha L R
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact scan_zero_raw code x v L R)
  have hs : exec (TM1.step (M code)) w.length (⟨some 0,v,Tape.mk₁ (w.map raw)⟩ : Cfg)=
      some ⟨some 0,v,Tape.mk₂ (w.reverse.map raw) []⟩ := by
    simpa [Tape.mk₁,List.map_reverse] using hh
  exact exec_trans hs (start_markers code w.reverse v)

theorem prepare (code : Bool → Bool → List Bool) (B : ℕ)
    (hb : ∀ f x, (code f x).length≤B) (w : List Bool) (v : V) :
    ∃ t ≤ (4*B+12)*(w.length+1)^2, ∃ v',
      exec (TM1.step (M code)) t (⟨some 0,v,Tape.mk₁ (w.map raw)⟩ : Cfg)=
        some ⟨none,v',Tape.mk₁ ((emit code true w.reverse).map bit)⟩ := by
  obtain ⟨f,b,hh⟩ := all_process code w.reverse [] 0 true false
  simp only [Nat.zero_add,List.nil_append,List.length_nil,List.length_reverse] at hh
  have hf := finish code (emit code true w.reverse) w.length f b
  have he := exec_trans (exec_trans (start code w v) hh) hf
  refine ⟨_,?_,(f,b),he⟩
  have ht := cost_bound code B hb true w.reverse 0 0
  have hl := emit_length code B hb true w.reverse
  simp only [List.length_reverse,Nat.zero_add] at ht hl
  calc
    _ ≤ (w.length+1)+w.length*(2*w.length+2*(B*w.length)+B+7)+
        (w.length+2*(B*w.length)+7) := by omega
    _ ≤ (4*B+12)*(w.length+1)^2 := by
      linarith [Nat.zero_le (B*w.length*w.length),Nat.zero_le (B*w.length),
        Nat.zero_le (w.length*w.length)]

end RationalHitting.TMTime.InputAdapter

namespace RationalHitting.TMTime.InputAdapter
open Turing

lemma emit_false (code : Bool → Bool → List Bool) (xs : List Bool) :
    emit code false xs=xs.flatMap (code false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [emit,ih]

lemma stack_encoding {K : Type} [DecidableEq K] (k : K) (b : ℕ)
    (enc : TM2to1.Γ' K (fun _ => Bool) → List.Vector Bool b)
    (w : List Bool) (hw : w≠[]) :
    emit (fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList) true w.reverse=
      (TM2to1.trInit k w).flatMap (fun a => (enc a).toList) := by
  cases he : w.reverse with
  | nil => simp only [List.reverse_eq_nil_iff] at he; exact False.elim (hw he)
  | cons x xs =>
    unfold TM2to1.trInit
    rw [he]
    change (enc (true,Function.update (fun _ => none) k (some x))).toList ++
      emit (fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList) false xs =
      (enc (true,Function.update (fun _ => none) k (some x))).toList ++
        ((xs.map (fun a => (false,Function.update (fun _ => none) k (some a)))).flatMap
          (fun a => (enc a).toList))
    rw [emit_false]
    exact congrArg (fun l => (enc (true,Function.update (fun _ => none) k (some x))).toList ++ l)
      (List.flatMap_map (fun a => (false,Function.update (fun _ => none) k (some a)))
        (fun a => (enc a).toList) xs).symm

theorem raw_stack_input {K : Type} [DecidableEq K] (k : K) (b : ℕ)
    (enc : TM2to1.Γ' K (fun _ => Bool) → List.Vector Bool b) :
    ∃ (m : ℕ) (G : TM0.Machine A (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ w : List Bool, w≠[] → ∃ t≤C*(w.length+1)^2, ∃ a : TM0.Cfg A (Fin (m+1)),
        exec (TM0.step G) t (TM0.init (w.map raw))=some a ∧ TM0.step G a=none ∧
        a.Tape=Tape.mk₁ (((TM2to1.trInit k w).flatMap (fun z => (enc z).toList)).map bit) := by
  let code := fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList
  obtain ⟨m,G,D,hD,hG⟩ := OneToZero.finite_compiler (M code)
  refine ⟨m,G,D*(4*b+12),by positivity,?_⟩
  intro w hw
  obtain ⟨t,ht,v,hx⟩ := prepare code b (by intro f x; simp [code]) w default
  obtain ⟨u,hu,a,ha,hh,he⟩ := hG (w.map raw) t _ hx (by rfl)
  refine ⟨u,hu.trans ?_,a,ha,hh,?_⟩
  · simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D ht
  · simpa only [TM1.Cfg.Tape,code,stack_encoding k b enc w hw] using he

end RationalHitting.TMTime.InputAdapter

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.OutputAdapter
open Turing

lemma fill_apply {b} (is : List (Fin b)) (w v : Word b) (j : Fin b) :
    fill is w v j=if j∈is then w j else v j := by
  induction is generalizing v with
  | nil => simp [fill]
  | cons i is ih =>
    simp only [fill,List.foldl_cons] at *
    rw [ih]
    by_cases hi : j=i <;> by_cases hj : j∈is <;> simp_all

@[simp] lemma fill_all {b} (w v : Word b) : fill (List.finRange b) w v=w := by
  funext j
  simp [fill_apply]

lemma readBlock_spec {b} (is : List (Fin b)) (w v : Word b) (x : Option Bool)
    (q : Stmt b) (L R : List A) :
    TM1.stepAux (readBlock is q) (v,x) (Tape.mk₂ L (is.map (fun i => bit (w i))++R))=
      TM1.stepAux q (fill is w v,x) (Tape.mk₂ (List.replicate is.length 0++L) R) := by
  induction is generalizing v L with
  | nil => simp [readBlock,fill]
  | cons i is ih =>
    simp only [readBlock,List.map_cons,List.cons_append,TM1.stepAux,head₂,List.headI_cons,
      bit_beq_one,write₂,List.tail_cons,right₂,ih,fill,List.foldl_cons,List.length_cons]
    congr 2
    simp [List.replicate_succ',List.append_assoc]

lemma scan_right {b} (F : Q → Stmt b) (q : Q) (v : V b) (l L R : List A)
    (h : ∀ a∈l, ∀ L R, TM1.step F (state q v L (a::R))=some (state q v (a::L) R)) :
    exec (TM1.step F) l.length (state q v L (l++R))=
      some (state q v (l.reverse++L) R) := by
  induction l generalizing L R with
  | nil => simp
  | cons a l ih =>
    have hs := h a (by simp) L (l++R)
    simp only [List.cons_append,List.length_cons,exec,hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using ih (a::L) R (fun z hz => h z (by simp [hz]))

lemma scan_left {b} (F : Q → Stmt b) (q r : Q) (v : V b) (l L R : List A)
    (hF : F q=leftTo q r) (hl : ∀ a∈l, a≠3) :
    exec (TM1.step F) (l.length+1) (state q v (l++3::L) R)=
      some (state r v L (3::l.reverse++R)) := by
  induction l generalizing R with
  | nil => simp [exec,state,TM1.step,hF,leftTo,jump,TM1.stepAux,Tape.mk₂]
  | cons a l ih =>
    have ha := hl a (by simp)
    have hh := ih (a::R) (fun z hz => hl z (by simp [hz]))
    have hs : TM1.step F (state q v ((a::l)++3::L) R)=
        some (state q v (l++3::L) (a::R)) := by
      simp [state,TM1.step,hF,leftTo,TM1.stepAux,beq_eq_false_iff_ne.mpr ha,jump]
    change (TM1.step F _).bind (exec (TM1.step F) (l.length+1)) = _
    rw [hs,Option.bind_some]
    simpa [List.reverse_cons,List.append_assoc] using hh

lemma zeros_cons (k : ℕ) (L : List A) :
    List.replicate k (0:A)++0::L=0::(List.replicate k 0++L) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [List.replicate_succ,List.cons_append] using congrArg (List.cons 0) ih

lemma consume_some {b} (get : Word b → Option Bool) (w : Word b) (x : Bool)
    (hx : get w=some x) (gap : ℕ) (out : List Bool) (R : List A) (v : V b) :
    exec (TM1.step (M get)) 1 (invariant gap out (block w++R) v)=
      some (state 2 (w,some x) (List.replicate (gap+b) 0++3::out.reverse.map raw++[3]) (3::R)) := by
  rcases v with ⟨va,vo⟩
  simp only [exec,TM1.step,invariant,state,M,TM1.stepAux,write₂,List.tail_cons,right₂,
    block,readBlock_spec,fill_all,List.length_finRange,hx,Option.isSome_some,Bool.cond_true,
    zeros_cons,left₂,jump,Option.bind_some]
  simp only [List.replicate_add,List.append_assoc,Nat.add_comm,List.cons_append]

lemma emit_one {b} (hb : 1≤b) (get : Word b → Option Bool) (w : Word b) (x : Bool)
    (hx : get w=some x) (gap : ℕ) (out : List Bool) (R : List A) (v : V b) :
    exec (TM1.step (M get)) (2*(gap+b)+3) (invariant gap out (block w++R) v)=
      some (invariant (gap+b-1) (out++[x]) R (w,some x)) := by
  let L := out.reverse.map raw++[3]
  let Z := List.replicate (gap+b) (0:A)
  let Z' := List.replicate (gap+b-1) (0:A)
  have h1 := consume_some get w x hx gap out R v
  have h2 : exec (TM1.step (M get)) (gap+b+1)
      (state 2 (w,some x) (Z++3::L) (3::R))=
      some (state 3 (w,some x) L (3::Z++3::R)) := by
    simpa [Z] using scan_left (M get) 2 3 (w,some x) Z L (3::R) rfl (by
      intro a ha
      have hz : a=0 := by exact (List.mem_replicate.mp ha).2
      subst a
      decide)
  have hZ : Z=0::Z' := by
    dsimp [Z,Z']
    have ht : gap+b=(gap+b-1)+1 := by omega
    rw [ht,List.replicate_succ]
    simp only [Nat.add_sub_cancel]
  have h3 : exec (TM1.step (M get)) 1 (state 3 (w,some x) L (3::Z++3::R))=
      some (state 4 (w,some x) (3::raw x::L) (Z'++3::R)) := by
    simp [state,exec,TM1.step,M,TM1.stepAux,jump,move,hZ]
  have h4 : exec (TM1.step (M get)) Z'.length (state 4 (w,some x) (3::raw x::L) (Z'++3::R))=
      some (state 4 (w,some x) (Z'.reverse++3::raw x::L) (3::R)) := by
    apply scan_right
    intro a ha L R
    have hz : a=0 := by exact (List.mem_replicate.mp ha).2
    subst a
    simp [state,TM1.step,M,TM1.stepAux,jump,move]
  have h5 : exec (TM1.step (M get)) 1 (state 4 (w,some x) (Z'.reverse++3::raw x::L) (3::R))=
      some (invariant (gap+b-1) (out++[x]) R (w,some x)) := by
    simp [state,invariant,exec,TM1.step,M,TM1.stepAux,jump,move,Z',L,
      List.reverse_append,List.append_assoc]
  have h1' : exec (TM1.step (M get)) 1 (invariant gap out (block w++R) v)=
      some (state 2 (w,some x) (Z++3::L) (3::R)) := by
    simpa only [Z,L,List.cons_append,List.append_assoc] using h1
  have he := exec_trans (exec_trans (exec_trans (exec_trans h1' h2) h3) h4) h5
  have ht : 2*(gap+b)+3=1+(gap+b+1)+1+Z'.length+1 := by
    simp only [Z',List.length_replicate]
    omega
  rw [ht]
  exact he

lemma consume_none {b} (get : Word b → Option Bool) (w : Word b)
    (hx : get w=none) (gap : ℕ) (out : List Bool) (v : V b) :
    exec (TM1.step (M get)) 1 (invariant gap out (block w) v)=
      some (state 5 (w,none) (List.replicate (gap+b+1) 0++3::out.reverse.map raw++[3]) []) := by
  rcases v with ⟨va,vo⟩
  have he : block w=block w++[] := by simp
  rw [he]
  simp only [exec,TM1.step,invariant,state,M,TM1.stepAux,write₂,List.tail_cons,right₂,
    block,readBlock_spec,fill_all,List.length_finRange,hx,Option.isSome_none,Bool.cond_false,
    jump,Option.bind_some]
  simp only [List.replicate_add,List.replicate_succ,List.append_assoc,
    List.cons_append,zeros_cons]
  congr 3
  simp only [←List.append_assoc,←List.replicate_add,Nat.add_comm]

lemma clear_blanks (l r : ℕ) (w : List A) :
    Tape.mk₂ (List.replicate l (0:A)) (w++List.replicate r 0)=Tape.mk₁ w := by
  have hl : ListBlank.mk (List.replicate l (0:A))=ListBlank.mk ([] : List A) := by
    apply Quotient.sound
    exact Or.inr ⟨l,by simp⟩
  have hr : ListBlank.mk (w++List.replicate r (0:A))=ListBlank.mk w := by
    apply Quotient.sound
    exact Or.inr ⟨r,rfl⟩
  simp only [Tape.mk₂,Tape.mk₁,hl,hr]

lemma finish {b} (get : Word b → Option Bool) (w : Word b)
    (hx : get w=none) (gap : ℕ) (out : List Bool) (v : V b) :
    exec (TM1.step (M get)) (gap+b+out.length+6) (invariant gap out (block w) v)=
      some ⟨none,(w,none),Tape.mk₁ (out.map raw)⟩ := by
  let L := out.reverse.map raw
  let Z := List.replicate (gap+b+1) (0:A)
  have h1 := consume_none get w hx gap out v
  have h2 : exec (TM1.step (M get)) (gap+b+2)
      (state 5 (w,none) (Z++3::L++[3]) [])=
      some (state 6 (w,none) (L++[3]) (3::Z)) := by
    simpa [Z,List.append_assoc] using scan_left (M get) 5 6 (w,none) Z (L++[3]) [] rfl (by
      intro a ha
      have ha' : a=0 := (List.mem_replicate.mp ha).2
      subst a
      decide)
  have h3 : exec (TM1.step (M get)) 1 (state 6 (w,none) (L++[3]) (3::Z))=
      some (state 7 (w,none) (L++[3]) (0::Z)) := by
    simp [exec,state,TM1.step,M,TM1.stepAux,jump]
  have h4 : exec (TM1.step (M get)) (out.length+1)
      (state 7 (w,none) (L++[3]) (0::Z))=
      some (state 8 (w,none) [] (3::L.reverse++0::Z)) := by
    simpa [L] using scan_left (M get) 7 8 (w,none) L [] (0::Z) rfl (by
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact raw_ne_three x)
  have h5 : exec (TM1.step (M get)) 1 (state 8 (w,none) [] (3::L.reverse++0::Z))=
      some ⟨none,(w,none),Tape.mk₁ (out.map raw)⟩ := by
    simp only [exec,TM1.step,state,M,TM1.stepAux,write₂,List.cons_append,List.tail_cons,
      right₂,Option.bind_some]
    have he : L.reverse++0::Z=out.map raw++List.replicate (gap+b+2) 0 := by
      simp [L,Z,List.replicate_succ]
    rw [he]
    have hc := clear_blanks 1 (gap+b+2) (out.map raw)
    exact congrArg (fun t => some (TM1.Cfg.mk none (w,none) t)) hc
  have h1' : exec (TM1.step (M get)) 1 (invariant gap out (block w) v)=
      some (state 5 (w,none) (Z++3::L++[3]) []) := h1
  have he := exec_trans (exec_trans (exec_trans (exec_trans h1' h2) h3) h4) h5
  have ht : gap+b+out.length+6=1+(gap+b+2)+1+(out.length+1)+1 := by omega
  rw [ht]
  exact he

lemma decode_stream {b} (hb : 1≤b) (get : Word b → Option Bool)
    (code : Bool → Bool → Word b) (stop : Bool → Word b)
    (hc : ∀ f x,get (code f x)=some x) (hs : ∀ f,get (stop f)=none)
    (xs : List Bool) (f : Bool) (gap : ℕ) (out : List Bool) (v : V b) :
    ∃ u : V b, exec (TM1.step (M get)) (cost b gap out.length xs.length)
      (invariant gap out (stream code stop f xs) v)=
      some ⟨none,u,Tape.mk₁ ((out++xs).map raw)⟩ := by
  induction xs generalizing f gap out v with
  | nil =>
    refine ⟨(stop f,none),?_⟩
    simpa only [stream,List.length_nil,cost,List.append_nil] using finish get (stop f) (hs f) gap out v
  | cons x xs ih =>
    obtain ⟨u,hu⟩ := ih false (gap+b-1) (out++[x]) (code f x,some x)
    refine ⟨u,?_⟩
    have he := exec_trans (emit_one hb get (code f x) x (hc f x) gap out
      (stream code stop false xs) v) hu
    simpa only [stream,List.length_cons,cost,List.length_append,List.length_singleton,List.length_nil,Nat.zero_add,
      List.append_assoc,List.singleton_append] using he

lemma cost_bound (b gap len n : ℕ) :
    cost b gap len n≤(n+1)*(3*(gap+b*(n+1)+len+n+10)) := by
  induction n generalizing gap len with
  | zero => simp only [cost,Nat.zero_add,Nat.add_zero,Nat.mul_one,Nat.one_mul]; omega
  | succ n ih =>
    rw [cost]
    have hi := ih (gap+b-1) (len+1)
    let H := gap+b*(n+1+1)+len+(n+1)+10
    have hH : gap+b-1+b*(n+1)+(len+1)+n+10≤H := by
      dsimp [H]
      simp only [Nat.mul_add,Nat.mul_one]
      omega
    have hh : 2*(gap+b)+3≤3*H := by
      dsimp [H]
      linarith [Nat.zero_le (b*n)]
    calc _ ≤ 2*(gap+b)+3+(n+1)*(3*(gap+b-1+b*(n+1)+(len+1)+n+10)) := Nat.add_le_add_left hi _
         _ ≤ 2*(gap+b)+3+(n+1)*(3*H) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hH)) _
         _ ≤ (n+1+1)*(3*H) := by linarith only [hh]

lemma start {b} (get : Word b → Option Bool) (R : List A) (v : V b) :
    exec (TM1.step (M get)) 1 ⟨some 0,v,Tape.mk₁ R⟩=
      some (invariant 0 [] R v) := by
  change exec (TM1.step (M get)) 1 (state 0 v [] R)=_
  simp [state,invariant,exec,TM1.step,M,TM1.stepAux,jump,move]

theorem prepare {b} (hb : 1≤b) (get : Word b → Option Bool)
    (code : Bool → Bool → Word b) (stop : Bool → Word b)
    (hc : ∀ f x,get (code f x)=some x) (hs : ∀ f,get (stop f)=none)
    (xs : List Bool) :
    ∃ t≤(3*b+34)*(xs.length+1)^2, ∃ u : V b,
      exec (TM1.step (M get)) t (TM1.init (stream code stop true xs))=
        some ⟨none,u,Tape.mk₁ (xs.map raw)⟩ := by
  obtain ⟨u,hu⟩ := decode_stream hb get code stop hc hs xs true 0 [] default
  refine ⟨1+cost b 0 0 xs.length,?_,u,?_⟩
  · have hh := cost_bound b 0 0 xs.length
    simp only [Nat.zero_add,Nat.add_zero] at hh
    nlinarith [Nat.zero_le (b*(xs.length+1)^2)]
  · exact exec_trans (start get _ default) hu

theorem finite_output {b} (hb : 1≤b) (get : Word b → Option Bool)
    (code : Bool → Bool → Word b) (stop : Bool → Word b)
    (hc : ∀ f x,get (code f x)=some x) (hs : ∀ f,get (stop f)=none) :
    ∃ (m : ℕ) (G : TM0.Machine A (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ xs : List Bool, ∃ t≤C*(xs.length+1)^2, ∃ a,
        exec (TM0.step G) t (TM0.init (stream code stop true xs))=some a ∧
        TM0.step G a=none ∧ a.Tape=Tape.mk₁ (xs.map raw) := by
  obtain ⟨m,G,D,hD,hG⟩ := OneToZero.finite_compiler (M get)
  refine ⟨m,G,D*(3*b+34),by positivity,?_⟩
  intro xs
  obtain ⟨t,ht,u,hu⟩ := prepare hb get code stop hc hs xs
  obtain ⟨v,hv,a,ha,hh,he⟩ := hG _ t _ hu rfl
  refine ⟨v,hv.trans ?_,a,ha,hh,he⟩
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left D ht

end RationalHitting.TMTime.OutputAdapter

namespace RationalHitting.TMTime.StackTape
open Turing

lemma unique {K Λ σ : Type*} {Γ : K → Type*}
    {a b : TM2.Cfg Γ Λ σ} {c d : TM1.Cfg (TM2to1.Γ' K Γ) (TM2to1.Λ' K Γ Λ σ) σ}
    (h : TM2to1.TrCfg a c) (h' : TM2to1.TrCfg b d) (hs : a.stk=b.stk) : c.Tape=d.Tape := by
  cases h with
  | mk L hL =>
    cases h' with
    | mk L' hL' =>
      have he : L=L' := by
        apply ListBlank.ext
        intro i
        funext k
        have hh := (hL k).trans ((congrArg (fun S => ListBlank.mk ((S k).map some).reverse) hs).trans (hL' k).symm)
        have hh' := congrArg (fun T => T.nth i) hh
        simpa only [ListBlank.nth_map,proj,PointedMap.mk_val] using hh'
      rw [he]

lemma clean {K Λ σ : Type*} [DecidableEq K] [Inhabited Λ] [Inhabited σ]
    (k : K) (w : List Bool)
    {c : TM1.Cfg (TM2to1.Γ' K (fun _ => Bool)) (TM2to1.Λ' K (fun _ => Bool) Λ σ) σ}
    (h : TM2to1.TrCfg
      (⟨none,default,Function.update (fun _ => []) k w⟩ : TM2.Cfg (fun _ : K => Bool) Λ σ) c) :
    c.Tape=Tape.mk₁ (TM2to1.trInit k w) := by
  exact unique h (TM2to1.trCfg_init (Γ:=fun _ => Bool) (Λ:=Λ) (σ:=σ) k w) rfl

end RationalHitting.TMTime.StackTape

namespace RationalHitting.TMTime.OutputAdapter
open Turing

lemma blockVector {b} (v : List.Vector Bool b) :
    block v.get=v.toList.map bit := by
  have he : List.ofFn v.get=v.toList := by
    rw [←List.Vector.toList_ofFn,List.Vector.ofFn_get]
  rw [block,←List.ofFn_eq_map]
  change List.ofFn (bit ∘ v.get)=_
  rw [←List.map_ofFn,he]

variable {K : Type} [DecidableEq K]

lemma getter_code {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b)
    (dec : List.Vector Bool b → StackAlphabet K) (hd : ∀ a,dec (enc a)=a) (f x : Bool) :
    getter k dec (code k enc f x)=some x := by
  unfold getter code
  rw [List.Vector.ofFn_get]
  exact (congrArg (fun a : StackAlphabet K => a.2 k) (hd (f,Function.update (fun _ => none) k (some x)))).trans (Function.update_self k (some x) (fun _ => none))

lemma getter_stop {K : Type} [DecidableEq K] {b : ℕ} (k : K)
  (enc : RationalHitting.TMTime.OutputAdapter.StackAlphabet K → List.Vector Bool b)
  (dec : List.Vector Bool b → RationalHitting.TMTime.OutputAdapter.StackAlphabet K)
  (hd : ∀ (a : RationalHitting.TMTime.OutputAdapter.StackAlphabet K), dec (enc a) = a)
  (f : Bool) :
  RationalHitting.TMTime.OutputAdapter.getter k dec
      (RationalHitting.TMTime.OutputAdapter.stop enc f) =
    none := by
  unfold getter stop
  rw [List.Vector.ofFn_get]
  exact congrArg (fun a : StackAlphabet K => a.2 k) (hd (f,fun _ => none))

lemma stream_false {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b) (xs : List Bool) :
    stream (code k enc) (stop enc) false xs=
      (xs.flatMap (fun x => (enc (false,Function.update (fun _ => none) k (some x))).toList)).map bit ++
      block (stop enc false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [stream,code,blockVector,List.flatMap_cons,List.map_append,List.append_assoc,ih]

lemma stream_encoding {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b)
    (h0 : enc default=List.Vector.replicate b false) (xs : List Bool) :
    Tape.mk₁ (stream (code k enc) (stop enc) true xs)=
      Tape.mk₁ (((TM2to1.trInit k xs.reverse).flatMap (fun z => (enc z).toList)).map bit) := by
  cases xs with
  | nil =>
    change Tape.mk₁ (block (enc (true,fun _ => none)).get)=_
    rw [blockVector]
    have he : TM2to1.trInit (Γ:=fun _ : K => Bool) k ([] : List Bool)=[(true,fun _ => none)] := rfl
    rw [List.reverse_nil,he]
    change Tape.mk₁ ((enc (true,fun _ => none)).toList.map bit)=
      Tape.mk₁ (((enc (true,fun _ => none)).toList++[]).map bit)
    rw [List.append_nil]
  | cons x xs =>
    have he := InputAdapter.stack_encoding k b enc (x::xs).reverse (by simp)
    simp only [List.reverse_reverse] at he
    have ht : stream (code k enc) (stop enc) true (x::xs)=
        (InputAdapter.emit (fun f x => (enc (f,Function.update (fun _ => none) k (some x))).toList)
          true (x::xs)).map bit ++ List.replicate b 0 := by
      rw [stream,stream_false]
      simp only [code,blockVector,InputAdapter.emit,InputAdapter.emit_false,List.map_append,List.append_assoc]
      have hh : block (stop enc false)=List.replicate b 0 := by
        change block (enc default).get=_
        rw [blockVector,h0]
        change (List.replicate b false).map bit=List.replicate b 0
        exact List.map_replicate
      rw [hh]
    rw [ht,he]
    exact clear_blanks 0 b _

lemma width_pos {K : Type} [DecidableEq K] {b : ℕ}
  (enc : RationalHitting.TMTime.OutputAdapter.StackAlphabet K → List.Vector Bool b)
  (dec : List.Vector Bool b → RationalHitting.TMTime.OutputAdapter.StackAlphabet K)
  (hd : ∀ (a : RationalHitting.TMTime.OutputAdapter.StackAlphabet K), dec (enc a) = a) : 1 ≤ b := by
  by_contra hb
  have hb' : b=0 := by omega
  subst b
  have hh : enc default=enc (true,fun _ => none) := Subsingleton.elim _ _
  have he : (default : StackAlphabet K)=(true,fun _ => none) :=
    (hd _).symm.trans ((congrArg dec hh).trans (hd _))
  have hf := congrArg Prod.fst he
  exact Bool.false_ne_true hf

theorem raw_stack_output {b} (k : K) (enc : StackAlphabet K → List.Vector Bool b)
    (dec : List.Vector Bool b → StackAlphabet K) (h0 : enc default=List.Vector.replicate b false)
    (hd : ∀ a,dec (enc a)=a) :
    ∃ (m : ℕ) (G : TM0.Machine A (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ xs : List Bool, ∃ t≤C*(xs.length+1)^2, ∃ a,
        exec (TM0.step G) t (TM0.init
          (((TM2to1.trInit k xs.reverse).flatMap (fun z => (enc z).toList)).map bit))=some a ∧
        TM0.step G a=none ∧ a.Tape=Tape.mk₁ (xs.map raw) := by
  obtain ⟨m,G,C,hC,hG⟩ := finite_output (width_pos enc dec hd) (getter k dec) (code k enc) (stop enc)
    (getter_code k enc dec hd) (getter_stop k enc dec hd)
  refine ⟨m,G,C,hC,?_⟩
  intro xs
  obtain ⟨t,ht,a,ha,hh,he⟩ := hG xs
  refine ⟨t,ht,a,?_,hh,he⟩
  have hi : TM0.init (stream (code k enc) (stop enc) true xs)=
      (TM0.init (((TM2to1.trInit k xs.reverse).flatMap (fun z => (enc z).toList)).map bit) : TM0.Cfg A (Fin (m+1))) := by
    exact congrArg (TM0.Cfg.mk default) (stream_encoding k enc h0 xs)
  rwa [hi] at ha

end RationalHitting.TMTime.OutputAdapter

end OAI
end

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace RationalHitting.TMTime.Link
open Turing
variable {Γ Λ Δ : Type*} [Inhabited Γ] [Inhabited Λ] [Inhabited Δ]

attribute [local instance] OAI.RationalHitting.TMTime.Link.sumInhabited
lemma step_left (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    {a b : TM0.Cfg Γ Λ} (h : TM0.step F a=some b) :
    TM0.step (machine F G) (left a)=some (left b) := by
  rcases a with ⟨q,T⟩
  simp only [TM0.step] at h
  cases he : F q T.head with
  | none => simp [he] at h
  | some qr =>
    rcases qr with ⟨r,s⟩
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst b
    cases s <;> simp [TM0.step,machine,left,he]

lemma switch (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    {a : TM0.Cfg Γ Λ} (h : TM0.step F a=none) :
    TM0.step (machine F G) (left a)=some (right (⟨default,a.Tape⟩ : TM0.Cfg Γ Δ)) := by
  have he : F a.q a.Tape.head=none := Option.map_eq_none_iff.mp h
  simp [TM0.step,machine,left,right,he]

lemma step_right (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ) (a : TM0.Cfg Γ Δ) :
    TM0.step (machine F G) (right a)=(TM0.step G a).map right := by
  rcases a with ⟨q,T⟩
  simp only [TM0.step,machine,right,Option.map_map]
  congr 1

lemma run_left (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    (t : ℕ) {a b : TM0.Cfg Γ Λ} (h : exec (TM0.step F) t a=some b) :
    exec (TM0.step (machine F G)) t (left a)=some (left b) := by
  induction t generalizing a with
  | zero => simpa only [exec_zero,Option.some.injEq] using congrArg (fun x => left (Δ:=Δ) x) (Option.some.inj h)
  | succ t ih =>
    obtain ⟨c,hc,hr⟩ := Option.bind_eq_some_iff.mp h
    simp only [exec,step_left F G hc,Option.bind_some]
    exact ih hr

lemma run_right (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ)
    (t : ℕ) (a : TM0.Cfg Γ Δ) :
    exec (TM0.step (machine F G)) t (right a)=(exec (TM0.step G) t a).map right := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    simp only [exec,step_right]
    cases TM0.step G a <;> simp [ih]

theorem finite_sequence [Fintype Λ] [Fintype Δ]
    (F : TM0.Machine Γ Λ) (G : TM0.Machine Γ Δ) :
    ∃ (m : ℕ) (H : TM0.Machine Γ (Fin (m+1))),
      ∀ (w v : List Γ) (t u : ℕ) (a : TM0.Cfg Γ Λ) (b : TM0.Cfg Γ Δ),
        exec (TM0.step F) t (TM0.init w)=some a → TM0.step F a=none →
        a.Tape=Tape.mk₁ v → exec (TM0.step G) u (TM0.init v)=some b → TM0.step G b=none →
        ∃ c, exec (TM0.step H) (t+1+u) (TM0.init w)=some c ∧ TM0.step H c=none ∧ c.Tape=b.Tape := by
  classical
  let S : Finset (Sum Λ Δ) := Finset.univ
  have hs : TM0.Supports (machine F G) (S : Set (Sum Λ Δ)) := by
    constructor
    · simp [S]
    · intro q hq a r s hr
      simp [S]
  obtain ⟨m,H,hH⟩ := FiniteStates.finite_machine (machine F G) S hs
  refine ⟨m,H,?_⟩
  intro w v t u a b ha hh ht hb hh'
  have h1 : exec (TM0.step (machine F G)) t (TM0.init w)=some (left a) := run_left F G t ha
  have h2 : exec (TM0.step (machine F G)) 1 (left a)=some (right (TM0.init v)) := by
    simp only [exec,switch F G hh,Option.bind_some,TM0.init,ht]
  have h3 : exec (TM0.step (machine F G)) u (right (TM0.init v))=some (right b) := by
    rw [run_right,hb,Option.map_some]
  have hr := exec_trans (exec_trans h1 h2) h3
  exact hH w (t+1+u) (right b) hr (by rw [step_right,hh',Option.map_none])

end RationalHitting.TMTime.Link

namespace RationalHitting.TMTime.BinaryLift
open Turing
variable {Λ : Type*} [Inhabited Λ]
lemma run (F : TM0.Machine Bool Λ) (t : ℕ) (a : TM0.Cfg Bool Λ) :
    exec (TM0.step (machine F)) t (cfg a)=(exec (TM0.step F) t a).map cfg := by
  induction t generalizing a with
  | zero => rfl
  | succ t ih =>
    simp only [exec,step]
    cases TM0.step F a <;> simp [ih]

lemma run_init (F : TM0.Machine Bool Λ) (w : List Bool) (t : ℕ) (a : TM0.Cfg Bool Λ)
    (hr : exec (TM0.step F) t (TM0.init w)=some a) (hh : TM0.step F a=none) :
    exec (TM0.step (machine F)) t (TM0.init (w.map bit))=some (cfg a) ∧
      TM0.step (machine F) (cfg a)=none := by
  have hi : cfg (Λ:=Λ) (TM0.init w)=TM0.init (w.map bit) := by
    simp only [cfg,TM0.init,Tape.map_mk₁,bitMap]
  constructor
  · rw [←hi,run,hr,Option.map_some]
  · rw [step,hh,Option.map_none]
end RationalHitting.TMTime.BinaryLift

namespace RationalHitting.TMTime.Alphabet
open Turing
lemma tape_init {Γ : Type*} [Inhabited Γ] {b : ℕ}
    (enc : Γ → List.Vector Bool b) (h0 : enc default=List.Vector.replicate b false) (w : List Γ) :
    TM1to1.trTape h0 (Tape.mk₁ w)=Tape.mk₁ (w.flatMap (fun a => (enc a).toList)) := by
  exact congrArg TM1.Cfg.Tape (compiled_init (Λ:=Unit) (σ:=Unit) enc h0 w)
end RationalHitting.TMTime.Alphabet

namespace RationalHitting.StackLanguage.Compiler
open Turing RationalHitting.TMTime
variable {K : Type} [DecidableEq K] [Fintype K]

theorem raw_compilation (p : Program K) (ki ko : K) :
    ∃ (m : ℕ) (G : TM0.Machine (Fin 4) (Fin (m+1))) (C : ℕ), 0<C ∧
      ∀ (w xs : List Bool) (t : ℕ), w≠[] →
        Eval p (Function.update (fun _ => []) ki w)
          (Function.update (fun _ => []) ko xs.reverse) t →
        ∃ u≤C*(w.length+t+xs.length+3)^2, ∃ a,
          exec (TM0.step G) u (TM0.init (w.map InputAdapter.raw))=some a ∧
          TM0.step G a=none ∧ a.Tape=Tape.mk₁ (xs.map OutputAdapter.raw) := by
  classical
  obtain ⟨b,enc,dec,h0,hd,m₁,F,B,hB,hF⟩ := binary_compilation p
  obtain ⟨m₀,I,A,hA,hI⟩ := InputAdapter.raw_stack_input ki b enc
  obtain ⟨m₂,O,D,hD,hO⟩ := OutputAdapter.raw_stack_output ko enc dec h0 hd
  obtain ⟨m₃,J,hJ⟩ := Link.finite_sequence I (BinaryLift.machine F)
  obtain ⟨m₄,H,hH⟩ := Link.finite_sequence J O
  refine ⟨m₄,H,A+B+D+2,by omega,?_⟩
  intro w xs t hw he
  obtain ⟨i,hi,a,ha,hha,hta⟩ := hI w hw
  obtain ⟨j,hj,c,hc,hhc,e,htr,htc⟩ := hF ki w (Function.update (fun _ => []) ko xs.reverse) t he
  obtain ⟨hlift,hhlift⟩ := BinaryLift.run_init F _ j c hc hhc
  have hcle : c.Tape=Tape.mk₁ ((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)) := by
    rw [htc,StackTape.clean ko xs.reverse htr,Alphabet.tape_init]
  have hcl : (BinaryLift.cfg c).Tape=Tape.mk₁
      (((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)).map InputAdapter.bit) := by
    simp only [BinaryLift.cfg,hcle,Tape.map_mk₁]
    rfl
  obtain ⟨a₃,ha₃,hh₃,ht₃⟩ := hJ (w.map InputAdapter.raw)
    (((TM2to1.trInit ki w).flatMap (fun z => (enc z).toList)).map InputAdapter.bit)
    i j a (BinaryLift.cfg c) ha hha hta (by rw [show InputAdapter.bit = BinaryLift.bit from rfl]; exact hlift) hhlift
  have hxt : a₃.Tape=Tape.mk₁
      (((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)).map InputAdapter.bit) := ht₃.trans hcl
  obtain ⟨k,hk,a₂,ha₂,hh₂,ht₂⟩ := hO xs
  obtain ⟨a₄,ha₄,hh₄,ht₄⟩ := hH (w.map InputAdapter.raw)
    (((TM2to1.trInit ko xs.reverse).flatMap (fun z => (enc z).toList)).map InputAdapter.bit)
    (i+1+j) k a₃ a₂ ha₃ hh₃ hxt ha₂ hh₂
  refine ⟨i+1+j+1+k,?_,a₄,ha₄,hh₄,ht₄.trans ht₂⟩
  let R := w.length+t+xs.length+3
  have hi' : i≤A*R^2 := hi.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (by omega : w.length+1≤R) 2))
  have hj' : j≤B*R^2 := hj.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left (by omega : w.length+t+3≤R) 2))
  have hk' : k≤D*R^2 := hk.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (by omega : xs.length+1≤R) 2))
  have hR : 1≤R^2 := one_le_pow₀ (by dsimp [R]; omega)
  change i+1+j+1+k≤(A+B+D+2)*R^2
  linarith only [hi',hj',hk',hR]

end RationalHitting.StackLanguage.Compiler

end OAI
end


set_option autoImplicit false

namespace TKOTM

open Turing QAlgorithms.Complexity QAdvFew.PoQOracle

def mv : Dir → Fin 3
  | Dir.left => 0
  | Dir.right => 2

section
variable {m : ℕ} (G : TM0.Machine (Fin 4) (Fin (m+1)))

def stA : Fin (m+3+6) := ⟨0, by omega⟩
def stB : Fin (m+3+6) := ⟨6, by omega⟩
def stC : Fin (m+3+6) := ⟨7, by omega⟩
def stH : Fin (m+3+6) := ⟨1, by omega⟩
def stS (q : Fin (m+1)) : Fin (m+3+6) := ⟨q.val + 8, by omega⟩

def delta (s : Fin (m+3+6)) (a b : Fin (1+3)) : Fin (m+3+6) × Fin (1+3) × Fin 3 × Fin (1+3) × Fin 3 :=
  if s.val = 0 then
    (if a = 1 ∨ a = 2 then (stA, 0, 2, a, 2) else (stB, a, 0, b, 0))
  else if s.val = 6 then
    (if b = 1 ∨ b = 2 then (stB, a, 0, b, 0) else (stS default, a, 2, 2, 1))
  else if s.val = 7 then
    (if b = 1 ∨ b = 2 then (stC, b, 2, b, 2) else (stH, a, 1, b, 1))
  else if h : 8 ≤ s.val then
    (match G ⟨s.val - 8, by have := s.isLt; omega⟩ b with
    | none => (stC, a, 1, b, 1)
    | some (q', TM0.Stmt.move d) => (stS q', a, 1, b, mv d)
    | some (q', TM0.Stmt.write c) => (stS q', a, 1, c, 1))
  else (s, a, 1, b, 1)

abbrev machine : OTM := ⟨m+3, 1, delta G⟩

variable (O : Oracle)

theorem step_state (c : (machine G).Cfg) (h1 : c.state ≠ 1) (h2 : c.state ≠ 2) (h3 : c.state ≠ 3) :
    ((machine G).step O c).state = (delta G c.state (c.work c.wh) (c.query c.qh)).1 := by
  unfold OTM.step
  rw [if_neg (by rintro (h|h) <;> contradiction), if_neg h3]

theorem step_work (c : (machine G).Cfg) (h1 : c.state ≠ 1) (h2 : c.state ≠ 2) (h3 : c.state ≠ 3) :
    ((machine G).step O c).work =
      Function.update c.work c.wh (delta G c.state (c.work c.wh) (c.query c.qh)).2.1 := by
  unfold OTM.step
  rw [if_neg (by rintro (h|h) <;> contradiction), if_neg h3]

theorem step_wh (c : (machine G).Cfg) (h1 : c.state ≠ 1) (h2 : c.state ≠ 2) (h3 : c.state ≠ 3) :
    ((machine G).step O c).wh =
      c.wh + ((delta G c.state (c.work c.wh) (c.query c.qh)).2.2.1.val : ℤ) - 1 := by
  unfold OTM.step
  rw [if_neg (by rintro (h|h) <;> contradiction), if_neg h3]

theorem step_query (c : (machine G).Cfg) (h1 : c.state ≠ 1) (h2 : c.state ≠ 2) (h3 : c.state ≠ 3) :
    ((machine G).step O c).query =
      Function.update c.query c.qh (delta G c.state (c.work c.wh) (c.query c.qh)).2.2.2.1 := by
  unfold OTM.step
  rw [if_neg (by rintro (h|h) <;> contradiction), if_neg h3]

theorem step_qh (c : (machine G).Cfg) (h1 : c.state ≠ 1) (h2 : c.state ≠ 2) (h3 : c.state ≠ 3) :
    ((machine G).step O c).qh =
      c.qh + ((delta G c.state (c.work c.wh) (c.query c.qh)).2.2.2.2.val : ℤ) - 1 := by
  unfold OTM.step
  rw [if_neg (by rintro (h|h) <;> contradiction), if_neg h3]

theorem step_halt (c : (machine G).Cfg) (h1 : c.state = 1) : (machine G).step O c = c := by
  simp [OTM.step, h1]

theorem wh_le_whi (M : OTM) (c : M.Cfg) (h : c.wh ≤ c.whi) : (M.step O c).wh ≤ (M.step O c).whi := by
  unfold OTM.step
  split_ifs
  · exact h
  · exact h
  · exact h
  · exact le_max_right _ _

end

def rw4 (b : Bool) : Fin (1+3) := if b then 2 else 1

theorem rw4_bit (b : Bool) : rw4 b = 1 ∨ rw4 b = 2 := by cases b <;> simp [rw4]

theorem getI_map_rw4 (x : List Bool) (n : ℕ) :
    (x.map rw4).getI n = if n < x.length then rw4 (x.getD n false) else 0 := by
  induction x generalizing n with
  | nil => simp
  | cons b x ih =>
    cases n with
    | zero => simp
    | succ n => simp [ih]

theorem getI_map_rw4_bit (x : List Bool) (n : ℕ) (h : n < x.length) :
    (x.map rw4).getI n = 1 ∨ (x.map rw4).getI n = 2 := by
  rw [getI_map_rw4, if_pos h]; exact rw4_bit _

theorem getI_map_rw4_out (x : List Bool) (n : ℕ) (h : x.length ≤ n) :
    (x.map rw4).getI n = 0 := by
  rw [getI_map_rw4, if_neg (by omega)]

theorem nth_mk₁ (l : List (Fin 4)) (j : ℤ) :
    (Tape.mk₁ l).nth j = if 0 ≤ j then l.getI j.toNat else 0 := by
  rcases j with n | n
  · simp only [Int.ofNat_eq_natCast, Nat.cast_nonneg, if_true, Int.toNat_natCast]
    rw [Tape.mk₁, Tape.mk₂, Tape.mk'_nth_nat, ListBlank.nth_mk]
  · rw [if_neg (by have := Int.negSucc_lt_zero n; omega)]
    show (Tape.mk₁ l).left.nth n = 0
    simp [Tape.mk₁, Tape.mk₂, Tape.mk']

theorem reduceOption_map_some' (y : List Bool) : (y.map some).reduceOption = y := by
  induction y with
  | nil => rfl
  | cons b y ih => simp [List.reduceOption_cons_of_some, ih]

theorem coeL (L : List ℕ) : ((L : List ℕ) : List ℤ) = L.map (fun i : ℕ => (i:ℤ)) := by
  simp [List.map_eq_flatMap]

theorem readBits_eq (y : List Bool) (tape : ℤ → Fin (1+3)) (hi : ℤ)
    (ht : ∀ i, tape i = if 0 ≤ i ∧ i < y.length then (y.map rw4).getI i.toNat else 0)
    (hle : (y.length : ℤ) ≤ hi) : OTM.readBits tape hi = y := by
  unfold OTM.readBits
  obtain ⟨r, hr⟩ : ∃ r, (hi + 1).toNat = y.length + (r + 1) := ⟨(hi+1).toNat - y.length - 1, by omega⟩
  rw [hr, coeL, List.map_map, List.range_add, List.range_succ_eq_map, List.map_append, List.map_cons]
  have h1 : (List.range y.length).map ((fun i : ℤ => OTM.bitOf (tape i)) ∘ (fun i : ℕ => (i : ℤ))) = y.map some := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, Function.comp]
    simp only [List.length_map, List.length_range] at h1
    rw [ht, if_pos (by omega)]
    simp only [Int.toNat_natCast]
    rw [getI_map_rw4, if_pos h1, List.getD_eq_getElem _ _ h1]
    cases y[n] <;> simp [OTM.bitOf, rw4]
  have h2 : ((fun i : ℤ => OTM.bitOf (tape i)) ∘ (fun i : ℕ => (i : ℤ))) (y.length + 0) = none := by
    simp only [Function.comp]
    rw [ht, if_neg (by omega)]; simp [OTM.bitOf]
  rw [h1, List.map_cons, h2, List.takeWhile_append_of_pos (by simp only [List.mem_map]; rintro a ⟨b, -, rfl⟩; rfl), List.takeWhile_cons_of_neg (by simp),
    List.append_nil, reduceOption_map_some']

section
variable {m : ℕ} (G : TM0.Machine (Fin 4) (Fin (m+1))) (O : Oracle)

theorem nonhalt (s : Fin ((machine G).k + 6)) (h1 : s.val ≠ 1) (h2 : s.val ≠ 2) (h3 : s.val ≠ 3) :
    s ≠ 1 ∧ s ≠ 2 ∧ s ≠ 3 := by
  have hk : (machine G).k = m + 3 := rfl
  refine ⟨fun h => h1 ?_, fun h => h2 ?_, fun h => h3 ?_⟩ <;> rw [h] <;> simp

theorem dA_bit (a b : Fin (1+3)) (h : a = 1 ∨ a = 2) : delta G stA a b = (stA, 0, 2, a, 2) := by
  simp [delta, stA, h]

theorem dA_blank (a b : Fin (1+3)) (h : a = 0) : delta G stA a b = (stB, a, 0, b, 0) := by
  subst h; simp [delta, stA]

theorem dB_bit (a b : Fin (1+3)) (h : b = 1 ∨ b = 2) : delta G stB a b = (stB, a, 0, b, 0) := by
  simp [delta, stB, h]

theorem dB_blank (a b : Fin (1+3)) (h : b = 0) : delta G stB a b = (stS default, a, 2, 2, 1) := by
  subst h; simp [delta, stB]

theorem dC_bit (a b : Fin (1+3)) (h : b = 1 ∨ b = 2) : delta G stC a b = (stC, b, 2, b, 2) := by
  simp [delta, stC, h]

theorem dC_blank (a b : Fin (1+3)) (h : b = 0) : delta G stC a b = (stH, a, 1, b, 1) := by
  subst h; simp [delta, stC]

theorem dS (q : Fin (m+1)) (a b : Fin (1+3)) : delta G (stS q) a b =
    (match G q b with
    | none => (stC, a, 1, b, 1)
    | some (q', TM0.Stmt.move d) => (stS q', a, 1, b, mv d)
    | some (q', TM0.Stmt.write c) => (stS q', a, 1, c, 1)) := by
  have h0 : (stS q).val ≠ 0 := by simp [stS]
  have h6 : (stS q).val ≠ 6 := by simp [stS]
  have h7 : (stS q).val ≠ 7 := by simp [stS]
  have h8 : 8 ≤ (stS q).val := by simp [stS]
  rw [delta, if_neg h0, if_neg h6, if_neg h7, dif_pos h8]
  have : (⟨(stS q).val - 8, by have := (stS q).isLt; omega⟩ : Fin (m+1)) = q := by
    ext; simp [stS]
  rw [this]

def CopyRel (x : List Bool) (k : ℕ) (c : (machine G).Cfg) : Prop :=
  c.state = stA ∧ c.wh = k ∧ c.qh = k ∧
  (∀ i : ℤ, c.work i = if (k : ℤ) ≤ i then (x.map rw4).getI i.toNat else 0) ∧
  (∀ i : ℤ, c.query i = if 0 ≤ i ∧ i < k then (x.map rw4).getI i.toNat else 0)

def BackRel (x : List Bool) (j : ℤ) (c : (machine G).Cfg) : Prop :=
  c.state = stB ∧ c.wh = j ∧ c.qh = j ∧ (∀ i : ℤ, c.work i = 0) ∧
  (∀ i : ℤ, c.query i = if 0 ≤ i then (x.map rw4).getI i.toNat else 0)

theorem copy_init (x : List Bool) : CopyRel G x 0 ((machine G).init x) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro i
    simp only [OTM.init, OTM.symOf, Nat.cast_zero, getI_map_rw4, rw4]
    split_ifs <;> first | rfl | omega
  · intro i; simp only [OTM.init]; rw [if_neg (by omega)]

theorem copy_step (x : List Bool) (k : ℕ) (hk : k < x.length) (c : (machine G).Cfg)
    (h : CopyRel G x k c) : CopyRel G x (k+1) ((machine G).step O c) := by
  obtain ⟨hs, hw, hq, hW, hQ⟩ := h
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stA]) (by rw [hs]; simp [stA])
    (by rw [hs]; simp [stA])
  have ha : c.work c.wh = (x.map rw4).getI k := by
    rw [hW, hw, if_pos le_rfl]; simp only [Int.toNat_natCast]
  have hd : delta G c.state (c.work c.wh) (c.query c.qh) =
      (stA, 0, 2, (x.map rw4).getI k, 2) := by
    rw [hs, ha]; exact dA_bit G _ _ (getI_map_rw4_bit x k hk)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [step_state G O c n1 n2 n3, hd]
  · rw [step_wh G O c n1 n2 n3, hd, hw]; simp <;> omega
  · rw [step_qh G O c n1 n2 n3, hd, hq]; simp <;> omega
  · intro i
    rw [step_work G O c n1 n2 n3, hd, hw]
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne hik, hW]
      by_cases h1 : (k : ℤ) + 1 ≤ i
      · rw [if_pos (by omega), if_pos (by push_cast; omega)]
      · rw [if_neg (by omega), if_neg (by push_cast; omega)]
  · intro i
    rw [step_query G O c n1 n2 n3, hd, hq]
    by_cases hik : i = k
    · subst hik; simp
    · rw [Function.update_of_ne hik, hQ]
      by_cases h1 : 0 ≤ i ∧ i < k
      · rw [if_pos h1, if_pos (by push_cast; omega)]
      · rw [if_neg h1, if_neg (by push_cast; omega)]

theorem copy_end (x : List Bool) (c : (machine G).Cfg)
    (h : CopyRel G x x.length c) : BackRel G x ((x.length : ℤ) - 1) ((machine G).step O c) := by
  obtain ⟨hs, hw, hq, hW, hQ⟩ := h
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stA]) (by rw [hs]; simp [stA])
    (by rw [hs]; simp [stA])
  have ha : c.work c.wh = 0 := by
    rw [hW, hw, if_pos le_rfl]; simp only [Int.toNat_natCast]; exact getI_map_rw4_out x _ le_rfl
  have hb : c.query c.qh = 0 := by
    rw [hQ, hq, if_neg (by omega)]
  have hd : delta G c.state (c.work c.wh) (c.query c.qh) = (stB, c.work c.wh, 0, c.query c.qh, 0) := by
    rw [hs]; exact dA_blank G _ _ ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [step_state G O c n1 n2 n3, hd]
  · rw [step_wh G O c n1 n2 n3, hd, hw]; simp <;> omega
  · rw [step_qh G O c n1 n2 n3, hd, hq]; simp <;> omega
  · intro i
    rw [step_work G O c n1 n2 n3, hd, Function.update_eq_self, hW]
    split_ifs with h1
    · exact getI_map_rw4_out x _ (by omega)
    · rfl
  · intro i
    rw [step_query G O c n1 n2 n3, hd, Function.update_eq_self, hQ]
    by_cases h1 : 0 ≤ i ∧ i < x.length
    · rw [if_pos h1, if_pos h1.1]
    · by_cases h2 : 0 ≤ i
      · rw [if_neg h1, if_pos h2, getI_map_rw4_out x _ (by omega)]
      · rw [if_neg h1, if_neg h2]

theorem back_step (x : List Bool) (j : ℤ) (hj0 : 0 ≤ j) (hj : j < x.length) (c : (machine G).Cfg)
    (h : BackRel G x j c) : BackRel G x (j - 1) ((machine G).step O c) := by
  obtain ⟨hs, hw, hq, hW, hQ⟩ := h
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stB]) (by rw [hs]; simp [stB])
    (by rw [hs]; simp [stB])
  have hb : c.query c.qh = (x.map rw4).getI j.toNat := by
    rw [hQ, hq, if_pos hj0]
  have hd : delta G c.state (c.work c.wh) (c.query c.qh) = (stB, c.work c.wh, 0, c.query c.qh, 0) := by
    rw [hs]; exact dB_bit G _ _ (by rw [hb]; exact getI_map_rw4_bit x _ (by omega))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [step_state G O c n1 n2 n3, hd]
  · rw [step_wh G O c n1 n2 n3, hd, hw]; simp <;> omega
  · rw [step_qh G O c n1 n2 n3, hd, hq]; simp <;> omega
  · intro i
    rw [step_work G O c n1 n2 n3, hd, Function.update_eq_self, hW]
  · intro i
    rw [step_query G O c n1 n2 n3, hd, Function.update_eq_self, hQ]

def SimRel (a : TM0.Cfg (Fin 4) (Fin (m+1))) (c : (machine G).Cfg) : Prop :=
  c.state = stS a.q ∧ c.wh = 0 ∧ (∀ i : ℤ, c.work i = 0) ∧ ∀ i : ℤ, c.query i = a.Tape.nth (i - c.qh)

theorem back_end (x : List Bool) (c : (machine G).Cfg)
    (h : BackRel G x (-1) c) :
    SimRel G (TM0.init ((true :: x).map OAI.RationalHitting.TMTime.InputAdapter.raw))
      ((machine G).step O c) := by
  obtain ⟨hs, hw, hq, hW, hQ⟩ := h
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stB]) (by rw [hs]; simp [stB])
    (by rw [hs]; simp [stB])
  have hb : c.query c.qh = 0 := by
    rw [hQ, hq, if_neg (by omega)]
  have hd : delta G c.state (c.work c.wh) (c.query c.qh) = (stS default, c.work c.wh, 2, 2, 1) := by
    rw [hs]; exact dB_blank G _ _ hb
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [step_state G O c n1 n2 n3, hd]; rfl
  · rw [step_wh G O c n1 n2 n3, hd, hw]; simp <;> omega
  · intro i
    rw [step_work G O c n1 n2 n3, hd, Function.update_eq_self, hW]
  · intro i
    rw [step_query G O c n1 n2 n3, step_qh G O c n1 n2 n3, hd, hq]
    simp only [TM0.init, nth_mk₁]
    have hr : (true :: x).map OAI.RationalHitting.TMTime.InputAdapter.raw = (2 : Fin 4) :: x.map rw4 := by
      simp only [List.map_cons]; rfl
    rw [hr]
    by_cases hi : i = -1
    · subst hi; simp
    · rw [Function.update_of_ne hi, hQ]
      by_cases h0 : 0 ≤ i
      · rw [if_pos h0, if_pos (by simp; omega)]
        have : (i - (-1 + ((1 : Fin 3) : ℕ) - 1)).toNat = i.toNat + 1 := by simp; omega
        rw [this]; rfl
      · rw [if_neg h0, if_neg (by simp; omega)]

theorem sim_step (a a' : TM0.Cfg (Fin 4) (Fin (m+1))) (ha : TM0.step G a = some a')
    (c : (machine G).Cfg) (h : SimRel G a c) : SimRel G a' ((machine G).step O c) := by
  obtain ⟨hs, hw, hW, hQ⟩ := h
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stS]) (by rw [hs]; simp [stS])
    (by rw [hs]; simp [stS])
  rcases a with ⟨q, T⟩
  have hb : c.query c.qh = T.head := by rw [hQ, sub_self, Tape.nth_zero]
  simp only [TM0.step] at ha
  rcases hG : G q T.head with _ | ⟨q', st⟩
  · rw [hG] at ha; simp at ha
  · rw [hG] at ha
    simp only [Option.map_some, Option.some.injEq] at ha
    subst ha
    dsimp only at hs hQ ⊢
    have hG' : G q (c.query c.qh) = some (q', st) := by rw [hb]; exact hG
    have hd := dS G q (c.work c.wh) (c.query c.qh)
    rw [hG'] at hd
    cases st with
    | move d =>
      simp only at hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [step_state G O c n1 n2 n3, hs, hd]
      · rw [step_wh G O c n1 n2 n3, hs, hd, hw]; simp
      · intro i
        rw [step_work G O c n1 n2 n3, hs, hd, Function.update_eq_self, hW]
      · intro i
        rw [step_query G O c n1 n2 n3, step_qh G O c n1 n2 n3,
          hs, hd, Function.update_eq_self, hQ]
        cases d with
        | left => rw [Tape.move_left_nth]; congr 1; simp [mv]; ring
        | right => rw [Tape.move_right_nth]; congr 1; simp [mv]; ring
    | write w =>
      simp only at hd
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [step_state G O c n1 n2 n3, hs, hd]
      · rw [step_wh G O c n1 n2 n3, hs, hd, hw]; simp
      · intro i
        rw [step_work G O c n1 n2 n3, hs, hd, Function.update_eq_self, hW]
      · intro i
        rw [step_query G O c n1 n2 n3, step_qh G O c n1 n2 n3,
          hs, hd]
        simp only [Fin.val_one, Nat.cast_one, add_sub_cancel_right, Tape.write_nth]
        by_cases hi : i = c.qh
        · subst hi; simp
        · rw [Function.update_of_ne hi, hQ, if_neg (by omega)]

theorem sim_exec (u : ℕ) (a b : TM0.Cfg (Fin 4) (Fin (m+1)))
    (hr : OAI.RationalHitting.TMTime.exec (TM0.step G) u a = some b)
    (c : (machine G).Cfg) (h : SimRel G a c) : SimRel G b (((machine G).step O)^[u] c) := by
  induction u generalizing a c with
  | zero =>
    simp only [OAI.RationalHitting.TMTime.exec_zero, Option.some.injEq] at hr
    subst hr; exact h
  | succ u ih =>
    simp only [OAI.RationalHitting.TMTime.exec] at hr
    rcases ha : TM0.step G a with _ | a'
    · rw [ha] at hr; simp at hr
    · rw [ha, Option.bind_some] at hr
      rw [Function.iterate_succ_apply]
      exact ih a' hr _ (sim_step G O a a' ha c h)

def FinRel (y : List Bool) (h : ℤ) (k : ℕ) (c : (machine G).Cfg) : Prop :=
  c.state = stC ∧ c.wh = k ∧ c.qh = h + k ∧
  (∀ i : ℤ, c.work i = if 0 ≤ i ∧ i < k then (y.map rw4).getI i.toNat else 0) ∧
  (∀ i : ℤ, c.query i = if h ≤ i then (y.map rw4).getI (i - h).toNat else 0)

theorem getI_raw (y : List Bool) (n : ℕ) :
    (y.map OAI.RationalHitting.TMTime.OutputAdapter.raw).getI n = (y.map rw4).getI n := by
  induction y generalizing n with
  | nil => rfl
  | cons b y ih =>
    cases n with
    | zero => rfl
    | succ n => simp only [List.map_cons, List.getI_cons_succ]; exact ih n

theorem fin_start (y : List Bool) (a : TM0.Cfg (Fin 4) (Fin (m+1))) (ha : TM0.step G a = none)
    (ht : a.Tape = Tape.mk₁ (y.map OAI.RationalHitting.TMTime.OutputAdapter.raw))
    (c : (machine G).Cfg) (h : SimRel G a c) : FinRel G y c.qh 0 ((machine G).step O c) := by
  obtain ⟨hs, hw, hW, hQ⟩ := h
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stS]) (by rw [hs]; simp [stS])
    (by rw [hs]; simp [stS])
  rcases a with ⟨q, T⟩
  have hb : c.query c.qh = T.head := by rw [hQ, sub_self, Tape.nth_zero]
  have hG : G q T.head = none := by
    simp only [TM0.step] at ha
    rcases hG : G q T.head with _ | ⟨q', st⟩
    · rfl
    · rw [hG] at ha; simp at ha
  dsimp only at hs hQ ht
  have hG' : G q (c.query c.qh) = none := by rw [hb]; exact hG
  have hd := dS G q (c.work c.wh) (c.query c.qh)
  rw [hG'] at hd
  simp only at hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [step_state G O c n1 n2 n3, hs, hd]
  · rw [step_wh G O c n1 n2 n3, hs, hd, hw]; simp
  · rw [step_qh G O c n1 n2 n3, hs, hd]; simp
  · intro i
    rw [step_work G O c n1 n2 n3, hs, hd, Function.update_eq_self, hW]
    simp
  · intro i
    rw [step_query G O c n1 n2 n3, hs, hd, Function.update_eq_self, hQ]
    rw [ht, nth_mk₁, getI_raw]
    split_ifs <;> first | rfl | omega

theorem fin_step (y : List Bool) (h : ℤ) (k : ℕ) (hk : k < y.length) (c : (machine G).Cfg)
    (hc : FinRel G y h k c) : FinRel G y h (k+1) ((machine G).step O c) := by
  obtain ⟨hs, hw, hq, hW, hQ⟩ := hc
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stC]) (by rw [hs]; simp [stC])
    (by rw [hs]; simp [stC])
  have hb : c.query c.qh = (y.map rw4).getI k := by
    rw [hQ, hq, if_pos (by omega)]; congr; omega
  have hd : delta G c.state (c.work c.wh) (c.query c.qh) = (stC, c.query c.qh, 2, c.query c.qh, 2) := by
    rw [hs]; exact dC_bit G _ _ (by rw [hb]; exact getI_map_rw4_bit y k hk)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [step_state G O c n1 n2 n3, hd]
  · rw [step_wh G O c n1 n2 n3, hd, hw]; simp <;> omega
  · rw [step_qh G O c n1 n2 n3, hd, hq]; simp <;> omega
  · intro i
    rw [step_work G O c n1 n2 n3, hd, hw]
    by_cases hik : i = k
    · subst hik; rw [Function.update_self, hb, if_pos (by omega)]; simp
    · rw [Function.update_of_ne hik, hW]
      by_cases h1 : 0 ≤ i ∧ i < k
      · rw [if_pos h1, if_pos (by push_cast; omega)]
      · rw [if_neg h1, if_neg (by push_cast; omega)]
  · intro i
    rw [step_query G O c n1 n2 n3, hd, Function.update_eq_self, hQ]

theorem fin_end (y : List Bool) (h : ℤ) (c : (machine G).Cfg)
    (hc : FinRel G y h y.length c) :
    ((machine G).step O c).state = 1 ∧ ((machine G).step O c).wh = y.length ∧
    ((machine G).step O c).work = c.work := by
  obtain ⟨hs, hw, hq, hW, hQ⟩ := hc
  obtain ⟨n1, n2, n3⟩ := nonhalt G c.state (by rw [hs]; simp [stC]) (by rw [hs]; simp [stC])
    (by rw [hs]; simp [stC])
  have hb : c.query c.qh = 0 := by
    rw [hQ, hq, if_pos (by omega)]
    have : (h + (y.length : ℤ) - h).toNat = y.length := by omega
    rw [this]; exact getI_map_rw4_out y _ le_rfl
  have hd : delta G c.state (c.work c.wh) (c.query c.qh) = (stH, c.work c.wh, 1, c.query c.qh, 1) := by
    rw [hs]; exact dC_blank G _ _ hb
  refine ⟨?_, ?_, ?_⟩
  · rw [step_state G O c n1 n2 n3, hd]; ext; simp [stH]
  · rw [step_wh G O c n1 n2 n3, hd, hw]; simp
  · rw [step_work G O c n1 n2 n3, hd, Function.update_eq_self]

end

end TKOTM


set_option autoImplicit false

namespace TKOTM

open Turing QAlgorithms.Complexity QAdvFew.PoQOracle
open OAI.RationalHitting OAI.RationalHitting.StackLanguage

theorem tb_growth (p : TimeBound) :
    ∃ C k : ℕ, 0<C ∧ 0<k ∧ ∀ n : ℕ, 1≤n → p.eval n≤C*n^k := by
  induction p with
  | const c =>
    refine ⟨c+1,1,by omega,by omega,?_⟩
    intro n hn
    simp only [TimeBound.eval,pow_one]
    nlinarith only [hn]
  | «variable» => exact ⟨1,1,by omega,by omega,by intro n _; simp [TimeBound.eval]⟩
  | add p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C+D,k+l,by omega,by omega,?_⟩
    intro n hn
    have hp' := (hp n hn).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right hn (Nat.le_add_right k l)))
    have hq' := (hq n hn).trans (Nat.mul_le_mul_left D
      (Nat.pow_le_pow_right hn (Nat.le_add_left l k)))
    simpa only [TimeBound.eval,Nat.add_mul] using Nat.add_le_add hp' hq'
  | mul p q hp hq =>
    obtain ⟨C,k,hC,hk,hp⟩ := hp
    obtain ⟨D,l,hD,hl,hq⟩ := hq
    refine ⟨C*D,k+l,Nat.mul_pos hC hD,by omega,?_⟩
    intro n hn
    calc TimeBound.eval (p.mul q) n = p.eval n*q.eval n := rfl
      _ ≤ (C*n^k)*(D*n^l) := Nat.mul_le_mul (hp n hn) (hq n hn)
      _ = (C*D)*n^(k+l) := by rw [pow_add]; ac_rfl

section
variable {m : ℕ} (G : TM0.Machine (Fin 4) (Fin (m+1))) (O : Oracle)

theorem copy_run (x : List Bool) (k : ℕ) (hk : k ≤ x.length) :
    CopyRel G x k (((machine G).step O)^[k] ((machine G).init x)) := by
  induction k with
  | zero => exact copy_init G x
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact copy_step G O x k (by omega) _ (ih (by omega))

theorem back_run (x : List Bool) (c : (machine G).Cfg) (hc : BackRel G x ((x.length : ℤ) - 1) c)
    (t : ℕ) (ht : t ≤ x.length) :
    BackRel G x ((x.length : ℤ) - 1 - t) (((machine G).step O)^[t] c) := by
  induction t with
  | zero => simpa using hc
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have := back_step G O x ((x.length : ℤ) - 1 - t) (by omega) (by omega) _ (ih (by omega))
    have e : (x.length:ℤ) - 1 - ((t+1 : ℕ) : ℤ) = (x.length : ℤ) - 1 - t - 1 := by push_cast; ring
    rw [e]; exact this

theorem fin_run (y : List Bool) (h : ℤ) (c : (machine G).Cfg) (hc : FinRel G y h 0 c)
    (k : ℕ) (hk : k ≤ y.length) : FinRel G y h k (((machine G).step O)^[k] c) := by
  induction k with
  | zero => exact hc
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fin_step G O y h k (by omega) _ (ih (by omega))

theorem wh_run (c : (machine G).Cfg) (hc : c.wh ≤ c.whi) (t : ℕ) :
    (((machine G).step O)^[t] c).wh ≤ (((machine G).step O)^[t] c).whi := by
  induction t with
  | zero => exact hc
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact wh_le_whi O _ _ ih

theorem halts (x y : List Bool) (u : ℕ) (a : TM0.Cfg (Fin 4) (Fin (m+1)))
    (ha : OAI.RationalHitting.TMTime.exec (TM0.step G) u
      (TM0.init ((true :: x).map OAI.RationalHitting.TMTime.InputAdapter.raw)) = some a)
    (hh : TM0.step G a = none)
    (ht : a.Tape = Tape.mk₁ (y.map OAI.RationalHitting.TMTime.OutputAdapter.raw))
    (T : ℕ) (hT : 2 * x.length + u + y.length + 4 ≤ T) :
    (machine G).result O x T = some true ∧ (machine G).output O x T = y := by
  have h1 := copy_run G O x x.length le_rfl
  have h2 := copy_end G O x _ h1
  have h3 := back_run G O x _ h2 x.length le_rfl
  have e : (x.length : ℤ) - 1 - x.length = -1 := by ring
  rw [e] at h3
  have h4 := back_end G O x _ h3
  have h5 := sim_exec G O u _ a ha _ h4
  have h6 := fin_start G O y a hh ht _ h5
  have h7 := fin_run G O y _ _ h6 y.length le_rfl
  obtain ⟨e1, e2, e3⟩ := fin_end G O y _ _ h7
  have hc5 : ((machine G).step O)^[2 * x.length + u + y.length + 4] ((machine G).init x) =
      (machine G).step O (((machine G).step O)^[y.length] ((machine G).step O
        (((machine G).step O)^[u] ((machine G).step O (((machine G).step O)^[x.length]
          ((machine G).step O (((machine G).step O)^[x.length] ((machine G).init x)))))))) := by
    rw [show 2 * x.length + u + y.length + 4 =
      1 + y.length + 1 + u + 1 + x.length + 1 + x.length by ring]
    simp only [Function.iterate_add_apply, Function.iterate_one]
  have hT' : (machine G).runCfg O x T =
      (machine G).step O (((machine G).step O)^[y.length] ((machine G).step O
        (((machine G).step O)^[u] ((machine G).step O (((machine G).step O)^[x.length]
          ((machine G).step O (((machine G).step O)^[x.length] ((machine G).init x)))))))) := by
    unfold OTM.runCfg
    rw [show T = (T - (2 * x.length + u + y.length + 4)) + (2 * x.length + u + y.length + 4) by omega,
      Function.iterate_add_apply, hc5]
    exact Function.iterate_fixed (step_halt G O _ e1) _
  have hwh := wh_run G O ((machine G).init x)
    (by simp [OTM.init]) (2 * x.length + u + y.length + 4)
  rw [hc5] at hwh
  constructor
  · unfold OTM.result
    rw [hT']
    simp [e1]
  · unfold OTM.output
    rw [hT']
    apply readBits_eq y _ _ _ (by rw [← e2]; exact hwh)
    intro i
    rw [e3]
    exact h7.2.2.2.1 i

end

theorem otm_core (f : List Bool → List Bool)
    (P : Procedure _root_.id _root_.id (List.reverse ∘ f)) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ (O : Oracle) (x : List Bool),
      M.result O x (p.eval x.length) ≠ none ∧ M.output O x (p.eval x.length) = f x := by
  classical
  letI := P.finite
  letI := P.decEq
  let prog : Program P.Registers := .seq (.drop P.input) P.program
  obtain ⟨m, G, D, hD, hG⟩ := Compiler.raw_compilation prog P.input P.output
  obtain ⟨Cb, kb, hCb, hkb, hb⟩ := tb_growth P.bound
  refine ⟨machine G, Polynomial.C (D * (6 + 2 * Cb) ^ 2 + 4 + Cb) * (Polynomial.X + 1) ^ (2 * kb), ?_⟩
  intro O x
  obtain ⟨t2, ht2, h2⟩ := P.correct x
  have hsize := P.size x
  have hdrop : Eval (.drop P.input) (single P.input (true :: x)) (single P.input x) 1 := by
    have := Eval.drop P.input (single P.input (true :: x))
    simpa [single, Function.update_idem] using this
  have hall := Eval.seq hdrop h2
  obtain ⟨u, hu, a, ha, hha, hta⟩ := hG (true :: x) (f x) (1 + 1 + t2) (List.cons_ne_nil _ _)
    (by simpa [single] using hall)
  have hev : Polynomial.eval x.length
      (Polynomial.C (D * (6 + 2 * Cb) ^ 2 + 4 + Cb) * (Polynomial.X + 1) ^ (2 * kb)) =
      (D * (6 + 2 * Cb) ^ 2 + 4 + Cb) * (x.length + 1) ^ (2 * kb) := by
    simp [Polynomial.eval_mul, Polynomial.eval_pow]
  rw [hev]
  have hT : 2 * x.length + u + (f x).length + 4 ≤
      (D * (6 + 2 * Cb) ^ 2 + 4 + Cb) * (x.length + 1) ^ (2 * kb) := by
    simp only [_root_.id, Function.comp_apply, List.length_reverse] at ht2 hsize
    set N := x.length + 1 with hN
    have hN1 : 1 ≤ N := by omega
    have hB : P.bound.eval N ≤ Cb * N ^ kb := hb N hN1
    have hk1 : N ≤ N ^ kb := by
      calc N = N ^ 1 := (pow_one N).symm
        _ ≤ N ^ kb := Nat.pow_le_pow_right hN1 hkb
    have h1k : 1 ≤ N ^ kb := Nat.one_le_pow _ _ (by omega)
    have hkk : N ^ kb ≤ N ^ (2 * kb) := Nat.pow_le_pow_right hN1 (by omega)
    have hsq : N ^ (2 * kb) = N ^ kb * N ^ kb := by rw [two_mul, pow_add]
    have hE : (true :: x).length + (1 + 1 + t2) + (f x).length + 3 ≤ (6 + 2 * Cb) * N ^ kb := by
      simp only [List.length_cons]
      nlinarith
    have hu' : u ≤ D * ((6 + 2 * Cb) * N ^ kb) ^ 2 :=
      hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hE 2))
    have hu'' : u ≤ D * (6 + 2 * Cb) ^ 2 * N ^ (2 * kb) := by
      rw [hsq]; nlinarith
    have hL : (f x).length ≤ Cb * N ^ (2 * kb) := by nlinarith
    have hx : 2 * x.length + 4 ≤ 4 * N ^ (2 * kb) := by nlinarith
    nlinarith
  obtain ⟨hr, ho⟩ := halts G O x (f x) u a ha hha hta _ hT
  exact ⟨by rw [hr]; simp, ho⟩

end TKOTM

open QAlgorithms.Complexity QAdvFew.PoQOracle OAI.RationalHitting.StackLanguage in
theorem solution (f : Str → Str) (hf : OAI.RationalHitting.StackLanguage.Poly (fun w : BitWord => (⟨f w.val⟩ : BitWord))) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ (O : Oracle) (x : Str),
      M.result O x (p.eval x.length) ≠ none ∧ M.output O x (p.eval x.length) = f x := by
  obtain ⟨P0⟩ := hf
  let P1 : Procedure _root_.id _root_.id f :=
    P0.recode _root_.id _root_.id f (fun l => ⟨l⟩) (fun _ => rfl) (fun _ => rfl)
  exact TKOTM.otm_core f (Procedure.reverseWord.comp P1)

