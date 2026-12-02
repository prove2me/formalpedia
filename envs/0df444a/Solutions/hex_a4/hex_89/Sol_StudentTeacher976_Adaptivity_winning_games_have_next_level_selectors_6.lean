-- Prove2me | solution 6 for StudentTeacher976.Adaptivity.winning_games_have_next_level_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T12:16:58.523916+00:00
-- url     : https://prove2.me/submissions/ab85a4e4-1e58-4187-b588-41fe9798e516

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
import Theorems.hex_8f.hex_06.Thm_StudentTeacher976_Adaptivity_oracle_false_mem_delta
import Theorems.hex_06.hex_0d.Thm_StudentTeacher976_Adaptivity_uniform_optimal_index_local_refuter
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_e6.hex_b5.Thm_StudentTeacher976_Adaptivity_uniform_selector_from_reachable_causal_teacher_on_domain

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TupleCodec
open Turing.MultiTapeTM QAdvFew.PoQOracle

 def converter : Transducer Bool (Option Bool) where
   q₀ := none
   step
     | none, b => (some b, [])
     | some true, b => (none, [true,b])
     | some false, _ => (none, [false])
   final _ := []
   length_step_le q b := by cases q with
     | none => simp
     | some a => cases a <;> simp
   length_final_le _ := by simp

 theorem convert_nil : converter.run none [] = [] := rfl
 theorem convert_pair (a b : Bool) (w : List Bool) :
     converter.run none (a::b::w) = (if a then [true,b] else [false]) ++ converter.run none w := by
   cases a <;> rfl

 theorem convert_encoded (w v : List Bool) :
     converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       frame w ++ converter.run none v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::converter.run none (w.flatMap (fun b => [true,b]) ++ [false,false] ++ v) =
       true::b::(frame w ++ converter.run none v)
     rw [ih]

 theorem convert_tup (ws : List (List Bool)) : converter.run none (tup ws) = encList encBits ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     simp only [tup, List.flatMap_cons] at *
     rw [convert_encoded, ih, encList_cons]
     rfl

 def decodeTuple (w : List Bool) : List (List Bool) := frames (converter.run none w)

 theorem decode_tup (ws : List (List Bool)) : decodeTuple (tup ws) = ws := by
   rw [decodeTuple, convert_tup, frames_encList]
   exact List.map_id ws

 theorem converter_poly : ComputableInPolyTime (converter.run none) encBits encBits := by
   have htm (w : List Bool) := converter.computesInTimeAndSpace_toTM w
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   refine ⟨0, _, inferInstance, converter.toTM, fun w => ?_⟩
   exact htm w

 theorem decoder_poly : ComputableInPolyTime decodeTuple encBits (encList encBits) := by
   exact computableInDegree_frames.computableInPolyTime.comp converter_poly

 def encoder : Transducer Bool Bool where
   q₀ := false
   step
     | false, true => (true, [true])
     | false, false => (false, [false,false])
     | true, b => (false, [b])
   final _ := []
   length_step_le q b := by cases q <;> cases b <;> simp
   length_final_le _ := by simp

 theorem encoder_frame (w v : List Bool) : encoder.run false (frame w ++ v) =
     (w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v := by
   induction w with
   | nil => rfl
   | cons b w ih =>
     change true::b::encoder.run false (frame w ++ v) =
       true::b::((w.flatMap (fun b => [true,b]) ++ [false,false]) ++ encoder.run false v)
     rw [ih]

 theorem encoder_list (ws : List (List Bool)) : encoder.run false (encList encBits ws) = tup ws := by
   induction ws with
   | nil => rfl
   | cons w ws ih =>
     rw [encList_cons]
     change encoder.run false (frame w ++ encList encBits ws) = _
     rw [encoder_frame, ih]
     rfl

 theorem encoder_raw_poly : ComputableInPolyTime (encoder.run false) encBits encBits := by
   apply ComputableInTimeAndSpace.computableInPolyTime (t := fun n => 2*n+3) (by fun_prop)
   exact ⟨0, _, inferInstance, encoder.toTM, fun w => encoder.computesInTimeAndSpace_toTM w⟩

 theorem encode_poly : ComputableTidilyInPolyTime tup (encList encBits) encBits := by
   have hh := encoder_raw_poly.tidy.comp (ComputableTidilyInPolyTime.encode (encList encBits))
   exact hh.of_enc_eq fun ws => (encoder_list ws).symm

end StudentTeacher976.Adaptivity.TupleCodec
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 def field (s : Word) (j : ℕ) : Word := (TupleCodec.decodeTuple s).getD j []
 theorem field_poly (j : ℕ) : ComputableTidilyInPolyTime (fun s => field s j) encBits encBits :=
   (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
     (TupleCodec.decoder_poly.tidy.prod (ComputableTidilyInPolyTime.const j))

end StudentTeacher976.Adaptivity.AdviceTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
open QAdvFew.PoQOracle
open AdviceTeacherData (field)

def argument (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word) : Word :=
  tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]

theorem argument_inj (x a : Word) (t u : ℕ) (H K : List (List Word)) (C D : List Word)
    (h : argument x t H C=argument a u K D) : x=a ∧ t=u ∧ H=K ∧ C=D := by
  have hd := congrArg TupleCodec.decodeTuple h
  simp only [argument,TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
  obtain ⟨hx,hn,hH,hC⟩ := hd
  have ht := congrArg List.length hn
  simp only [List.length_replicate] at ht
  have hh := congrArg (fun w => (TupleCodec.decodeTuple w).map TupleCodec.decodeTuple) hH
  simp only [TupleCodec.decode_tup,List.map_map,Function.comp_def,List.map_id_fun] at hh
  have hc := congrArg TupleCodec.decodeTuple hC
  simp only [TupleCodec.decode_tup] at hc
  exact ⟨hx,by omega,by simpa using hh,hc⟩

def indexed (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j => (f x t H).getD j []

theorem indexed_length (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    (indexed f q x t H).length=resource q x.length := by simp [indexed]

theorem indexed_get (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word))
    (j : ℕ) (hj : j<resource q x.length) :
    (indexed f q x t H).getD j []=(f x t H).getD j [] := by
  rw [List.getD_eq_getElem _ _ (by simpa only [indexed_length] using hj)]
  simp only [indexed,List.getElem_map,List.getElem_range]

def tableValue (H : List (List Word)) (s : Word) : List Word :=
  H.getD ((field s 1).length-1) []

theorem tableValue_argument (H : List (List Word)) (x : Word) (t : ℕ)
    (K : List (List Word)) (C : List Word) : tableValue H (argument x t K C)=H.getD t [] := by
  simp only [tableValue,argument,field,TupleCodec.decode_tup,List.getD_cons_succ,
    List.getD_cons_zero,List.length_replicate,Nat.add_sub_cancel]
end StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalCharacterization

abbrev Teacher := Word → ℕ → List (List Word) → List Word

def run (teacher : Teacher) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := run teacher x t; H ++ [teacher x t H]

theorem run_length (teacher : Teacher) (x : Word) (t : ℕ) :
    (run teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,List.length_append,List.length_cons,List.length_nil,ih]

theorem run_take (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s≤t) :
    (run teacher x t).take s=run teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [run_length])
    · rw [run,List.take_append_of_le_length (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_get (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s<t) :
    (run teacher x t).getD s []=teacher x s (run teacher x s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [run,List.getD_append_right _ _ _ _ (by rw [run_length])]
      simp only [run_length,Nat.sub_self,List.getD_cons_zero]
    · rw [run,List.getD_append _ _ _ _ (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_eq_rec (teacher : Teacher) (x : Word) :
    run teacher x=Nat.rec [] (fun t past => past ++ [teacher x t past]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [run,ih]

theorem run_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (q : ℕ→ℕ) (teacher : Teacher)
    (hlegal : ∀ x t H,(teacher x t H).length=resource q x.length ∧
      ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length)
    (x : Word) (t : ℕ) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (run teacher x t) := by
  induction t with
  | zero => exact ⟨rfl,by simp [run]⟩
  | succ t ih =>
    refine ⟨run_length teacher x _,?_⟩
    intro B hB
    rcases List.mem_append.mp hB with hp | hn
    · exact ih.2 B hp
    · have he : B=teacher x t (run teacher x t) := by simpa only [List.mem_singleton] using hn
      rw [he]
      exact hlegal x t _

end StudentTeacher976.Adaptivity.CausalUniversalCharacterization
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private def haltMachine (b : Bool) : OTM where
  k := 0
  g := 0
  δ := fun _ a c => (if b then 1 else 2, a, 1, c, 1)

private theorem haltMachine_result (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).result O x 1 = some b := by
  cases b <;> rfl

private theorem altLen_const (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · intro h; exact h (List.replicate n false) (by simp)
      · exact fun h _ _ => h
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · rintro ⟨w, hw, h⟩; exact h
      · intro h; exact ⟨List.replicate n false, by simp, h⟩

 theorem empty_mem_sigma (i : ℕ) : (∅ : Language) ∈ Sigma i := by
  refine ⟨haltMachine false, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result false (fun _ => false) s)
  · intro x
    simp only [Set.mem_empty_iff_false]
    have hres : ∀ ys : List Word,
        (haltMachine false).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ False := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true False).symm

 theorem univ_mem_sigma (i : ℕ) : (Set.univ : Language) ∈ Sigma i := by
  refine ⟨haltMachine true, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) s)
  · intro x
    simp only [Set.mem_univ]
    have hres : ∀ ys : List Word,
        (haltMachine true).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ True := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true True).symm

private theorem bitOf_symOf (g : ℕ) (b : Bool) : OTM.bitOf (OTM.symOf g b) = some b := by
  cases b <;> rfl

theorem init_readBits (M : OTM) (x : Word) :
    OTM.readBits (M.init x).work (M.init x).whi = x := by
  classical
  have hmap : (List.range (x.length + 1)).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ))) =
      x.map some ++ [none] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < x.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hji : (j : ℤ) < x.length := by exact_mod_cast hj
        simp only [OTM.init, Int.natCast_nonneg, hji, and_self, if_true, Int.toNat_natCast]
        rw [List.getD_eq_getElem _ _ hj, bitOf_symOf]
      · have heq : j = x.length := by simp only [List.length_map, List.length_range] at hj1; omega
        subst j
        simp [OTM.init, OTM.bitOf, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.g + 3 by omega)]
  unfold OTM.readBits
  change ((List.map (fun j : ℤ => OTM.bitOf ((M.init x).work j))
      ((List.range ((x.length : ℤ) + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = x
  rw [← List.map_eq_flatMap, List.map_map]
  change (((List.range ((x.length : ℤ) + 1).toNat).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ)))).takeWhile
      (·.isSome)).reduceOption = x
  have hnat : ((x.length : ℤ) + 1).toNat = x.length + 1 := by omega
  rw [hnat, hmap]
  clear hmap hnat
  induction x with
  | nil => rfl
  | cons b x ih => simpa using congrArg (List.cons b) ih

private theorem haltMachine_output (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).output O x 1 = x := by
  change OTM.readBits (Function.update ((haltMachine b).init x).work 0
      (((haltMachine b).init x).work 0)) (max (x.length : ℤ) 0) = x
  rw [Function.update_eq_self, max_eq_left (by omega)]
  exact init_readBits (haltMachine b) x

 theorem inFP_id (i : ℕ) : InFP i (fun x => x) := by
  refine ⟨fun _ => false, haltMachine true, 1, ?_, ?_⟩
  · simpa using empty_mem_sigma i
  · intro x
    constructor
    · simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) x)
    · simpa using haltMachine_output true (fun _ => false) x

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem pure_word_machine (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) (O : Oracle) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  obtain ⟨M,hM⟩ := pure_function_native_realization f hf.computableInPolyTime
  obtain ⟨p,hp⟩ := hM O
  exact ⟨M,p,hp⟩

theorem pure_inFP (i : ℕ) (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) : InFP i f := by
  obtain ⟨M,p,hM⟩ := pure_word_machine f hf (fun _ => false)
  refine ⟨fun _ => false,M,p,by simpa using empty_mem_sigma i,?_⟩
  intro x
  exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.IndexLocalTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open FiniteTeacherConstraintData

abbrev Refuter := Word→ℕ→ℕ→Word→Word
def indexHistory (j : ℕ) : List (List Word) := [[List.replicate (j+1) true]]
def record (x : Word) (t j : ℕ) (y : Word) : Word := argument x t (indexHistory j) [y]
def value (H : List (List Word)) (s : Word) : List Word :=
  [((H.getD ((field s 1).length-1) []).getD
    ((field (field (field s 2) 0) 0).length-1) [])]

theorem value_record (H : List (List Word)) (x : Word) (t j : ℕ) (y : Word) :
    value H (record x t j y)=[(H.getD t []).getD j []] := by
  simp only [value,record,argument,indexHistory,List.map_cons,List.map_nil,field,
    TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.length_replicate,
    Nat.add_sub_cancel]

def adapt (s : Word) : Word :=
  tup [field s 0,field s 1,tup [tup [field s 2]],tup [field s 3]]
theorem adapt_poly : ComputableTidilyInPolyTime adapt encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have h3 := field_poly 3
  have hinner : ComputableTidilyInPolyTime (fun s : Word => tup [field s 2]) encBits encBits :=
    TupleCodec.encode_poly.comp (h2.cons' (ComputableTidilyInPolyTime.const []))
  have hindex : ComputableTidilyInPolyTime (fun s : Word => tup [tup [field s 2]]) encBits encBits :=
    TupleCodec.encode_poly.comp (hinner.cons' (ComputableTidilyInPolyTime.const []))
  have hC : ComputableTidilyInPolyTime (fun s : Word => tup [field s 3]) encBits encBits :=
    TupleCodec.encode_poly.comp (h3.cons' (ComputableTidilyInPolyTime.const []))
  unfold adapt
  exact TupleCodec.encode_poly.comp (h0.cons' (h1.cons' (hindex.cons' (hC.cons'
    (ComputableTidilyInPolyTime.const [])))))

theorem adapt_encoded (x : Word) (t j : ℕ) (y : Word) :
    adapt (tup [x,List.replicate (t+1) true,List.replicate (j+1) true,y])=record x t j y := by
  simp only [adapt,record,argument,indexHistory,List.map_cons,List.map_nil,field,
    TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]

def batch (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j => Z x t j ((f x t H).getD j [])

theorem batch_length (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) :
    (batch Z f q x t H).length=resource q x.length := by simp only [batch,List.length_map,List.length_range]

theorem batch_get (Z : Refuter) (f : Student) (q : ℕ→ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) (j : ℕ) (hj : j<resource q x.length) :
    (batch Z f q x t H).getD j []=Z x t j ((f x t H).getD j []) := by
  rw [List.getD_eq_getElem _ _ (by simpa only [batch_length] using hj)]
  simp only [batch,List.getElem_map,List.getElem_range]

theorem batch_legal {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (Z : Refuter) (hZ : ∀ x t j y,(Z x t j y).length=P.refutationLength.eval x.length)
    (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    (batch Z f q x t H).length=resource q x.length ∧
      ∀ z∈batch Z f q x t H,z.length=P.refutationLength.eval x.length := by
  refine ⟨batch_length Z f q x t H,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact hZ x t j _
end StudentTeacher976.Adaptivity.IndexLocalTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SequentialNextLevelLift
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem sigma_lift (i : ℕ) {L : Language} (hL : L∈Sigma i) : L∈Sigma (i+1) := by
  classical
  let O : Oracle := fun x => decide (x∈L)
  have hO : {x | O x=true}∈Sigma i := by simpa [O] using hL
  obtain ⟨F,hF,hFs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp (oracle_false_mem_delta i O hO)
  let G := fun s => [!(F s).headD false]
  have hg : ComputableTidilyInPolyTime (fun s : Word => [!s.headD false]) encBits encBits := by fun_prop
  have hG : InFP i G := uniform_oracle_function_composition i F _ hF (pure_inFP i _ hg)
  have hd : L∈Delta i := by
    apply (delta_decision_iff_uniform_boolean_function i _).mpr
    refine ⟨G,hG,?_⟩
    intro x
    have hx : (F x).headD false=true ↔ x∉L := by simpa [O] using (hFs x).symm
    simp only [G,List.headD_cons,Bool.not_eq_true',Bool.eq_false_iff,ne_eq]
    exact not_not.symm.trans (not_congr hx).symm
  obtain ⟨A,M,p,hA,ht,he⟩ := hd
  have hh := clocked_oracle_language_in_next_level i A hA M p
  have heq : L={x : Word | M.result A x (p.eval x.length)=some true} := Set.ext he
  rwa [←heq] at hh

theorem inFP_lift (i : ℕ) {F : Word → Word} (hF : InFP i F) : InFP (i+1) F := by
  obtain ⟨O,M,p,hO,hm⟩ := hF
  exact ⟨O,M,p,sigma_lift i hO,hm⟩

theorem delta_lift (i : ℕ) {L : Language} (hL : L∈Delta i) : L∈Delta (i+1) := by
  obtain ⟨O,M,p,hO,ht,he⟩ := hL
  exact ⟨O,M,p,sigma_lift i hO,ht,he⟩
end StudentTeacher976.Adaptivity.SequentialNextLevelLift
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OptimalRefuterSelectorConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def calls (s : Word) : Word :=
  tup ((List.range (TupleCodec.decodeTuple (field s 3)).length).map fun j =>
    tup [field s 0,field s 1,List.replicate (j+1) true,
      (TupleCodec.decodeTuple (field s 3)).getD j []])

theorem calls_poly : ComputableTidilyInPolyTime calls encBits encBits := by
  have h3 := field_poly 3
  have hC := TupleCodec.decoder_poly.tidy.comp h3
  have hn := (ComputableTidilyInPolyTime.length_list encBits).comp hC
  unfold calls
  apply TupleCodec.encode_poly.comp
  apply ComputableTidilyInPolyTime.mapWithInput (ComputableTidilyInPolyTime.range.comp hn)
  have hs : ComputableTidilyInPolyTime (fun p : Word×ℕ => p.1) (encPair encBits encUnary) encBits := by fun_prop
  have hj : ComputableTidilyInPolyTime (fun p : Word×ℕ => p.2) (encPair encBits encUnary) encUnary := by fun_prop
  have hx := (field_poly 0).comp hs
  have ht := (field_poly 1).comp hs
  have hc := hC.comp hs
  have hy := (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) ([] : Word)).comp (hc.prod hj)
  have hjword : ComputableTidilyInPolyTime (fun p : Word×ℕ => List.replicate (p.2+1) true)
      (encPair encBits encUnary) encBits := by
    convert (ComputableTidilyInPolyTime.encode encUnary).comp
      (g := fun p : Word×ℕ => p.2+1) (by fun_prop) using 1
    funext p
    exact (encUnary_apply _).symm
  exact TupleCodec.encode_poly.comp (hx.cons' (ht.cons' (hjword.cons' (hy.cons' (ComputableTidilyInPolyTime.const [])))))

theorem selector (i : ℕ) (R : SearchRelation) (r q : ℕ→ℕ)
    (hr : PolyTimeLength r) (hq : PolyTimeLength q) (hgame : R∈ST i r q) :
    ∃ F : Word→Word,InFP (i+1) F ∧ ∀ x,R x (F x) := by
  obtain ⟨P,f,hf,hs,hw⟩ := hgame
  obtain ⟨Z,T,hT,hTs,hZ,hopt⟩ := uniform_optimal_index_local_refuter i P r q hr hq f hf
    (fun x t H ht hH => (hs.1.choose_spec x t H ht hH).1)
  let teacher := fun (x : Word) (t : ℕ) (_H : List (List Word)) (C : List Word) =>
    (List.range C.length).map fun j => Z x t j (C.getD j [])
  obtain ⟨M,hM,hMs⟩ := uniform_oracle_batch_map (i+1) T hT
  let U := fun s => M (calls s)
  have hU : InFP (i+1) U := uniform_oracle_function_composition (i+1) calls M
    (pure_inFP (i+1) _ calls_poly) hM
  have hUs (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word) :
      U (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C) := by
    simp only [U,calls,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,hMs,
      List.map_map,Function.comp_def,hTs,teacher]
  have hwidth (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word) :
      (teacher x t H C).length=C.length ∧
      ∀ z∈teacher x t H C,z.length=P.refutationLength.eval x.length := by
    refine ⟨by simp only [teacher,List.length_map,List.length_range],?_⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
    exact (hZ x t j _).1
  have hhonest (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word) (j : ℕ) (hj : j<C.length) :
      P.test x (C.getD j []) ((teacher x t H C).getD j []) → R x (C.getD j []) := by
    have he : (teacher x t H C).getD j []=Z x t j (C.getD j []) := by
      rw [List.getD_eq_getElem _ _ (by simpa only [teacher,List.length_map,List.length_range] using hj)]
      simp only [teacher,List.getElem_map,List.getElem_range]
    rw [he]
    exact (hZ x t j _).2
  let Q : RefutablePresentation (i+1) R :=
    { answerBound := P.answerBound
      refutationLength := P.refutationLength
      test := P.test
      efficient := SequentialNextLevelLift.delta_lift i P.efficient
      total := P.total
      bounded := P.bounded
      represents := P.represents }
  obtain ⟨S,hS,hSs⟩ := hf
  have hf' : UniformStudent (i+1) f := ⟨S,SequentialNextLevelLift.inFP_lift i hS,hSs⟩
  obtain ⟨F,hF,hFs⟩ := uniform_selector_from_reachable_causal_teacher_on_domain (i+1) Q
    r q hr hq f hf' hs hw teacher Set.univ ⟨U,hU,hUs⟩
    (by intro x hx t ht;exact hwidth x t [] _)
    (by intro x hx t ht j hj hp;exact hhonest x t [] _ j hj hp)
  exact ⟨F,hF,fun x => hFs x (Set.mem_univ x)⟩
end StudentTeacher976.Adaptivity.OptimalRefuterSelectorConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (r q : ℕ → ℕ)
    (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (hgame : R∈ST i r q) :
    ∃ F : Word → Word,InFP (i+1) F ∧ ∀ x,R x (F x) := OptimalRefuterSelectorConnection.selector i R r q hr hq hgame
end
