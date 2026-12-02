-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_student_full_shape_normalization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:06:32.374962+00:00
-- url     : https://prove2.me/submissions/e318fd97-25eb-48ed-9077-a081648198f0

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
import Theorems.hex_8f.hex_06.Thm_StudentTeacher976_Adaptivity_oracle_false_mem_delta
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_4d.hex_fd.Thm_StudentTeacher976_Adaptivity_uniform_student_legal_output_bounds

set_option autoImplicit false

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
namespace StudentTeacher976.Adaptivity.AdvisedQueryArityData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def pad (n : ℕ) (C : List Word) : List Word := (C++List.replicate n []).take n
theorem pad_length (n : ℕ) (C : List Word) : (pad n C).length=n := by
  simp only [pad,List.length_take,List.length_append,List.length_replicate]
  exact Nat.min_eq_left (by omega)
theorem pad_getD (n : ℕ) (C : List Word) (j : ℕ) (hj : j<n) :
    (pad n C).getD j []=C.getD j [] := by
  have ht : (pad n C).getD j []=(C++List.replicate n []).getD j [] := by
    simp only [pad,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]
  rw [ht]
  by_cases hc : j<C.length
  · exact List.getD_append _ _ _ _ hc
  · rw [List.getD_append_right _ _ _ _ (by omega),List.getD_eq_default (l := C) (d := []) (by omega)]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_getD_replicate_default_eq]

def nonemptyInput (x : Word) : Word := x++List.replicate (1-x.length) false
theorem nonemptyInput_length (x : Word) : (nonemptyInput x).length=max 1 x.length := by
  simp only [nonemptyInput,List.length_append,List.length_replicate]
  omega
theorem nonemptyInput_poly : ComputableTidilyInPolyTime nonemptyInput encBits encBits := by
  have hn : ComputableTidilyInPolyTime (fun x : Word => 1-x.length) encBits encUnary := by fun_prop
  have hp := (ComputableTidilyInPolyTime.bitsReplicate false).comp hn
  exact ComputableTidilyInPolyTime.bitsAppend (by fun_prop) hp

theorem from_zero (i : ℕ) {F : Word→Word} (hF : InFP 0 F) : InFP i F := by
  induction i with
  | zero => exact hF
  | succ i ih => exact SequentialNextLevelLift.inFP_lift i ih

def resourceWord (q : ℕ→ℕ) (x : Word) : Word := List.replicate (resource q x.length) true
theorem resourceWord_inFP (i : ℕ) (q : ℕ→ℕ) (hq : PolyTimeLength q) : InFP i (resourceWord q) := by
  have h := uniform_oracle_function_composition 0 nonemptyInput
    (fun x => List.replicate (q x.length) true) (pure_inFP 0 _ nonemptyInput_poly) hq
  apply from_zero i
  change InFP 0 (fun x : Word => List.replicate (q (max 1 x.length)) true)
  simpa only [nonemptyInput_length] using h

def post (s : Word) : Word := tup (pad (field s 1).length (TupleCodec.decodeTuple (field s 0)))
theorem post_poly : ComputableTidilyInPolyTime post encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hC := TupleCodec.decoder_poly.tidy.comp h0
  have hn := ComputableTidilyInPolyTime.length_bits.comp h1
  have hp : ComputableTidilyInPolyTime (fun s : Word => List.replicate (field s 1).length ([] : Word))
      encBits (encList encBits) := ComputableTidilyInPolyTime.replicate hn (ComputableTidilyInPolyTime.const [])
  have ha : ComputableTidilyInPolyTime
      (fun s : Word => TupleCodec.decodeTuple (field s 0)++List.replicate (field s 1).length ([] : Word))
      encBits (encList encBits) := by fun_prop
  unfold post pad
  apply TupleCodec.encode_poly.comp
  fun_prop
end StudentTeacher976.Adaptivity.AdvisedQueryArityData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedStudentShape
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdvisedQueryArityData (resourceWord resourceWord_inFP)

def stopped (r : ℕ→ℕ) (g : Student) : Student :=
  fun x t H => if t<resource r x.length then g x t H else []
def roundPost (s : Word) : Word :=
  if (field (field s 0) 1).length≤(field (field s 1) 1).length then field (field s 1) 0 else []
theorem roundPost_poly : ComputableTidilyInPolyTime roundPost encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hi := h1.comp h0
  have hr := h1.comp h1
  have hc := h0.comp h1
  unfold roundPost
  fun_prop


end StudentTeacher976.Adaptivity.AdvisedStudentShape
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.UniformStudentShape
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdvisedQueryArityData (pad pad_length pad_getD resourceWord resourceWord_inFP post post_poly)
open AdvisedStudentShape (stopped roundPost roundPost_poly)

theorem normalize (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : UniformStudent i f) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧
      (∀ x t H j,t<resource r x.length → j<resource q x.length →
        (g x t H).getD j []=(f x t H).getD j []) ∧
      (StudentWins P r q g ↔ StudentWins P r q f) := by
  obtain ⟨G,hG,hGs⟩ := hf
  let Q := fun s : Word => resourceWord q (field s 0)
  have hQ : InFP i Q := uniform_oracle_function_composition i (fun s => field s 0) (resourceWord q)
    (pure_inFP i _ (field_poly 0)) (resourceWord_inFP i q hq)
  let A := fun s => post (tup [G s,Q s])
  have hA : InFP i A := uniform_oracle_function_composition i _ post
    (uniform_oracle_function_pairing i G Q hG hQ) (pure_inFP i _ post_poly)
  let g : Student := fun x t H => pad (resource q x.length) (f x t H)
  have hAs (x : Word) (t : ℕ) (H : List (List Word)) :
      A (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H) := by
    simp only [A,post,Q,resourceWord,hGs,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.length_replicate,g]
  let U := fun s : Word => resourceWord r (field s 0)
  have hU : InFP i U := uniform_oracle_function_composition i (fun s => field s 0) (resourceWord r)
    (pure_inFP i _ (field_poly 0)) (resourceWord_inFP i r hr)
  let L := fun s => tup [A s,U s]
  have hL : InFP i L := uniform_oracle_function_pairing i A U hA hU
  let F := fun s => roundPost (tup [s,L s])
  have hF : InFP i F := uniform_oracle_function_composition i _ roundPost
    (uniform_oracle_input_retention i L hL) (pure_inFP i _ roundPost_poly)
  have hFs (x : Word) (t : ℕ) (H : List (List Word)) :
      F (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (stopped r g x t H) := by
    simp only [F,roundPost,L,U,resourceWord,hAs,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.length_replicate]
    by_cases ht : t<resource r x.length
    · have hle : t+1≤resource r x.length := by omega
      simp only [hle,ite_true,stopped,ht,ite_true]
    · have hle : ¬t+1≤resource r x.length := by omega
      simp [hle,stopped,ht,tup]
  obtain ⟨b,hb⟩ := uniform_student_legal_output_bounds i (stopped r g) ⟨F,hF,hFs⟩ r q hr hq P.refutationLength
  have hshape : StudentShape P r q (stopped r g) := by
    constructor
    · refine ⟨b,?_⟩
      intro x t H ht hH
      exact ⟨by simp only [stopped,if_pos ht,g];exact pad_length _ _,(hb x t H ht hH).2⟩
    · intro x t H ht
      simp only [stopped,if_neg (Nat.not_lt.mpr ht)]
  have hfirst (x : Word) (t : ℕ) (H : List (List Word)) (j : ℕ)
      (ht : t<resource r x.length) (hj : j<resource q x.length) :
      (stopped r g x t H).getD j []=(f x t H).getD j [] := by
    simpa only [stopped,if_pos ht,g] using pad_getD (resource q x.length) (f x t H) j hj
  refine ⟨stopped r g,⟨F,hF,hFs⟩,hshape,hfirst,?_⟩
  constructor
  · intro hw x H hH
    obtain ⟨t,ht,j,hj,hp⟩ := hw x H hH
    rw [hfirst x t (H.take t) j ht hj] at hp
    exact ⟨t,ht,j,hj,hp⟩
  · intro hw x H hH
    obtain ⟨t,ht,j,hj,hp⟩ := hw x H hH
    refine ⟨t,ht,j,hj,?_⟩
    rw [hfirst x t (H.take t) j ht hj]
    exact hp
end StudentTeacher976.Adaptivity.UniformStudentShape
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (f : Student)
    (hf : UniformStudent i f) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P r q g ∧
      (∀ x t H j,t<resource r x.length → j<resource q x.length →
        (g x t H).getD j []=(f x t H).getD j []) ∧
      (StudentWins P r q g ↔ StudentWins P r q f) := UniformStudentShape.normalize i P r q hr hq f hf
end
