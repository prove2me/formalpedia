-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.advised_games_on_promised_domains_have_next_level_selectors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T14:31:16.74715+00:00
-- url     : https://prove2.me/submissions/8089a74f-e392-4be2-9212-f98478fa7539

import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
import Theorems.hex_8f.hex_06.Thm_StudentTeacher976_Adaptivity_oracle_false_mem_delta
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_a9.hex_c7.Thm_StudentTeacher976_Adaptivity_next_level_honest_teacher
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_c0.hex_59.Thm_StudentTeacher976_Adaptivity_advice_reachable_teacher_selector_on_domain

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
namespace StudentTeacher976.Adaptivity.AdviceFunctionEmbedding
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

theorem uniform (i : ℕ) (F : Word→Word) (hF : InFP i F) : InFPAdvice i F := by
  let G := fun s => F (field s 0)
  have hG : InFP i G := uniform_oracle_function_composition i _ F (pure_inFP i _ (field_poly 0)) hF
  refine ⟨G,0,fun _ => [],hG,by simp,?_⟩
  intro x
  simp only [G,field,TupleCodec.decode_tup,List.getD_cons_zero]
end StudentTeacher976.Adaptivity.AdviceFunctionEmbedding
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedWinningGameUpper
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

theorem advice_lift (i : ℕ) {F : Word→Word} (hF : InFPAdvice i F) : InFPAdvice (i+1) F := by
  obtain ⟨G,b,a,hG,hb,hGs⟩ := hF
  exact ⟨G,b,a,SequentialNextLevelLift.inFP_lift i hG,hb,hGs⟩


end StudentTeacher976.Adaptivity.AdvisedWinningGameUpper
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteHonestTeacherExtension
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def singletonArgument (s : Word) : Word := tup [field s 0,tup [field s 1]]
theorem singletonArgument_poly : ComputableTidilyInPolyTime singletonArgument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hs : ComputableTidilyInPolyTime (fun s : Word => tup [field s 1]) encBits encBits :=
    TupleCodec.encode_poly.comp (h1.cons' (ComputableTidilyInPolyTime.const []))
  unfold singletonArgument
  exact TupleCodec.encode_poly.comp (h0.cons' (hs.cons' (ComputableTidilyInPolyTime.const [])))

theorem pointwise_refuter (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R) :
    ∃ F : Word→Word,InFP (i+1) F ∧ ∀ x y,
      (F (tup [x,y])).length=P.refutationLength.eval x.length ∧
      (P.test x y (F (tup [x,y])) → R x y) := by
  obtain ⟨teacher,T,hT,hTs,hlegal,hhonest⟩ := next_level_honest_teacher i R P
  let F := fun s => field (T (singletonArgument s)) 0
  have hF : InFP (i+1) F := uniform_oracle_function_composition (i+1) _ _
    (uniform_oracle_function_composition (i+1) singletonArgument T
      (pure_inFP (i+1) _ singletonArgument_poly) hT)
    (pure_inFP (i+1) _ (field_poly 0))
  have he (x y : Word) : F (tup [x,y])=(teacher x [y]).getD 0 [] := by
    simp only [F,singletonArgument,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,hTs]
  refine ⟨F,hF,?_⟩
  intro x y
  rw [he]
  have hlen := (hlegal x [y]).1
  refine ⟨(hlegal x [y]).2 _ ?_,?_⟩
  · rw [List.getD_eq_getElem _ _ (by rw [hlen];simp)]
    exact List.getElem_mem _
  · intro hp
    obtain ⟨v,hv,hR⟩ := hhonest x [y] ⟨0,by simp,by simpa only [List.getD_cons_zero] using hp⟩
    simpa only [List.mem_singleton.mp hv] using hR


end StudentTeacher976.Adaptivity.FiniteHonestTeacherExtension
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdvisedGameDomainUpper
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

def calls (s : Word) : Word := tup ((TupleCodec.decodeTuple (field s 1)).map fun y => tup [field s 0,y])
theorem calls_poly : ComputableTidilyInPolyTime calls encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hd := TupleCodec.decoder_poly.tidy.comp h1
  unfold calls
  apply TupleCodec.encode_poly.comp
  apply ComputableTidilyInPolyTime.mapWithInput hd
  apply TupleCodec.encode_poly.comp
  fun_prop

def history (f : Student) (teacher : Word→List Word→List Word) (x : Word) : ℕ→List (List Word)
  | 0 => []
  | t+1 => let H := history f teacher x t;H++[teacher x (f x t H)]
theorem history_length (f : Student) (teacher : Word→List Word→List Word) (x : Word) (t : ℕ) :
    (history f teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [history,List.length_append,List.length_cons,List.length_nil,ih]

theorem selector (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (domain : Set Word) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hcount : ∀ x∈domain,∀ t H,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : ∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x∈domain,R x (S x) := by
  obtain ⟨F,hF,hFs⟩ := FiniteHonestTeacherExtension.pointwise_refuter i P
  obtain ⟨B,hB,hBs⟩ := uniform_oracle_batch_map (i+1) F hF
  let teacher := fun (x : Word) (C : List Word) => C.map (fun y => F (tup [x,y]))
  let T := fun s => B (calls s)
  have hT : InFP (i+1) T := uniform_oracle_function_composition (i+1) calls B
    (pure_inFP (i+1) _ calls_poly) hB
  have hTs (x : Word) (C : List Word) : T (tup [x,tup C])=tup (teacher x C) := by
    simp only [T,calls,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
      hBs,List.map_map,Function.comp_def,teacher]
  have hwidth (x : Word) (C : List Word) : (teacher x C).length=C.length ∧
      ∀ z∈teacher x C,z.length=P.refutationLength.eval x.length := by
    refine ⟨by simp only [teacher,List.length_map],?_⟩
    intro z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact (hFs x y).1
  have hhonest (x : Word) (C : List Word) (j : ℕ) (hj : j<C.length) :
      P.test x (C.getD j []) ((teacher x C).getD j []) → R x (C.getD j []) := by
    have he : (teacher x C).getD j []=F (tup [x,C.getD j []]) := by
      rw [List.getD_eq_getElem _ _ (by simpa only [teacher,List.length_map] using hj)]
      simp only [teacher,List.getElem_map,List.getD_eq_getElem _ _ hj]
    rw [he]
    exact (hFs x _).2
  let H := history f teacher
  have hlegal (x : Word) (hx : x∈domain) (t : ℕ) (ht : t≤resource r x.length) :
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H x t) := by
    refine ⟨history_length f teacher x t,?_⟩
    induction t with
    | zero => simp [H,history]
    | succ t ih =>
      have hp : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H x t) :=
        ⟨history_length f teacher x t,ih (by omega)⟩
      have hc := hcount x hx t (H x t) (by omega) hp
      intro C hC
      rcases List.mem_append.mp hC with hprev | hnew
      · exact hp.2 C hprev
      · have he : C=teacher x (f x t (H x t)) := by simpa only [List.mem_singleton] using hnew
        subst C
        exact ⟨(hwidth x _).1.trans hc,(hwidth x _).2⟩
  let Q : RefutablePresentation (i+1) R :=
    { answerBound := P.answerBound
      refutationLength := P.refutationLength
      test := P.test
      efficient := SequentialNextLevelLift.delta_lift i P.efficient
      total := P.total
      bounded := P.bounded
      represents := P.represents }
  obtain ⟨G,hG,hGs⟩ := hf
  have hf' : ∃ G : Word→Word,InFPAdvice (i+1) G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H) :=
    ⟨G,AdvisedWinningGameUpper.advice_lift i hG,hGs⟩
  have hqueries (x : Word) (hx : x∈domain) (t : ℕ) (ht : t<resource r x.length) :
      (f x t (H x t)).length=resource q x.length := hcount x hx t _ ht (hlegal x hx t ht.le)
  apply advice_reachable_teacher_selector_on_domain (i+1) Q r q hr hq domain f hf' hwin teacher
    ⟨T,AdviceFunctionEmbedding.uniform (i+1) T hT,hTs⟩ H
    (fun _ => rfl) (fun _ _ => rfl) hqueries
  · intro x hx t ht
    exact ⟨(hwidth x _).1.trans (hqueries x hx t ht),(hwidth x _).2⟩
  · intro x hx t ht j hj hp
    have hj' : j<(f x t (H x t)).length := by rw [hqueries x hx t ht];exact hj
    exact hhonest x _ j hj' hp
end StudentTeacher976.Adaptivity.AdvisedGameDomainUpper
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (domain : Set Word) (f : Student)
    (hf : ∃ G : Word→Word,InFPAdvice i G ∧ ∀ x t H,
      G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hcount : ∀ x∈domain,∀ t H,t<resource r x.length →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : ∀ x∈domain,∀ K,HistoryShape (resource r x.length) (resource q x.length)
      (P.refutationLength.eval x.length) K →
      ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
        P.test x ((f x t (K.take t)).getD j []) ((K.getD t []).getD j [])) :
    ∃ S : Word→Word,InFPAdvice (i+1) S ∧ ∀ x∈domain,R x (S x) := AdvisedGameDomainUpper.selector i P r q hr hq domain f hf hcount hwin
end
