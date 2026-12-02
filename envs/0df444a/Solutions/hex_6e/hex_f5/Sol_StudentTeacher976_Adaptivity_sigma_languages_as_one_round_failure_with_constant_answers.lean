-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.sigma_languages_as_one_round_failure_with_constant_answers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T15:32:32.256823+00:00
-- url     : https://prove2.me/submissions/7e57342b-2976-4360-9ab4-a2b22766eab0

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation
import Theorems.hex_9c.hex_5a.Thm_StudentTeacher976_Adaptivity_uniform_student_full_shape_normalization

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
namespace StudentTeacher976.Adaptivity.ConstantAnswerTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def relation (L : Language) (x y : Word) : Prop := y=[true] ∨ (y=[] ∧ x∉L)
def predicate {i : ℕ} {L : Language} (W : WitnessPresentation i L) (x y z : Word) : Prop :=
  y=[true] ∨ (y=[] ∧ ¬W.test x z)
def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def pairArgument (s : Word) : Word := tup [field s 0,field s 2]
def post (u : Word) : Word :=
  [decide (triple (field u 0)=field u 0) &&
    (decide (field (field u 0) 1=[true]) ||
      (decide (field (field u 0) 1=[]) && !(field u 1).headD false))]

theorem pair_mem (V : Word→Word→Prop) (x y : Word) :
    (∃ a b,tup [x,y]=tup [a,b] ∧ V a b) ↔ V x y := by
  constructor
  · rintro ⟨a,b,he,hv⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact hv
  · exact fun hv => ⟨x,y,rfl,hv⟩
theorem pairArgument_poly : ComputableTidilyInPolyTime pairArgument encBits encBits := by
  have h0 := field_poly 0
  have h2 := field_poly 2
  unfold pairArgument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem post_poly : ComputableTidilyInPolyTime post encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have ht : ComputableTidilyInPolyTime triple encBits encBits := by
    unfold triple
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hy := h1.comp h0
  unfold post
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem efficient (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ predicate W x y z}∈Delta i := by
  classical
  obtain ⟨D,hD,hDs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp W.efficient
  have hbit (x z : Word) : (D (tup [x,z])).headD false=true ↔ W.test x z :=
    (hDs _).symm.trans (pair_mem W.test x z)
  let A := fun s => D (pairArgument s)
  have hA : InFP i A := uniform_oracle_function_composition i _ D
    (pure_inFP i _ pairArgument_poly) hD
  let F := fun s => post (tup [s,A s])
  have hF : InFP i F := uniform_oracle_function_composition i _ post
    (uniform_oracle_input_retention i A hA) (pure_inFP i _ post_poly)
  have hFe (x y z : Word) : (F (tup [x,y,z])).headD false=true ↔ predicate W x y z := by
    simp only [F,post,A,pairArgument,triple,field,TupleCodec.decode_tup,
      List.getD_cons_zero,List.getD_cons_succ,List.headD_cons,Bool.and_eq_true_iff,
      Bool.or_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq,hbit,predicate]
    tauto
  have hcanon (s : Word) (h : (F s).headD false=true) : triple s=s := by
    simp only [F,post,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
      List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨F,hF,?_⟩
  intro s
  constructor
  · rintro ⟨x,y,z,rfl,h⟩
    exact (hFe x y z).mpr h
  · intro h
    have hc := hcanon s h
    refine ⟨field s 0,field s 1,field s 2,hc.symm,?_⟩
    apply (hFe _ _ _).mp
    change (F (triple s)).headD false=true
    rwa [hc]

theorem presentation (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ P : RefutablePresentation i (relation L),P.refutationLength=W.length := by
  classical
  let P : RefutablePresentation i (relation L) :=
    { answerBound := 1
      refutationLength := W.length
      test := predicate W
      efficient := efficient i L W
      total := fun _ => ⟨[true],Or.inl rfl⟩
      bounded := by
        intro x y hy
        rcases hy with rfl | ⟨rfl,_⟩ <;> simp
      represents := by
        intro x y
        constructor
        · intro hy z hz
          rcases hy with h1 | ⟨h0,hnot⟩
          · exact Or.inl h1
          · exact Or.inr ⟨h0,fun hp => hnot ((W.represents x).mpr ⟨z,hz,hp⟩)⟩
        · intro hall
          by_cases h1 : y=[true]
          · exact Or.inl h1
          have h0 := (hall (List.replicate (W.length.eval x.length) false) (by simp)).resolve_left h1
          refine Or.inr ⟨h0.1,?_⟩
          intro hx
          obtain ⟨z,hz,hztest⟩ := (W.represents x).mp hx
          exact ((hall z hz).resolve_left h1).2 hztest }
  exact ⟨P,rfl⟩
end StudentTeacher976.Adaptivity.ConstantAnswerTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OneRoundFailureCompleteness
open QAdvFew.PoQOracle Turing.MultiTapeTM
open ConstantAnswerTeacherData

theorem realization (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1)) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R) (f : Student),
      UniformStudent i f ∧ StudentShape P (fun _ => 1) (fun _ => 1) f ∧
      (∀ x,R x [true]) ∧ (∀ x,R x [] ↔ x∉L) ∧
      ∀ x,x∈L ↔ ∃ H : List (List Word),
        HistoryShape 1 1 (P.refutationLength.eval x.length) H ∧
        ∀ t,t<1 → ∀ j,j<1 →
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by
  classical
  obtain ⟨W⟩ := sigma_witness_presentation i L hL
  obtain ⟨P,_⟩ := presentation i L W
  let f : Student := fun _ _ _ => [[]]
  have hf : UniformStudent i f :=
    ⟨fun _ => tup [[]],pure_inFP i _ (ComputableTidilyInPolyTime.const (tup [[]])),fun _ _ _ => rfl⟩
  have htime : PolyTimeLength (fun _ => 1) :=
    pure_inFP 0 _ (ComputableTidilyInPolyTime.const (List.replicate 1 true))
  obtain ⟨g,hg,hs,hfirst,_⟩ := uniform_student_full_shape_normalization i P (fun _ => 1) (fun _ => 1)
    htime htime f hf
  have hzero (x : Word) : relation L x [] ↔ x∉L := by simp [relation]
  have hcandidate (x : Word) (H : List (List Word)) : (g x 0 H).getD 0 []=[] := by
    simpa only [f,List.getD_cons_zero] using hfirst x 0 H 0 (by simp [resource]) (by simp [resource])
  refine ⟨relation L,P,g,hg,hs,fun _ => Or.inl rfl,hzero,?_⟩
  intro x
  constructor
  · intro hx
    have hbad : ¬∀ z : Word,z.length=P.refutationLength.eval x.length → P.test x [] z := by
      intro hall
      exact ((hzero x).mp ((P.represents x []).mpr hall)) hx
    push_neg at hbad
    obtain ⟨z,hz,hp⟩ := hbad
    refine ⟨[[z]],⟨rfl,?_⟩,?_⟩
    · intro B hB
      have he : B=[z] := List.mem_singleton.mp hB
      subst B
      refine ⟨rfl,?_⟩
      intro w hw
      simpa only [List.mem_singleton.mp hw] using hz
    · intro t ht j hj
      have ht0 : t=0 := by omega
      have hj0 : j=0 := by omega
      subst t
      subst j
      simpa only [List.take_zero,hcandidate,List.getD_cons_zero] using hp
  · rintro ⟨H,hH,hbad⟩
    by_contra hx
    have hR : relation L x [] := (hzero x).mpr hx
    obtain ⟨B,rfl⟩ := List.length_eq_one_iff.mp hH.1
    have hB := hH.2 B (by simp)
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp hB.1
    have hz : z.length=P.refutationLength.eval x.length := hB.2 z (by simp)
    have hp := hbad 0 (by omega) 0 (by omega)
    simp only [List.take_zero,hcandidate,List.getD_cons_zero] at hp
    exact hp ((P.represents x []).mp hR z hz)
end StudentTeacher976.Adaptivity.OneRoundFailureCompleteness
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1)) :
    ∃ (R : SearchRelation) (P : RefutablePresentation i R) (f : Student),
      UniformStudent i f ∧ StudentShape P (fun _ => 1) (fun _ => 1) f ∧
      (∀ x,R x [true]) ∧ (∀ x,R x [] ↔ x∉L) ∧
      ∀ x,x∈L ↔ ∃ H : List (List Word),
        HistoryShape 1 1 (P.refutationLength.eval x.length) H ∧
        ∀ t,t<1 → ∀ j,j<1 →
          ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := OneRoundFailureCompleteness.realization i L hL
end
