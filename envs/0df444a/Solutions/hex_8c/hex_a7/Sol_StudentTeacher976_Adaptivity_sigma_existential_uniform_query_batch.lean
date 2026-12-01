-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.sigma_existential_uniform_query_batch
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:40:33.777605+00:00
-- url     : https://prove2.me/submissions/36280635-5e3b-44a9-9315-9f82e6312957

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_8a.hex_20.Thm_StudentTeacher976_Adaptivity_witness_presentation_characterization
import Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound
import Theorems.hex_c4.hex_04.Thm_StudentTeacher976_Adaptivity_delta_uniform_list_quantification
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention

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
namespace StudentTeacher976.Adaptivity.AdviceEncoding
open QAdvFew.PoQOracle
 theorem tup_cons_length (a : Word) (l : List Word) : (tup (a::l)).length=2*a.length+2+(tup l).length := by
   have he : tup (a::l)=a.flatMap (fun b => [true,b]) ++ [false,false] ++ tup l := rfl
   rw [he]
   simp only [List.length_append,List.length_cons,List.length_nil]
   have hh : (a.flatMap fun b => [true,b]).length=2*a.length := by simp [Nat.mul_comm]
   rw [hh]

 theorem tup_pair_length (a b : Word) : (tup [a,b]).length=2*a.length+2*b.length+4 := by
   rw [tup_cons_length,tup_cons_length]
   change _+2+(2*b.length+2+0)=_
   omega
 theorem tup_bound (l : List Word) (B : ℕ) (h : ∀ w ∈ l, w.length ≤ B) :
     (tup l).length ≤ 2*l.length*(B+1) := by
   induction l with
   | nil => simp [tup]
   | cons a l ih =>
     have ha := h a List.mem_cons_self
     have hl := ih (fun w hw => h w (List.mem_cons_of_mem a hw))
     rw [tup_cons_length,List.length_cons]
     nlinarith

end StudentTeacher976.Adaptivity.AdviceEncoding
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
namespace StudentTeacher976.Adaptivity.SigmaQueryBatchData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

theorem count_bound (l : List Word) : l.length≤(tup l).length := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons w l ih =>
    rw [AdviceEncoding.tup_cons_length]
    simp only [List.length_cons]
    omega

theorem member_bound (l : List Word) (w : Word) (hw : w∈l) : w.length≤(tup l).length := by
  induction l with
  | nil => simp at hw
  | cons v l ih =>
    rw [AdviceEncoding.tup_cons_length]
    rcases List.mem_cons.mp hw with rfl | ht
    · omega
    · have h := ih ht
      omega

theorem field_padded (a v : Word) : field (tup [a] ++ v) 0=a := by
  have he : tup [a] ++ v=a.flatMap (fun b => [true,b]) ++ [false,false] ++ v := by
    simp [tup,List.append_assoc]
  unfold field TupleCodec.decodeTuple
  rw [he,TupleCodec.convert_encoded,frames_frame_append]
  rfl

theorem pair_mem (T : Word → Word → Prop) (x y : Word) :
    (∃ a b,tup [x,y]=tup [a,b] ∧ T a b) ↔ T x y := by
  constructor
  · rintro ⟨a,b,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,rfl,h⟩

theorem bad_pair (T : Word → Word → Prop) : ¬∃ a b,[true]=tup [a,b] ∧ T a b := by
  rintro ⟨a,b,he,h⟩
  have hl := congrArg List.length he
  rw [AdviceEncoding.tup_pair_length] at hl
  simp only [List.length_cons,List.length_nil] at hl
  omega

def pairCode (s : Word) : Word := tup [field s 0,field s 1]
theorem pairCode_poly : ComputableTidilyInPolyTime pairCode encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold pairCode
  apply TupleCodec.encode_poly.comp
  fun_prop

def queries (u : Word) : List Word := TupleCodec.decodeTuple (field u 1)
def witnesses (u : Word) : List Word := TupleCodec.decodeTuple (field (field (field u 0) 1) 0)
theorem queries_poly : ComputableTidilyInPolyTime queries encBits (encList encBits) :=
  TupleCodec.decoder_poly.tidy.comp (field_poly 1)
theorem witnesses_poly : ComputableTidilyInPolyTime witnesses encBits (encList encBits) :=
  TupleCodec.decoder_poly.tidy.comp ((field_poly 0).comp ((field_poly 1).comp (field_poly 0)))

def guard (u : Word) : Bool :=
  decide (pairCode (field u 0)=field u 0) && decide ((witnesses u).length=(queries u).length)
theorem guard_poly : ComputableTidilyInPolyTime guard encBits encBool := by
  have h0 := field_poly 0
  have hc := (pairCode_poly.comp h0).decide_eq' h0
  have hq := queries_poly
  have hz := witnesses_poly
  have hlen : ComputableTidilyInPolyTime
      (fun u : Word => decide ((witnesses u).length=(queries u).length)) encBits encBool := by fun_prop
  exact hc.bool_and' hlen

def queryPair (p : Polynomial ℕ) (a : Word × Word) : Word :=
  if p.eval a.1.length≤a.2.length then tup [a.1,a.2.take (p.eval a.1.length)] else [true]
theorem queryPair_poly (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (queryPair p) (encPair encBits encBits) encBits := by
  have h0 := ComputableTidilyInPolyTime.fst encBits encBits
  have h1 := ComputableTidilyInPolyTime.snd encBits encBits
  have hp := ComputableTidilyInPolyTime.unary_eval p
  have harg : ComputableTidilyInPolyTime (fun a : Word × Word => tup [a.1,a.2.take (p.eval a.1.length)])
      (encPair encBits encBits) encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold queryPair
  apply ComputableTidilyInPolyTime.ite_decide
  · fun_prop
  · exact harg
  · exact ComputableTidilyInPolyTime.const [true]

def args (p : Polynomial ℕ) (u : Word) : List Word :=
  if guard u then ((queries u).zip (witnesses u)).map (queryPair p) else [[true]]
theorem args_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (args p) encBits (encList encBits) := by
  have hz := (ComputableTidilyInPolyTime.zip encBits encBits).comp (queries_poly.prod witnesses_poly)
  have hm := (ComputableTidilyInPolyTime.map (queryPair_poly p)).comp hz
  exact guard_poly.cond hm (ComputableTidilyInPolyTime.const [[true]])

theorem queries_context (x z : Word) (Q : List Word) : queries (tup [tup [x,z],tup Q])=Q := by
  simp [queries,field,TupleCodec.decode_tup]
theorem witnesses_context (x z : Word) (Q : List Word) :
    witnesses (tup [tup [x,z],tup Q])=TupleCodec.decodeTuple (field z 0) := by
  simp only [witnesses,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
theorem guard_context (x z : Word) (Q : List Word) :
    guard (tup [tup [x,z],tup Q])=true ↔ (TupleCodec.decodeTuple (field z 0)).length=Q.length := by
  simp [guard,pairCode,queries,witnesses,field,TupleCodec.decode_tup]

theorem queryPair_mem (p : Polynomial ℕ) (T : Word → Word → Prop) (w v : Word) :
    (∃ a b,queryPair p (w,v)=tup [a,b] ∧ T a b) ↔
      p.eval w.length≤v.length ∧ T w (v.take (p.eval w.length)) := by
  by_cases h : p.eval w.length≤v.length
  · simp only [queryPair,h,if_true,pair_mem,true_and]
  · simpa only [queryPair,h,if_false,false_and] using iff_false_intro (bad_pair T)

theorem args_all_iff (p : Polynomial ℕ) (T : Word → Word → Prop) (x z : Word) (Q : List Word) :
    (∀ a∈args p (tup [tup [x,z],tup Q]),∃ w v,a=tup [w,v] ∧ T w v) ↔
      (TupleCodec.decodeTuple (field z 0)).length=Q.length ∧
      ∀ a∈Q.zip (TupleCodec.decodeTuple (field z 0)),
        p.eval a.1.length≤a.2.length ∧ T a.1 (a.2.take (p.eval a.1.length)) := by
  by_cases hg : (TupleCodec.decodeTuple (field z 0)).length=Q.length
  · have hguard := (guard_context x z Q).mpr hg
    have he : args p (tup [tup [x,z],tup Q])=
        (Q.zip (TupleCodec.decodeTuple (field z 0))).map (queryPair p) := by
      simp only [args,hguard,if_true,queries_context,witnesses_context]
    rw [he]
    constructor
    · intro h
      refine ⟨hg,?_⟩
      intro a ha
      exact (queryPair_mem p T a.1 a.2).mp (h _ (List.mem_map.mpr ⟨a,ha,rfl⟩))
    · rintro ⟨_,h⟩ a ha
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
      exact (queryPair_mem p T v.1 v.2).mpr (h v hv)
  · have hguard : guard (tup [tup [x,z],tup Q])=false :=
      Bool.eq_false_iff.mpr (fun h => hg ((guard_context x z Q).mp h))
    constructor
    · intro h
      exact False.elim (bad_pair T (h [true] (by simp [args,hguard])))
    · intro h
      exact False.elim (hg h.1)

theorem framed_bound (Z : List Word) (N D : ℕ) (hN : Z.length≤N) (hD : ∀ z∈Z,z.length≤D) :
    (tup [tup Z]).length≤4*N*(D+1)+2 := by
  have ht := AdviceEncoding.tup_bound Z D hD
  have hm := Nat.mul_le_mul_right (D+1) (Nat.mul_le_mul_left 2 hN)
  have he : (tup [tup Z]).length=2*(tup Z).length+2 := by
    rw [AdviceEncoding.tup_cons_length]
    rfl
  rw [he]
  nlinarith only [ht,hm]
end StudentTeacher976.Adaptivity.SigmaQueryBatchData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SigmaQuerySomeData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open SigmaQueryBatchData (pairCode pairCode_poly queries queries_poly queryPair queryPair_poly bad_pair)

def payload (u : Word) : Word := field (field (field u 0) 1) 0
def selected (u : Word) : Word := field (payload u) 0
def witness (u : Word) : Word := field (payload u) 1

theorem payload_poly : ComputableTidilyInPolyTime payload encBits encBits :=
  (field_poly 0).comp ((field_poly 1).comp (field_poly 0))
theorem selected_poly : ComputableTidilyInPolyTime selected encBits encBits :=
  (field_poly 0).comp payload_poly
theorem witness_poly : ComputableTidilyInPolyTime witness encBits encBits :=
  (field_poly 1).comp payload_poly

def member (u : Word) : Bool := (queries u).any (fun w => w==selected u)
theorem member_poly : ComputableTidilyInPolyTime member encBits encBool := by
  have ht : ComputableTidilyInPolyTime (fun p : Word × Word => p.2==p.1)
      (encPair encBits encBits) encBool := by fun_prop
  exact ComputableTidilyInPolyTime.anyWithEncoding ht selected_poly queries_poly

theorem member_iff (u : Word) : member u=true ↔ selected u∈queries u := by
  simp [member,List.any_eq_true,beq_iff_eq]

def guard (u : Word) : Bool := decide (pairCode (field u 0)=field u 0) && member u
theorem guard_poly : ComputableTidilyInPolyTime guard encBits encBool :=
  ((pairCode_poly.comp (field_poly 0)).decide_eq' (field_poly 0)).bool_and' member_poly

def args (p : Polynomial ℕ) (u : Word) : List Word :=
  if guard u then [queryPair p (selected u,witness u)] else [[true]]
theorem args_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (args p) encBits (encList encBits) := by
  have ha := (queryPair_poly p).comp (selected_poly.prod witness_poly)
  exact guard_poly.cond (ha.cons' (ComputableTidilyInPolyTime.const []))
    (ComputableTidilyInPolyTime.const [[true]])

theorem selected_context (x z : Word) (Q : List Word) :
    selected (tup [tup [x,z],tup Q])=field (field z 0) 0 := by
  simp only [selected,payload,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
theorem witness_context (x z : Word) (Q : List Word) :
    witness (tup [tup [x,z],tup Q])=field (field z 0) 1 := by
  simp only [witness,payload,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]

theorem guard_context (x z : Word) (Q : List Word) :
    guard (tup [tup [x,z],tup Q])=true ↔ field (field z 0) 0∈Q := by
  simp only [guard,Bool.and_eq_true_iff,decide_eq_true_eq,member_iff,selected_context,
    SigmaQueryBatchData.queries_context]
  have hc : pairCode (field (tup [tup [x,z],tup Q]) 0)=field (tup [tup [x,z],tup Q]) 0 := by
    simp [pairCode,field,TupleCodec.decode_tup]
  simp only [hc,true_and]

theorem args_all_iff (p : Polynomial ℕ) (T : Word → Word → Prop) (u : Word) :
    (∀ a∈args p u,∃ w v,a=tup [w,v] ∧ T w v) ↔
      guard u=true ∧ p.eval (selected u).length≤(witness u).length ∧
        T (selected u) ((witness u).take (p.eval (selected u).length)) := by
  by_cases hg : guard u=true
  · constructor
    · intro h
      exact ⟨hg,(SigmaQueryBatchData.queryPair_mem p T _ _).mp
        (h _ (by simp [args,hg]))⟩
    · rintro ⟨_,hlen,hT⟩ a ha
      have he : a=queryPair p (selected u,witness u) := by simpa [args,hg] using ha
      subst a
      exact (SigmaQueryBatchData.queryPair_mem p T _ _).mpr ⟨hlen,hT⟩
  · have hfalse : guard u=false := Bool.eq_false_iff.mpr hg
    constructor
    · intro h
      exact False.elim (bad_pair T (h [true] (by simp [args,hfalse])))
    · intro h
      exact False.elim (hg h.1)

theorem args_context_iff (p : Polynomial ℕ) (T : Word → Word → Prop) (x z : Word) (Q : List Word) :
    (∀ a∈args p (tup [tup [x,z],tup Q]),∃ w v,a=tup [w,v] ∧ T w v) ↔
      field (field z 0) 0∈Q ∧
      p.eval (field (field z 0) 0).length≤(field (field z 0) 1).length ∧
      T (field (field z 0) 0) ((field (field z 0) 1).take (p.eval (field (field z 0) 0).length)) := by
  rw [args_all_iff,guard_context,selected_context,witness_context]

theorem framed_pair_bound (w v : Word) (N D : ℕ) (hw : w.length≤N) (hv : v.length≤D) :
    (tup [tup [w,v]]).length≤4*N+4*D+10 := by
  have he : (tup [tup [w,v]]).length=2*(tup [w,v]).length+2 := by
    rw [AdviceEncoding.tup_cons_length]
    rfl
  rw [he,AdviceEncoding.tup_pair_length]
  omega
end StudentTeacher976.Adaptivity.SigmaQuerySomeData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SigmaExistentialQueryBatch
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open SigmaQueryBatchData (pairCode field_padded member_bound)
open SigmaQuerySomeData

private theorem poly_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

def context (Q : Word → List Word) (s : Word) : Word := tup [s,tup (Q (field s 0))]
def checks (p : Polynomial ℕ) (Q : Word → List Word) (s : Word) : List Word := args p (context Q s)
def good {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (Q : Word → List Word) (x z : Word) : Prop :=
  ∀ a∈checks W.length Q (tup [x,z]),∃ w v,a=tup [w,v] ∧ W.test w v

theorem context_uniform (i : ℕ) (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    InFP i (context Q) := by
  have h := uniform_oracle_function_composition i (fun s => field s 0) (fun x => tup (Q x))
    (pure_inFP i _ (field_poly 0)) hQ
  exact uniform_oracle_input_retention i _ h

theorem checks_uniform (i : ℕ) (p : Polynomial ℕ) (Q : Word → List Word)
    (hQ : InFP i (fun x => tup (Q x))) : InFP i (fun s => tup (checks p Q s)) :=
  uniform_oracle_function_composition i (context Q) (fun u => tup (args p u))
    (context_uniform i Q hQ) (pure_inFP i _ (TupleCodec.encode_poly.comp (args_poly p)))

theorem efficient (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    {s | ∃ x z,s=tup [x,z] ∧ good W Q x z}∈Delta i := by
  let T : Language := {a | ∃ w v,a=tup [w,v] ∧ W.test w v}
  have h := (delta_uniform_list_quantification i T W.efficient (checks W.length Q)
    (checks_uniform i W.length Q hQ)).2
  have heq : {s : Word | ∀ a∈checks W.length Q s,a∈T}=
      {s | ∃ x z,s=tup [x,z] ∧ good W Q x z} := by
    ext s
    constructor
    · intro hs
      have hg := ((args_all_iff W.length W.test (context Q s)).mp hs).1
      have hc : pairCode s=s := by
        have h0 : field (context Q s) 0=s := by simp [context,field,TupleCodec.decode_tup]
        have ht := (Bool.and_eq_true_iff.mp hg).1
        have he : pairCode (field (context Q s) 0)=field (context Q s) 0 := of_decide_eq_true ht
        rwa [h0] at he
      refine ⟨field s 0,field s 1,hc.symm,?_⟩
      change ∀ a∈checks W.length Q (pairCode s),a∈T
      rwa [hc]
    · rintro ⟨x,z,rfl,hgood⟩
      exact hgood
  rwa [heq] at h

theorem closure (i : ℕ) (L : Language) (hL : L∈Sigma (i+1))
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    {x : Word | ∃ w∈Q x,w∈L}∈Sigma (i+1) := by
  classical
  obtain ⟨W⟩ := (witness_presentation_characterization i L).mpr hL
  obtain ⟨A,hA⟩ := uniform_word_output_polynomial_bound hQ
  let D := W.length.comp A
  let B := 4*A+4*D+10
  apply (witness_presentation_characterization i {x : Word | ∃ w∈Q x,w∈L}).mp
  refine ⟨{length := B,test := good W Q,efficient := efficient i L W Q hQ,represents := ?_}⟩
  intro x
  constructor
  · rintro ⟨w,hw,hLw⟩
    obtain ⟨v,hv,ht⟩ := (W.represents w).mp hLw
    have hwA := (member_bound (Q x) w hw).trans (hA x)
    have hvD : v.length≤D.eval x.length := by
      rw [hv]
      simpa only [D,Polynomial.eval_comp] using poly_mono W.length hwA
    let a := tup [tup [w,v]]
    let z := a ++ List.replicate (B.eval x.length-a.length) false
    have hframe : a.length≤B.eval x.length := by
      have h := framed_pair_bound w v (A.eval x.length) (D.eval x.length) hwA hvD
      simpa only [B,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat] using h
    have hdecode : field z 0=tup [w,v] := by
      unfold z a
      rw [field_padded]
    refine ⟨z,?_,?_⟩
    · simp only [z,List.length_append,List.length_replicate]
      omega
    · change ∀ a∈args W.length (context Q (tup [x,z])),∃ u v,a=tup [u,v] ∧ W.test u v
      have hcontext : context Q (tup [x,z])=tup [tup [x,z],tup (Q x)] := by
        simp [context,field,TupleCodec.decode_tup]
      rw [hcontext,args_context_iff,hdecode]
      simp only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
      refine ⟨hw,by rw [hv],?_⟩
      have htake : v.take (W.length.eval w.length)=v := by rw [←hv,List.take_length]
      rwa [htake]
  · rintro ⟨z,hz,hgood⟩
    have hcontext : context Q (tup [x,z])=tup [tup [x,z],tup (Q x)] := by
      simp [context,field,TupleCodec.decode_tup]
    change ∀ a∈args W.length (context Q (tup [x,z])),∃ w v,a=tup [w,v] ∧ W.test w v at hgood
    rw [hcontext,args_context_iff] at hgood
    refine ⟨field (field z 0) 0,hgood.1,(W.represents _).mpr ?_⟩
    exact ⟨(field (field z 0) 1).take (W.length.eval (field (field z 0) 0).length),
      by simp [List.length_take,Nat.min_eq_left hgood.2.1],hgood.2.2⟩
end StudentTeacher976.Adaptivity.SigmaExistentialQueryBatch
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (Q : Word → List Word) (hQ : InFP i (fun x => tup (Q x))) :
    {x : Word | ∃ w∈Q x,w∈L}∈StudentTeacher976.Adaptivity.Sigma (i+1) := SigmaExistentialQueryBatch.closure i L hL Q hQ
end
