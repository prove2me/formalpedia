-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.joint_search_characterizes_payload_refutation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T19:34:00.384715+00:00
-- url     : https://prove2.me/submissions/3f30e589-7dbf-4570-a640-a9292c7c35e8

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_20.hex_e7.Def_StudentTeacher976_Adaptivity_AdviceSelectors
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_8a.hex_0e.Thm_StudentTeacher976_Adaptivity_total_search_payload_refines_any_presentation
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing
import Theorems.hex_1f.hex_23.Thm_StudentTeacher976_Adaptivity_advised_oracle_input_retention
import Theorems.hex_78.hex_f9.Thm_StudentTeacher976_Adaptivity_advised_oracle_function_pairing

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
namespace StudentTeacher976.Adaptivity.AuxiliaryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem leading_true_length (w : Word) : (w.takeWhile id).length = w.idxOf false := by
   induction w with
   | nil => rfl
   | cons b w ih => cases b <;> simp [ih]

 theorem first_false_poly : ComputableTidilyInPolyTime (fun w : Word => w.idxOf false) encBits encUnary := by
   have hw := (bits_encList_polyTime encBool).1.tidy
   exact (ComputableTidilyInPolyTime.idxOf encBool).comp (hw.prod (ComputableTidilyInPolyTime.const false))


end StudentTeacher976.Adaptivity.AuxiliaryData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CertifiedReply
open QAdvFew.PoQOracle Turing.MultiTapeTM

 noncomputable def width (p b c : Polynomial ℕ) : Polynomial ℕ := p+2*b+c
 def old (p : Polynomial ℕ) (x z : Word) : Word := z.take (p.eval x.length)
 def index (p b : Polynomial ℕ) (x z : Word) : ℕ :=
   (((z.drop (p.eval x.length)).take (b.eval x.length)).takeWhile id).length
 def answer (p b : Polynomial ℕ) (x z : Word) : Word :=
   (z.drop (p.eval x.length+b.eval x.length)).take (index p b x z)
 def cert (p b c : Polynomial ℕ) (x z : Word) : Word :=
   (z.drop (p.eval x.length+2*b.eval x.length)).take (c.eval x.length)
 def code (b : Polynomial ℕ) (x z a v : Word) : Word :=
   z ++ (List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false) ++
     (a ++ List.replicate (b.eval x.length-a.length) false) ++ v

 theorem index_le (p b : Polynomial ℕ) (x z : Word) : index p b x z≤b.eval x.length := by
   unfold index
   rw [AuxiliaryData.leading_true_length]
   exact le_trans (List.idxOf_le_length) (List.length_take_le _ _)
 theorem answer_le (p b : Polynomial ℕ) (x z : Word) : (answer p b x z).length≤b.eval x.length := by
   exact le_trans (List.length_take_le _ _) (index_le p b x z)
 theorem old_length (p b c : Polynomial ℕ) (x z : Word) (hz : z.length=(width p b c).eval x.length) :
     (old p x z).length=p.eval x.length := by
   simp only [old,List.length_take]
   rw [Nat.min_eq_left]
   simp only [width,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat] at hz
   omega
 theorem code_length (p b c : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) (hv : v.length=c.eval x.length) :
     (code b x z a v).length=(width p b c).eval x.length := by
   simp only [code,List.length_append,List.length_replicate,hz,hv,width,
     Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat]
   omega
 theorem old_code (p b : Polynomial ℕ) (x z a v : Word) (hz : z.length=p.eval x.length) :
     old p x (code b x z a v)=z := by
   unfold old code
   rw [← hz]
   simp [List.take_append]
 theorem index_code (p b : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) :
     index p b x (code b x z a v)=a.length := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hcode : code b x z a v=z ++ (u ++ ((a ++ List.replicate (b.eval x.length-a.length) false) ++ v)) := by
     simp [code,u,List.append_assoc]
   unfold index
   rw [hcode,← hz,List.drop_left,← hu,List.take_left]
   have ht : u.takeWhile id=List.replicate a.length true := by
     unfold u
     rw [List.takeWhile_append_of_pos]
     · simp
     · intro t ht
       simp [(List.mem_replicate.mp ht).2]
   rw [ht,List.length_replicate]
 theorem answer_code (p b : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) :
     answer p b x (code b x z a v)=a := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hcode : code b x z a v=(z ++ u) ++ (a ++ (List.replicate (b.eval x.length-a.length) false ++ v)) := by
     simp [code,u,List.append_assoc]
   unfold answer
   rw [index_code p b x z a v hz ha,hcode,← hz,← hu,← List.length_append,List.drop_left,List.take_left]
 theorem cert_code (p b c : Polynomial ℕ) (x z a v : Word)
     (hz : z.length=p.eval x.length) (ha : a.length≤b.eval x.length) (hv : v.length=c.eval x.length) :
     cert p b c x (code b x z a v)=v := by
   let u := List.replicate a.length true ++ List.replicate (b.eval x.length-a.length) false
   let av := a ++ List.replicate (b.eval x.length-a.length) false
   have hu : u.length=b.eval x.length := by simp [u]; omega
   have hav : av.length=b.eval x.length := by simp [av]; omega
   have hlen : (z ++ u ++ av).length=p.eval x.length+2*b.eval x.length := by
     simp [hz,hu,hav]; omega
   have hcode : code b x z a v=(z ++ u ++ av) ++ v := by simp [code,u,av,List.append_assoc]
   unfold cert
   rw [hcode,← hlen,List.drop_left,← hv,List.take_length]

 theorem old_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => old p q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   unfold old
   fun_prop
 theorem index_poly (p b : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => index p b q.1 q.2)
     (encPair encBits encBits) encUnary := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   change ComputableTidilyInPolyTime (fun q : Word × Word => index p b q.1 q.2) _ _
   unfold index
   simp_rw [AuxiliaryData.leading_true_length]
   apply AuxiliaryData.first_false_poly.comp (g := fun q : Word × Word => (q.2.drop (p.eval q.1.length)).take (b.eval q.1.length))
   fun_prop
 theorem answer_poly (p b : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => answer p b q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   have hi := index_poly p b
   unfold answer
   fun_prop
 theorem cert_poly (p b c : Polynomial ℕ) : ComputableTidilyInPolyTime (fun q : Word × Word => cert p b c q.1 q.2)
     (encPair encBits encBits) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval p
   have hb := ComputableTidilyInPolyTime.unary_eval b
   have hc := ComputableTidilyInPolyTime.unary_eval c
   unfold cert
   fun_prop

end StudentTeacher976.Adaptivity.CertifiedReply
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
namespace StudentTeacher976.Adaptivity.CertifiedGame
open QAdvFew.PoQOracle Turing.MultiTapeTM CertifiedReply
open AdviceTeacherData (field field_poly)
 theorem triple_mem (T : Word → Word → Word → Prop) (x y z : Word) :
     (∃ a b c, tup [x,y,z]=tup [a,b,c] ∧ T a b c) ↔ T x y z := by
   constructor
   · rintro ⟨a,b,c,he,h⟩
     have hd := congrArg TupleCodec.decodeTuple he
     simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
     obtain ⟨rfl,rfl,rfl⟩ := hd
     exact h
   · exact fun h => ⟨x,y,z,rfl,h⟩

 def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
 def oldArgument (p : Polynomial ℕ) (s : Word) : Word :=
   tup [field s 0,field s 1,old p (field s 0) (field s 2)]
 theorem triple_poly : ComputableTidilyInPolyTime triple encBits encBits := by
   have h0 := field_poly 0
   have h1 := field_poly 1
   have h2 := field_poly 2
   unfold triple
   apply TupleCodec.encode_poly.comp
   fun_prop
 theorem oldArgument_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (oldArgument p) encBits encBits := by
   have h0 := field_poly 0
   have h1 := field_poly 1
   have h2 := field_poly 2
   have hp := (old_poly p).comp (h0.prod h2)
   unfold oldArgument
   apply TupleCodec.encode_poly.comp
   fun_prop

end StudentTeacher976.Adaptivity.CertifiedGame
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
namespace StudentTeacher976.Adaptivity.JointRefutationSearch
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AdviceComputations (InFPAdvice)

def oldPost (p : Polynomial ℕ) (s : Word) : Word := CertifiedReply.old p (field s 0) (field s 1)
def taskPost (p b : Polynomial ℕ) (s : Word) : Word := CertifiedReply.answer p b (field s 0) (field s 1)
def packet (b : Polynomial ℕ) (s : Word) : Word :=
  CertifiedReply.code b (field s 0) (field (field s 1) 0) (field (field s 1) 1) []

theorem oldPost_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (oldPost p) encBits encBits :=
  (CertifiedReply.old_poly p).comp ((field_poly 0).prod (field_poly 1))
theorem taskPost_poly (p b : Polynomial ℕ) : ComputableTidilyInPolyTime (taskPost p b) encBits encBits :=
  (CertifiedReply.answer_poly p b).comp ((field_poly 0).prod (field_poly 1))
theorem packet_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (packet b) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have ha := h0.comp h1
  have hw := h1.comp h1
  have hn := ComputableTidilyInPolyTime.length_bits.comp h0
  have hlen := ComputableTidilyInPolyTime.length_bits.comp hw
  have hb := (ComputableTidilyInPolyTime.unary_eval b).comp hn
  have hd := ComputableTidilyInPolyTime.unary_sub.comp (hb.prod hlen)
  have ht := (ComputableTidilyInPolyTime.bitsReplicate true).comp hlen
  have hf := (ComputableTidilyInPolyTime.bitsReplicate false).comp hd
  have hleft := ComputableTidilyInPolyTime.bitsAppend ha (ComputableTidilyInPolyTime.bitsAppend ht hf)
  have hright := ComputableTidilyInPolyTime.bitsAppend hw hf
  have hp := ComputableTidilyInPolyTime.bitsAppend hleft hright
  unfold packet
  simpa only [CertifiedReply.code,List.append_nil,Function.comp_def] using hp

private theorem advice_post (i : ℕ) (F K : Word → Word) (hF : InFPAdvice i F) (hK : InFP i K) :
    InFPAdvice i (fun x => K (F x)) := by
  obtain ⟨G,b,a,hG,hb,hs⟩ := hF
  exact ⟨fun s => K (G s),b,a,uniform_oracle_function_composition i G K hG hK,hb,
    fun x => by dsimp only;rw [hs]⟩

private theorem failure {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (T : SearchRelation) (b : Polynomial ℕ)
    (hwidth : Q.refutationLength=P.refutationLength+2*b)
    (htest : ∀ x y z,Q.test x y z ↔ P.test x y (CertifiedReply.old P.refutationLength x z) ∨
      ¬T x (CertifiedReply.answer P.refutationLength b x z))
    (x y z : Word) (hz : z.length=Q.refutationLength.eval x.length) (hbad : ¬Q.test x y z) :
    (CertifiedReply.old P.refutationLength x z).length=P.refutationLength.eval x.length ∧
      ¬P.test x y (CertifiedReply.old P.refutationLength x z) ∧
      T x (CertifiedReply.answer P.refutationLength b x z) := by
  have hlen := CertifiedReply.old_length P.refutationLength b 0 x z
    (by simpa [hwidth,CertifiedReply.width] using hz)
  rw [htest] at hbad
  exact ⟨hlen,fun h => hbad (Or.inl h),by by_contra hn;exact hbad (Or.inr hn)⟩

private theorem uniform_factorization {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (T : SearchRelation) (b : Polynomial ℕ) (hbound : ∀ x w,T x w → w.length≤b.eval x.length)
    (hwidth : Q.refutationLength=P.refutationLength+2*b)
    (htest : ∀ x y z,Q.test x y z ↔ P.test x y (CertifiedReply.old P.refutationLength x z) ∨
      ¬T x (CertifiedReply.answer P.refutationLength b x z)) (candidate : Word → Word) :
    (∃ F : Word → Word,InFP i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
      ¬Q.test x (candidate x) (F x)) ↔
    (∃ A : Word → Word,InFP i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
      ¬P.test x (candidate x) (A x)) ∧
    (∃ B : Word → Word,InFP i B ∧ ∀ x,T x (B x)) := by
  constructor
  · rintro ⟨F,hF,hFs⟩
    let A := fun x => oldPost P.refutationLength (tup [x,F x])
    let B := fun x => taskPost P.refutationLength b (tup [x,F x])
    have hA : InFP i A := uniform_oracle_function_composition i _ _
      (uniform_oracle_input_retention i F hF) (pure_inFP i _ (oldPost_poly P.refutationLength))
    have hB : InFP i B := uniform_oracle_function_composition i _ _
      (uniform_oracle_input_retention i F hF) (pure_inFP i _ (taskPost_poly P.refutationLength b))
    constructor
    · refine ⟨A,hA,?_⟩
      intro x
      have h := failure P Q T b hwidth htest x (candidate x) (F x) (hFs x).1 (hFs x).2
      simpa only [A,oldPost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using ⟨h.1,h.2.1⟩
    · refine ⟨B,hB,?_⟩
      intro x
      have h := failure P Q T b hwidth htest x (candidate x) (F x) (hFs x).1 (hFs x).2
      simpa only [B,taskPost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using h.2.2
  · rintro ⟨⟨A,hA,hAs⟩,⟨B,hB,hBs⟩⟩
    let E := fun x => tup [A x,B x]
    have hE : InFP i E := uniform_oracle_function_pairing i A B hA hB
    let F := fun x => packet b (tup [x,E x])
    have hF : InFP i F := uniform_oracle_function_composition i _ _
      (uniform_oracle_input_retention i E hE) (pure_inFP i _ (packet_poly b))
    refine ⟨F,hF,?_⟩
    intro x
    have he : F x=CertifiedReply.code b x (A x) (B x) [] := by
      simp [F,E,packet,field,TupleCodec.decode_tup]
    rw [he]
    refine ⟨?_,?_⟩
    · rw [hwidth]
      simpa [CertifiedReply.width] using
        CertifiedReply.code_length P.refutationLength b 0 x (A x) (B x) [] (hAs x).1 (hbound x _ (hBs x)) (by simp)
    · rw [htest,CertifiedReply.old_code P.refutationLength b x (A x) (B x) [] (hAs x).1,
        CertifiedReply.answer_code P.refutationLength b x (A x) (B x) [] (hAs x).1 (hbound x _ (hBs x))]
      exact fun h => h.elim (hAs x).2 (fun hn => hn (hBs x))

private theorem advised_factorization {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (T : SearchRelation) (b : Polynomial ℕ) (hbound : ∀ x w,T x w → w.length≤b.eval x.length)
    (hwidth : Q.refutationLength=P.refutationLength+2*b)
    (htest : ∀ x y z,Q.test x y z ↔ P.test x y (CertifiedReply.old P.refutationLength x z) ∨
      ¬T x (CertifiedReply.answer P.refutationLength b x z)) (candidate : Word → Word) :
    (∃ F : Word → Word,InFPAdvice i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
      ¬Q.test x (candidate x) (F x)) ↔
    (∃ A : Word → Word,InFPAdvice i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
      ¬P.test x (candidate x) (A x)) ∧
    (∃ B : Word → Word,InFPAdvice i B ∧ ∀ x,T x (B x)) := by
  constructor
  · rintro ⟨F,hF,hFs⟩
    let A := fun x => oldPost P.refutationLength (tup [x,F x])
    let B := fun x => taskPost P.refutationLength b (tup [x,F x])
    have hA : InFPAdvice i A := advice_post i _ _ (advised_oracle_input_retention i F hF)
      (pure_inFP i _ (oldPost_poly P.refutationLength))
    have hB : InFPAdvice i B := advice_post i _ _ (advised_oracle_input_retention i F hF)
      (pure_inFP i _ (taskPost_poly P.refutationLength b))
    constructor
    · refine ⟨A,hA,?_⟩
      intro x
      have h := failure P Q T b hwidth htest x (candidate x) (F x) (hFs x).1 (hFs x).2
      simpa only [A,oldPost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using ⟨h.1,h.2.1⟩
    · refine ⟨B,hB,?_⟩
      intro x
      have h := failure P Q T b hwidth htest x (candidate x) (F x) (hFs x).1 (hFs x).2
      simpa only [B,taskPost,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ] using h.2.2
  · rintro ⟨⟨A,hA,hAs⟩,⟨B,hB,hBs⟩⟩
    let E := fun x => tup [A x,B x]
    have hE : InFPAdvice i E := advised_oracle_function_pairing i A B hA hB
    let F := fun x => packet b (tup [x,E x])
    have hF : InFPAdvice i F := advice_post i _ _ (advised_oracle_input_retention i E hE)
      (pure_inFP i _ (packet_poly b))
    refine ⟨F,hF,?_⟩
    intro x
    have he : F x=CertifiedReply.code b x (A x) (B x) [] := by
      simp [F,E,packet,field,TupleCodec.decode_tup]
    rw [he]
    refine ⟨?_,?_⟩
    · rw [hwidth]
      simpa [CertifiedReply.width] using
        CertifiedReply.code_length P.refutationLength b 0 x (A x) (B x) [] (hAs x).1 (hbound x _ (hBs x)) (by simp)
    · rw [htest,CertifiedReply.old_code P.refutationLength b x (A x) (B x) [] (hAs x).1,
        CertifiedReply.answer_code P.refutationLength b x (A x) (B x) [] (hAs x).1 (hbound x _ (hBs x))]
      exact fun h => h.elim (hAs x).2 (fun hn => hn (hBs x))

theorem factorization (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (T : SearchRelation) (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ w,T x w) (b : Polynomial ℕ)
    (hbound : ∀ x w,T x w → w.length≤b.eval x.length) :
    ∃ Q : RefutablePresentation i R,Q.refutationLength=P.refutationLength+2*b ∧
      ∀ candidate : Word → Word,
      ((∃ F : Word → Word,InFP i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
          ¬Q.test x (candidate x) (F x)) ↔
        (∃ A : Word → Word,InFP i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
          ¬P.test x (candidate x) (A x)) ∧
        (∃ B : Word → Word,InFP i B ∧ ∀ x,T x (B x))) ∧
      ((∃ F : Word → Word,InFPAdvice i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
          ¬Q.test x (candidate x) (F x)) ↔
        (∃ A : Word → Word,InFPAdvice i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
          ¬P.test x (candidate x) (A x)) ∧
        (∃ B : Word → Word,InFPAdvice i B ∧ ∀ x,T x (B x))) := by
  obtain ⟨Q,hwidth,htest⟩ := total_search_payload_refines_any_presentation i P T hT htotal b hbound
  have ht (x y z : Word) : Q.test x y z ↔ P.test x y (CertifiedReply.old P.refutationLength x z) ∨
      ¬T x (CertifiedReply.answer P.refutationLength b x z) := htest x y z
  exact ⟨Q,hwidth,fun candidate =>
    ⟨uniform_factorization P Q T b hbound hwidth ht candidate,
      advised_factorization P Q T b hbound hwidth ht candidate⟩⟩
end StudentTeacher976.Adaptivity.JointRefutationSearch
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (T : SearchRelation) (hT : {s | ∃ x y,s=tup [x,y] ∧ T x y}∈Delta i)
    (htotal : ∀ x,∃ w,T x w) (b : Polynomial ℕ)
    (hbound : ∀ x w,T x w → w.length≤b.eval x.length) :
    ∃ Q : RefutablePresentation i R,Q.refutationLength=P.refutationLength+2*b ∧
      ∀ candidate : Word → Word,
      ((∃ F : Word → Word,InFP i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
          ¬Q.test x (candidate x) (F x)) ↔
        (∃ A : Word → Word,InFP i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
          ¬P.test x (candidate x) (A x)) ∧
        (∃ B : Word → Word,InFP i B ∧ ∀ x,T x (B x))) ∧
      ((∃ F : Word → Word,InFPAdvice i F ∧ ∀ x,(F x).length=Q.refutationLength.eval x.length ∧
          ¬Q.test x (candidate x) (F x)) ↔
        (∃ A : Word → Word,InFPAdvice i A ∧ ∀ x,(A x).length=P.refutationLength.eval x.length ∧
          ¬P.test x (candidate x) (A x)) ∧
        (∃ B : Word → Word,InFPAdvice i B ∧ ∀ x,T x (B x))) := JointRefutationSearch.factorization i P T hT htotal b hbound
end
