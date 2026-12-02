-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.exact_coordinate_refutation_codec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T08:37:26.112247+00:00
-- url     : https://prove2.me/submissions/bdcf5319-e646-45c3-b6a2-3efc72952e32

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup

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
namespace StudentTeacher976.Adaptivity.ExactRefutationCodec
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def certPrefix (x : Word) (j : ℕ) : Word :=
  List.replicate (min j x.length) true ++ List.replicate (x.length-min j x.length) false
def encode (c : Polynomial ℕ) (x : Word) (j : ℕ) (w : Word) : Word :=
  certPrefix x j ++ (w.take (c.eval x.length) ++ List.replicate (c.eval x.length-w.length) false)
def program (c : Polynomial ℕ) (s : Word) : Word :=
  encode c (field s 0) (field s 1).length (field s 2)

theorem prefix_length (x : Word) (j : ℕ) : (certPrefix x j).length=x.length := by
  simp only [certPrefix,List.length_append,List.length_replicate]
  omega

theorem encode_length (c : Polynomial ℕ) (x : Word) (j : ℕ) (w : Word) :
    (encode c x j w).length=x.length+c.eval x.length := by
  simp only [encode,List.length_append,prefix_length,List.length_take,List.length_replicate]
  omega

theorem index (c : Polynomial ℕ) (x : Word) (j : ℕ) (w : Word) :
    rawIndex x (encode c x j w)=min j x.length := by
  unfold rawIndex encode
  rw [List.take_append_of_le_length (by rw [prefix_length]),←prefix_length x j,List.take_length]
  have hp : (certPrefix x j).takeWhile id=List.replicate (min j x.length) true := by
    unfold certPrefix
    rw [List.takeWhile_append_of_pos]
    · simp
    · intro b hb
      have he := (List.mem_replicate.mp hb).2
      simp [he]
  rw [hp,List.length_replicate,prefix_length]

theorem payload (c : Polynomial ℕ) (x : Word) (j : ℕ) (w : Word)
    (hw : w.length ≤ c.eval x.length) :
    ((encode c x j w).drop x.length).take w.length=w := by
  have hd : ((certPrefix x j) ++ (w.take (c.eval x.length) ++
      List.replicate (c.eval x.length-w.length) false)).drop (certPrefix x j).length=
      w.take (c.eval x.length) ++ List.replicate (c.eval x.length-w.length) false := List.drop_left
  rw [prefix_length] at hd
  unfold encode
  rw [hd,List.take_of_length_le hw,List.take_left]

theorem encode_poly (c : Polynomial ℕ) :
    ComputableTidilyInPolyTime (fun v : Word × ℕ × Word => encode c v.1 v.2.1 v.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := by
  have hx : ComputableTidilyInPolyTime (fun v : Word × ℕ × Word => v.1)
      (encPair encBits (encPair encUnary encBits)) encBits := by fun_prop
  have hj : ComputableTidilyInPolyTime (fun v : Word × ℕ × Word => v.2.1)
      (encPair encBits (encPair encUnary encBits)) encUnary := by fun_prop
  have hw : ComputableTidilyInPolyTime (fun v : Word × ℕ × Word => v.2.2)
      (encPair encBits (encPair encUnary encBits)) encBits := by fun_prop
  have hm := ComputableTidilyInPolyTime.length_bits.comp hx
  have hi := ComputableTidilyInPolyTime.unary_min.comp (hj.prod hm)
  have ht := (ComputableTidilyInPolyTime.encode encUnary).comp hi
  have hf : ComputableTidilyInPolyTime
      (fun v : Word × ℕ × Word => List.replicate (v.1.length-min v.2.1 v.1.length) false)
      (encPair encBits (encPair encUnary encBits)) encBits := by
    apply (bits_encList_polyTime encBool).2.tidy.comp
    apply ComputableTidilyInPolyTime.replicate
    · exact ComputableTidilyInPolyTime.unary_sub.comp (hm.prod hi)
    · exact ComputableTidilyInPolyTime.const false
  have hp := (ComputableTidilyInPolyTime.unary_eval c).comp hm
  have hz : ComputableTidilyInPolyTime
      (fun v : Word × ℕ × Word => List.replicate (c.eval v.1.length-v.2.2.length) false)
      (encPair encBits (encPair encUnary encBits)) encBits := by
    apply (bits_encList_polyTime encBool).2.tidy.comp
    apply ComputableTidilyInPolyTime.replicate
    · exact ComputableTidilyInPolyTime.unary_sub.comp (hp.prod (ComputableTidilyInPolyTime.length_bits.comp hw))
    · exact ComputableTidilyInPolyTime.const false
  unfold encode certPrefix
  exact ComputableTidilyInPolyTime.bitsAppend (ComputableTidilyInPolyTime.bitsAppend ht hf)
    (ComputableTidilyInPolyTime.bitsAppend (by fun_prop) hz)

theorem program_poly (c : Polynomial ℕ) : ComputableTidilyInPolyTime (program c) encBits encBits := by
  unfold program
  apply (encode_poly c).comp (g := fun s => (field s 0,(field s 1).length,field s 2))
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  fun_prop

theorem encoded (c : Polynomial ℕ) (x : Word) (j : ℕ) (w : Word) :
    program c (tup [x,List.replicate j true,w])=encode c x j w := by
  simp [program,field,TupleCodec.decode_tup]

theorem codec (c : Polynomial ℕ) :
    ∃ E : Word→Word,ComputableTidilyInPolyTime E encBits encBits ∧
      (∀ (x : Word) (j : ℕ) (w : Word),
        (E (tup [x,List.replicate j true,w])).length=x.length+c.eval x.length) ∧
      ∀ (x : Word) (j : ℕ) (w : Word),j ≤ x.length → w.length ≤ c.eval x.length →
        rawIndex x (E (tup [x,List.replicate j true,w]))=j ∧
        ((E (tup [x,List.replicate j true,w])).drop x.length).take w.length=w := by
  refine ⟨program c,program_poly c,?_,?_⟩
  · intro x j w
    rw [encoded]
    exact encode_length c x j w
  · intro x j w hj hw
    rw [encoded]
    exact ⟨(index c x j w).trans (Nat.min_eq_left hj),payload c x j w hw⟩
end StudentTeacher976.Adaptivity.ExactRefutationCodec
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
theorem solution (c : Polynomial ℕ) :
    ∃ E : Word→Word,ComputableTidilyInPolyTime E encBits encBits ∧
      (∀ (x : Word) (j : ℕ) (w : Word),
        (E (tup [x,List.replicate j true,w])).length=x.length+c.eval x.length) ∧
      ∀ (x : Word) (j : ℕ) (w : Word),j ≤ x.length → w.length ≤ c.eval x.length →
        rawIndex x (E (tup [x,List.replicate j true,w]))=j ∧
        ((E (tup [x,List.replicate j true,w])).drop x.length).take w.length=w := ExactRefutationCodec.codec c
end
