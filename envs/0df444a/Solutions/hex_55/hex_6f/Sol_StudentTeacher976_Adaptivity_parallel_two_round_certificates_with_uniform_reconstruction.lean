-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.parallel_two_round_certificates_with_uniform_reconstruction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:09:15.997657+00:00
-- url     : https://prove2.me/submissions/47fc9ffb-b818-411e-bde1-2f41e84cd2d5

import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_e9.hex_4a.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration
import Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound
import Theorems.hex_21.hex_8a.Thm_StudentTeacher976_Adaptivity_uniform_history_test_verifier
import Theorems.hex_c5.hex_2c.Thm_StudentTeacher976_Adaptivity_terminal_round_characterization
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing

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
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem getD_true_iff (o : Option Bool) : o.getD false = true ↔ o = some true := by
   cases o with
   | none => simp
   | some b => cases b <;> simp


 theorem sigma_zero_oracle_pure (O : Oracle) (hO : {x | O x = true} ∈ Sigma 0) :
     ComputableTidilyInPolyTime O encBits encBool :=
   base_oracle_elimination.1 O hO

 theorem inFP_zero_pure {f : Word → Word} (h : InFP 0 f) :
     ComputableTidilyInPolyTime f encBits encBits :=
   base_oracle_elimination.2 f h

 theorem length_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => r x.length) encBits encUnary := by
   have h := ComputableTidilyInPolyTime.length_bits.comp (inFP_zero_pure hr)
   simpa only [Function.comp_def, List.length_replicate] using h

 theorem resource_function_pure (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (fun x : Word => resource r x.length) encBits encUnary := by
   have hpad : ComputableTidilyInPolyTime (fun x : Word => if x.isEmpty then [false] else x) encBits encBits :=
     ComputableTidilyInPolyTime.bitsIsEmpty.cond (ComputableTidilyInPolyTime.const [false]) ComputableTidilyInPolyTime.id'
   have h := (length_function_pure r hr).comp hpad
   convert h using 1
   funext x
   cases x with
   | nil => simp [resource]
   | cons b x => simp [resource, Nat.max_eq_right (show 1 ≤ x.length+1 by omega)]

end StudentTeacher976.Adaptivity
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
namespace StudentTeacher976.Adaptivity.HonestTeacher
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
def encode (x : Word) (H : List (List Word)) : Word := tup [x,tup (H.map tup)]
def input (s : Word) : Word := field s 0
def past (s : Word) : List Word := TupleCodec.decodeTuple (field s 1)
def argument (s : Word) : Word :=
  tup [input s,List.replicate ((past s).length+1) true,tup (past s)]
def finish (u : Word) : Word :=
  let state := field (field u 0) 0
  tup [input state,tup (past state ++ [tup (TupleCodec.decodeTuple (field u 1))])]
theorem encode_poly : ComputableTidilyInPolyTime
    (fun p : Word × List (List Word) => encode p.1 p.2)
    (encPair encBits (encList (encList encBits))) encBits := by
  have hh := ComputableTidilyInPolyTime.map TupleCodec.encode_poly
  have ht := TupleCodec.encode_poly.comp hh
  have hx := ComputableTidilyInPolyTime.fst encBits (encList (encList encBits))
  have hhist := ht.comp (ComputableTidilyInPolyTime.snd encBits (encList (encList encBits)))
  unfold encode
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem input_poly : ComputableTidilyInPolyTime input encBits encBits := field_poly 0
theorem past_poly : ComputableTidilyInPolyTime past encBits (encList encBits) :=
  TupleCodec.decoder_poly.tidy.comp (field_poly 1)

theorem argument_poly : ComputableTidilyInPolyTime argument encBits encBits := by
  have hx := input_poly
  have hn := (ComputableTidilyInPolyTime.length_list encBits).comp past_poly
  have hnum : ComputableTidilyInPolyTime
      (fun s : Word => List.replicate ((past s).length+1) true) encBits encBits := by
    convert (ComputableTidilyInPolyTime.encode encUnary).comp
      (g := fun s : Word => (past s).length+1) (by fun_prop) using 1
    funext s
    exact (encUnary_apply _).symm
  have hh := TupleCodec.encode_poly.comp past_poly
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem finish_poly : ComputableTidilyInPolyTime finish encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hx := input_poly.comp (h0.comp h0)
  have hh := past_poly.comp (h0.comp h0)
  have hb := TupleCodec.encode_poly.comp (TupleCodec.decoder_poly.tidy.comp h1)
  unfold finish
  apply TupleCodec.encode_poly.comp
  have happ : ComputableTidilyInPolyTime
      (fun s : Word => past (field (field s 0) 0) ++
        [tup (TupleCodec.decodeTuple (field s 1))]) encBits (encList encBits) := by
    fun_prop
  have hhist := TupleCodec.encode_poly.comp happ
  fun_prop

theorem input_encode (x : Word) (H : List (List Word)) : input (encode x H)=x := by
  simp [input,encode,field,TupleCodec.decode_tup]
theorem past_encode (x : Word) (H : List (List Word)) : past (encode x H)=H.map tup := by
  simp [past,encode,field,TupleCodec.decode_tup]
theorem argument_encode (x : Word) (H : List (List Word)) :
    argument (encode x H)=tup [x,List.replicate (H.length+1) true,tup (H.map tup)] := by
  simp [argument,input_encode,past_encode]


end StudentTeacher976.Adaptivity.HonestTeacher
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
namespace StudentTeacher976.Adaptivity.HonestTeacher
open QAdvFew.PoQOracle
theorem encode_length_bound (x : Word) (H : List (List Word)) (q w : ℕ)
    (hH : HistoryShape H.length q w H) :
    (encode x H).length≤2*x.length+4*H.length*(2*q*(w+1)+1)+4 := by
  have hrows : ∀ B∈H,(tup B).length≤2*q*(w+1) := by
    intro B hB
    have hb := AdviceEncoding.tup_bound B w (fun z hz => ((hH.2 B hB).2 z hz).le)
    rwa [(hH.2 B hB).1] at hb
  have hh := AdviceEncoding.tup_bound (H.map tup) (2*q*(w+1)) (by
    intro b hb
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hb
    exact hrows B hB)
  simp only [List.length_map] at hh
  rw [encode,AdviceEncoding.tup_pair_length]
  nlinarith [hh]


end StudentTeacher976.Adaptivity.HonestTeacher
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalHonestTeacherRun
open QAdvFew.PoQOracle
def history (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := history f teacher x t
    H ++ [teacher x t H (f x t H)]

theorem history_length (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (t : ℕ) :
    (history f teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [history,ih]

theorem history_take (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s≤t) :
    (history f teacher x t).take s=history f teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [history_length])
    · rw [history,List.take_append_of_le_length (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_getD (f : Student) (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) (s t : ℕ) (hst : s<t) :
    (history f teacher x t).getD s []=teacher x s (history f teacher x s) (f x s (history f teacher x s)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [history,List.getD_append_right _ _ _ _ (by rw [history_length])]
      simp [history_length]
    · rw [history,List.getD_append _ _ _ _ (by rw [history_length];omega)]
      exact ih (by omega)

theorem history_eq_rec (f : Student)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word) :
    history f teacher x = Nat.rec [] (fun t past => past ++ [teacher x t past (f x t past)]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [history,ih]


end StudentTeacher976.Adaptivity.CausalHonestTeacherRun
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
namespace StudentTeacher976.Adaptivity.CausalTeacherData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open HonestTeacher (encode encode_poly input input_poly past past_poly argument argument_poly finish finish_poly argument_encode)
def teacherArgument (u : Word) : Word :=
  let a := argument (field u 0)
  tup [field a 0,field a 1,field a 2,field u 1]
theorem teacherArgument_poly : ComputableTidilyInPolyTime teacherArgument encBits encBits := by
  have ha := argument_poly.comp (field_poly 0)
  have h0 := (field_poly 0).comp ha
  have h1 := (field_poly 1).comp ha
  have h2 := (field_poly 2).comp ha
  have hC := field_poly 1
  unfold teacherArgument
  exact TupleCodec.encode_poly.comp (h0.cons' (h1.cons' (h2.cons' (hC.cons' (ComputableTidilyInPolyTime.const [])))))
def step (G T : Word → Word) (s : Word) : Word :=
  let u := tup [s,G (argument s)]
  finish (tup [u,T (teacherArgument u)])
theorem step_inFP (i : ℕ) (G T : Word → Word) (hG : InFP i G) (hT : InFP i T) :
    InFP i (step G T) := by
  let C := fun s => G (argument s)
  have hC : InFP i C := uniform_oracle_function_composition i argument G
    (pure_inFP i _ argument_poly) hG
  let U := fun s => tup [s,C s]
  have hU : InFP i U := uniform_oracle_input_retention i C hC
  let V := fun u => T (teacherArgument u)
  have hV : InFP i V := uniform_oracle_function_composition i teacherArgument T
    (pure_inFP i _ teacherArgument_poly) hT
  have hret := uniform_oracle_input_retention i V hV
  have hboth := uniform_oracle_function_composition i U _ hU hret
  exact uniform_oracle_function_composition i _ finish hboth (pure_inFP i _ finish_poly)
theorem teacherArgument_encode (x : Word) (H : List (List Word)) (C : List Word) :
    teacherArgument (tup [encode x H,tup C])=
      tup [x,List.replicate (H.length+1) true,tup (H.map tup),tup C] := by
  simp [teacherArgument,field,TupleCodec.decode_tup,argument_encode]
theorem step_encode (G T : Word → Word) (f : Student)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hG : ∀ x t H,G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hT : ∀ x t H C,T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C))
    (x : Word) (H : List (List Word)) :
    step G T (encode x H)=encode x (H ++ [teacher x H.length H (f x H.length H)]) := by
  unfold step
  rw [argument_encode,hG]
  dsimp only
  rw [teacherArgument_encode,hT]
  simp [finish,encode,HonestTeacher.input,HonestTeacher.past,field,TupleCodec.decode_tup,List.map_append]
theorem iterates_encode (G T : Word → Word) (f : Student)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (hG : ∀ x t H,G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hT : ∀ x t H C,T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C))
    (x : Word) (t : ℕ) :
    (step G T)^[t] (encode x [])=encode x (CausalHonestTeacherRun.history f teacher x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,step_encode G T f teacher hG hT,CausalHonestTeacherRun.history_length]
    rfl

def prep (r : ℕ → ℕ) (x : Word) : ℕ × Word := (resource r x.length,encode x [])
theorem prep_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ComputableTidilyInPolyTime (prep r) encBits (encPair encUnary encBits) := by
  have hstart : ComputableTidilyInPolyTime (fun x : Word => encode x []) encBits encBits := by
    apply encode_poly.comp (g := fun x : Word => (x,[]))
    fun_prop
  exact (resource_function_pure r hr).prod hstart
end StudentTeacher976.Adaptivity.CausalTeacherData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CheckedHistoryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def past (s : Word) : List (List Word) :=
  (TupleCodec.decodeTuple (field s 1)).map TupleCodec.decodeTuple

def legal (q : ℕ → ℕ) (c : Polynomial ℕ) (s : Word) : Bool :=
  (past s).all fun B => decide (B.length=resource q (field s 0).length) &&
    B.all fun z => decide (z.length=c.eval (field s 0).length)

theorem past_poly : ComputableTidilyInPolyTime past encBits (encList (encList encBits)) := by
  unfold past
  exact (ComputableTidilyInPolyTime.map TupleCodec.decoder_poly.tidy).comp
    (TupleCodec.decoder_poly.tidy.comp (field_poly 1))

theorem legal_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) (c : Polynomial ℕ) :
    ComputableTidilyInPolyTime (legal q c) encBits encBool := by
  have hq' := (resource_function_pure q hq).comp (field_poly 0)
  have hc := ComputableTidilyInPolyTime.unary_eval c
  have hx := field_poly 0
  unfold legal
  apply ComputableTidilyInPolyTime.allWithInput past_poly
  have hctx := ComputableTidilyInPolyTime.fst encBits (encList encBits)
  have hB := ComputableTidilyInPolyTime.snd encBits (encList encBits)
  have hlen := (ComputableTidilyInPolyTime.length_list encBits).comp hB
  have hcount := hq'.comp hctx
  have hw : ComputableTidilyInPolyTime
      (fun a : Word × List Word => a.2.all fun z => decide (z.length=c.eval (field a.1 0).length))
      (encPair encBits (encList encBits)) encBool := by
    apply ComputableTidilyInPolyTime.allWithInput hB
    fun_prop
  have heq : ComputableTidilyInPolyTime
      (fun a : Word × List Word => decide (a.2.length=resource q (field a.1 0).length))
      (encPair encBits (encList encBits)) encBool := by fun_prop
  exact ComputableTidilyInPolyTime.bool_and.comp (heq.prod hw)

theorem past_encode (x : Word) (H : List (List Word)) :
    past (HonestTeacher.encode x H)=H := by
  simp [past,HonestTeacher.encode,field,TupleCodec.decode_tup,List.map_map,Function.comp_def]

theorem legal_encode (q : ℕ → ℕ) (c : Polynomial ℕ) (x : Word) (H : List (List Word)) :
    legal q c (HonestTeacher.encode x H)=true ↔
      HistoryShape H.length (resource q x.length) (c.eval x.length) H := by
  rw [legal,past_encode]
  simp only [HonestTeacher.encode,field,TupleCodec.decode_tup,List.getD_cons_zero,
    List.all_eq_true,Bool.and_eq_true_iff,decide_eq_true_eq]
  exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
end StudentTeacher976.Adaptivity.CheckedHistoryData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.LosingHistoryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

theorem field_padded (a v : Word) : field (tup [a] ++ v) 0=a := by
  have he : tup [a] ++ v=a.flatMap (fun b => [true,b]) ++ [false,false] ++ v := by
    simp [tup,List.append_assoc]
  unfold field TupleCodec.decodeTuple
  rw [he,TupleCodec.convert_encoded,frames_frame_append]
  rfl

def state (s : Word) : Word := HonestTeacher.encode (field s 0)
  ((TupleCodec.decodeTuple (field (field s 1) 0)).map TupleCodec.decodeTuple)
theorem state_poly : ComputableTidilyInPolyTime state encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hh := h0.comp h1
  have hp := (ComputableTidilyInPolyTime.map TupleCodec.decoder_poly.tidy).comp
    (TupleCodec.decoder_poly.tidy.comp hh)
  exact HonestTeacher.encode_poly.comp (h0.prod hp)

theorem state_pair (x z : Word) :
    state (tup [x,z])=HonestTeacher.encode x
      ((TupleCodec.decodeTuple (field z 0)).map TupleCodec.decodeTuple) := by
  simp only [state,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]

theorem state_padded (x : Word) (H : List (List Word)) (v : Word) :
    state (tup [x,tup [tup (H.map tup)] ++ v])=HonestTeacher.encode x H := by
  rw [state_pair,field_padded,TupleCodec.decode_tup]
  simp [List.map_map,Function.comp_def,TupleCodec.decode_tup]

def gate (r q : ℕ → ℕ) (c : Polynomial ℕ) (s : Word) : Word :=
  [decide ((CheckedHistoryData.past (field s 0)).length=resource r (field (field s 0) 0).length) &&
    CheckedHistoryData.legal q c (field s 0) && !(field s 1).headD false]

theorem gate_poly (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q) (c : Polynomial ℕ) :
    ComputableTidilyInPolyTime (gate r q c) encBits encBits := by
  have hp := CheckedHistoryData.past_poly.comp (field_poly 0)
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hx := h0.comp h0
  have hR := (resource_function_pure r hr).comp hx
  have hlegal := (CheckedHistoryData.legal_poly q hq c).comp h0
  unfold gate
  fun_prop

theorem gate_encoded (r q : ℕ → ℕ) (c : Polynomial ℕ) (C : Word → Word)
    (x : Word) (H : List (List Word)) :
    (gate r q c (tup [HonestTeacher.encode x H,C (HonestTeacher.encode x H)])).headD false=true ↔
      HistoryShape (resource r x.length) (resource q x.length) (c.eval x.length) H ∧
      (C (HonestTeacher.encode x H)).headD false=false := by
  simp only [gate,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.headD_cons,
    Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_true_eq]
  rw [CheckedHistoryData.past_encode,CheckedHistoryData.legal_encode]
  have hx : (TupleCodec.decodeTuple (HonestTeacher.encode x H)).getD 0 []=x := by
    simp [HonestTeacher.encode,TupleCodec.decode_tup]
  rw [hx]
  constructor
  · rintro ⟨⟨he,hlegal⟩,hfalse⟩
    exact ⟨by simpa only [he] using hlegal,hfalse⟩
  · rintro ⟨hlegal,hfalse⟩
    exact ⟨⟨hlegal.1,by simpa only [hlegal.1] using hlegal⟩,hfalse⟩
end StudentTeacher976.Adaptivity.LosingHistoryData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ParallelTwoRoundData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def history (z : Word) : List (List Word) :=
  (TupleCodec.decodeTuple (field z 0)).map TupleCodec.decodeTuple

def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
theorem triple_poly : ComputableTidilyInPolyTime triple encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold triple
  apply TupleCodec.encode_poly.comp
  fun_prop

def state (s : Word) : Word := LosingHistoryData.state (tup [field s 0,field s 2])
theorem state_poly : ComputableTidilyInPolyTime state encBits encBits := by
  have h0 := field_poly 0
  have h2 := field_poly 2
  have ha : ComputableTidilyInPolyTime (fun s : Word => tup [field s 0,field s 2]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  exact LosingHistoryData.state_poly.comp ha

theorem state_encoded (x Y z : Word) :
    state (tup [x,Y,z])=HonestTeacher.encode x (history z) := by
  simp only [state,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
  exact LosingHistoryData.state_pair x z

def studentArgument (s : Word) : Word := tup [field s 0,[true,true],field (state s) 1]
theorem studentArgument_poly : ComputableTidilyInPolyTime studentArgument encBits encBits := by
  have h0 := field_poly 0
  have hH := (field_poly 1).comp state_poly
  unfold studentArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem studentArgument_encoded (x Y z : Word) :
    studentArgument (tup [x,Y,z])=tup [x,[true,true],tup ((history z).map tup)] := by
  unfold studentArgument
  rw [state_encoded]
  simp [field,TupleCodec.decode_tup,HonestTeacher.encode]

def post (q : ℕ → ℕ) (p : Polynomial ℕ) (u : Word) : Word :=
  let s := field u 0
  let bits := field u 1
  [decide (triple s=s) &&
    ((LosingHistoryData.gate (fun _ => 1) q p (tup [state s,field bits 1])).headD false &&
      decide (field s 1=field bits 0))]

theorem post_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (post q p) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have ht := triple_poly
  have hs := state_poly
  have hconst : PolyTimeLength (fun _ => 1) := pure_inFP 0 _ (ComputableTidilyInPolyTime.const [true])
  have hg := LosingHistoryData.gate_poly (fun _ => 1) q hconst hq p
  have harg : ComputableTidilyInPolyTime
      (fun u : Word => tup [state (field u 0),field (field u 1) 1]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hhead : ComputableTidilyInPolyTime (fun w : Word => w.headD false) encBits encBool := by fun_prop
  have hflag := hhead.comp (hg.comp harg)
  have hcanonical := (ht.comp h0).decide_eq' h0
  have heq : ComputableTidilyInPolyTime
      (fun u : Word => decide (field (field u 0) 1=field (field u 1) 0)) encBits encBool := by fun_prop
  unfold post
  exact (hcanonical.bool_and' (hflag.bool_and' heq)).bitsCons (ComputableTidilyInPolyTime.const [])

theorem post_encoded (q : ℕ → ℕ) (p : Polynomial ℕ) (x Y z B flag : Word) :
    (post q p (tup [tup [x,Y,z],tup [B,flag]])).headD false=true ↔
      HistoryShape 1 (resource q x.length) (p.eval x.length) (history z) ∧
      flag.headD false=false ∧ Y=B := by
  have htr : triple (tup [x,Y,z])=tup [x,Y,z] := by simp [triple,field,TupleCodec.decode_tup]
  simp only [post,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
    List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq,htr,true_and]
  rw [state_encoded,LosingHistoryData.gate_encoded (fun _ => 1) q p (fun _ => flag)]
  simp only [resource]
  tauto

theorem frame_bound (q : ℕ → ℕ) (hq : PolyTimeLength q) (p : Polynomial ℕ) :
    ∃ c : Polynomial ℕ,∀ (x : Word) (H : List (List Word)),
      HistoryShape 1 (resource q x.length) (p.eval x.length) H →
      (tup [tup (H.map tup)]).length≤c.eval x.length := by
  obtain ⟨AQ,hAQ⟩ := (resource_function_pure q hq).polyBounded_length.exists_polynomial
  simp only [encUnary_apply,List.length_replicate,encBits_apply] at hAQ
  refine ⟨8*AQ*(p+1)+6,?_⟩
  intro x H hH
  have hrows : ∀ row∈H.map tup,row.length≤2*resource q x.length*(p.eval x.length+1) := by
    intro row hrow
    obtain ⟨Z,hZ,rfl⟩ := List.mem_map.mp hrow
    have hb := AdviceEncoding.tup_bound Z (p.eval x.length) (fun z hz => ((hH.2 Z hZ).2 z hz).le)
    rwa [(hH.2 Z hZ).1] at hb
  have ho := AdviceEncoding.tup_bound (H.map tup) (2*resource q x.length*(p.eval x.length+1)) hrows
  simp only [List.length_map,hH.1] at ho
  have hm := Nat.mul_le_mul_right (p.eval x.length+1) (Nat.mul_le_mul_left 2 (hAQ x))
  have he : (tup [tup (H.map tup)]).length=2*(tup (H.map tup)).length+2 := by
    rw [AdviceEncoding.tup_cons_length]
    rfl
  rw [he]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one]
  nlinarith only [ho,hm]
end StudentTeacher976.Adaptivity.ParallelTwoRoundData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.ReconstructibleParallelCertificates
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open ParallelTwoRoundData

def good (q : ℕ → ℕ) (p : Polynomial ℕ) (C : Word → Word) (f : Student)
    (x Y z : Word) : Prop :=
  HistoryShape 1 (resource q x.length) (p.eval x.length) (history z) ∧
  (C (HonestTeacher.encode x (history z))).headD false=false ∧ Y=tup (f x 1 (history z))

theorem efficient (i : ℕ) (q : ℕ → ℕ) (hq : PolyTimeLength q) (p : Polynomial ℕ)
    (C : Word → Word) (hC : InFP i C) (f : Student) (hf : UniformStudent i f) :
    {s | ∃ x Y z,s=tup [x,Y,z] ∧ good q p C f x Y z}∈Delta i := by
  obtain ⟨F,hF,hFs⟩ := hf
  let T := fun s => F (studentArgument s)
  have hT : InFP i T := uniform_oracle_function_composition i _ F
    (pure_inFP i _ studentArgument_poly) hF
  let E := fun s => C (state s)
  have hE : InFP i E := uniform_oracle_function_composition i _ C
    (pure_inFP i _ state_poly) hC
  let bits := fun s => tup [T s,E s]
  have hbits : InFP i bits := uniform_oracle_function_pairing i T E hT hE
  let G := fun s => post q p (tup [s,bits s])
  have hG : InFP i G := uniform_oracle_function_composition i _ (post q p)
    (uniform_oracle_input_retention i bits hbits) (pure_inFP i _ (post_poly q hq p))
  have hTe (x Y z : Word) : T (tup [x,Y,z])=tup (f x 1 (history z)) := by
    dsimp only [T]
    rw [studentArgument_encoded]
    simpa only [List.replicate_succ,List.replicate_zero] using hFs x 1 (history z)
  have hEe (x Y z : Word) : E (tup [x,Y,z])=C (HonestTeacher.encode x (history z)) := by
    dsimp only [E]
    rw [state_encoded]
  have hGe (x Y z : Word) : (G (tup [x,Y,z])).headD false=true ↔ good q p C f x Y z := by
    dsimp only [G,bits]
    rw [hTe,hEe,post_encoded]
    rfl
  have hcanon (s : Word) (h : (G s).headD false=true) : triple s=s := by
    simp only [G,post,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
      List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨G,hG,?_⟩
  intro s
  constructor
  · rintro ⟨x,Y,z,rfl,h⟩
    exact (hGe x Y z).mpr h
  · intro h
    have hc := hcanon s h
    refine ⟨field s 0,field s 1,field s 2,hc.symm,?_⟩
    apply (hGe _ _ _).mp
    change (G (triple s)).headD false=true
    rwa [hc]

theorem initial_uniform (i : ℕ) (f : Student) (hf : UniformStudent i f) :
    InFP i (fun x => tup (f x 0 [])) := by
  obtain ⟨F,hF,hFs⟩ := hf
  have harg : ComputableTidilyInPolyTime (fun x : Word => tup [x,[true],tup []]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  have h := uniform_oracle_function_composition i _ F (pure_inFP i _ harg) hF
  convert h using 1
  funext x
  simpa only [List.replicate_succ,List.replicate_zero,List.map_nil] using (hFs x 0 []).symm

private theorem first_false_iff {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) (q : ℕ → ℕ) (C : Word → Word)
    (hCs : ∀ (x : Word) (H : List (List Word)),
      (C (HonestTeacher.encode x H)).headD false=true ↔
        ∃ t,t<H.length ∧ ∃ j,j<(f x t (H.take t)).length ∧
          P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []))
    (x : Word) (H : List (List Word)) (hH : H.length=1)
    (hfirst : (f x 0 []).length=resource q x.length) :
    (C (HonestTeacher.encode x H)).headD false=false ↔
      ∀ j,j<resource q x.length → ¬P.test x ((f x 0 []).getD j []) ((H.getD 0 []).getD j []) := by
  constructor
  · intro hc j hj ht
    have hp : (C (HonestTeacher.encode x H)).headD false=true := (hCs x H).mpr
      ⟨0,by omega,j,by simpa only [List.take_zero,hfirst] using hj,by simpa only [List.take_zero] using ht⟩
    rw [hc] at hp
    cases hp
  · intro hbad
    apply Bool.eq_false_iff.mpr
    intro hp
    obtain ⟨t,ht,j,hj,hpass⟩ := (hCs x H).mp hp
    have ht0 : t=0 := by omega
    subst t
    apply hbad j (by simpa only [List.take_zero,hfirst] using hj)
    simpa only [List.take_zero] using hpass

theorem reconstruction (i : ℕ) (f : Student) (hf : UniformStudent i f) :
    ∃ E : Word → List Word, InFP i (fun s => tup (E s)) ∧ ∀ x z,
      E (tup [x,z])=f x 1 (history z) := by
  obtain ⟨F,hF,hFs⟩ := hf
  let arg := fun s : Word => studentArgument (tup [field s 0,[],field s 1])
  have harg : ComputableTidilyInPolyTime arg encBits encBits := by
    apply studentArgument_poly.comp
    have h0 := field_poly 0
    have h1 := field_poly 1
    apply TupleCodec.encode_poly.comp
    fun_prop
  have h := uniform_oracle_function_composition i arg F (pure_inFP i _ harg) hF
  have hresult (s : Word) : F (arg s)=tup (f (field s 0) 1 (history (field s 1))) := by
    dsimp only [arg]
    rw [studentArgument_encoded]
    simpa only [List.replicate_succ,List.replicate_zero] using hFs (field s 0) 1 (history (field s 1))
  refine ⟨fun s => f (field s 0) 1 (history (field s 1)),?_,?_⟩
  · convert h using 1
    funext s
    exact (hresult s).symm
  · intro x z
    simp only [field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]

theorem certificates (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f) :
    ∃ (c b : Polynomial ℕ) (D : Word → Word) (E : Word → List Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ InFP i (fun s => tup (E s)) ∧ {s | ∃ x Y z,s=tup [x,Y,z] ∧ V x Y z}∈Delta i ∧
      (∀ x,D x=tup (f x 0 [])) ∧
      (∀ x Y z,V x Y z → Y=tup (E (tup [x,z]))) ∧
      (∀ x z,z.length=c.eval x.length → (tup (E (tup [x,z]))).length≤b.eval x.length) ∧
      (∀ (x : Word) (B : List Word) (z : Word),V x (tup B) z →
        B.length=resource q x.length ∧ ∃ j,j<resource q x.length ∧ R x (B.getD j [])) ∧
      (∀ x,(∀ j,j<resource q x.length → ¬R x ((f x 0 []).getD j [])) →
        ∃ (B : List Word) (z : Word),z.length=c.eval x.length ∧ V x (tup B) z) := by
  classical
  obtain ⟨C,hC,hCs⟩ := uniform_history_test_verifier i P f hf
  have hCs' : ∀ (x : Word) (H : List (List Word)),
      (C (HonestTeacher.encode x H)).headD false=true ↔
        ∃ t,t<H.length ∧ ∃ j,j<(f x t (H.take t)).length ∧
          P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := hCs
  have hfirst (x : Word) : (f x 0 []).length=resource q x.length :=
    hcount x 0 [] (by omega) (by simp [HistoryShape])
  obtain ⟨c,hc⟩ := frame_bound q hq P.refutationLength
  obtain ⟨E,hE,hEs⟩ := reconstruction i f hf
  obtain ⟨A,hA⟩ := uniform_word_output_polynomial_bound hE
  let b := A.comp (2*Polynomial.X+2*c+4)
  refine ⟨c,b,fun x => tup (f x 0 []),E,good q P.refutationLength C f,
    initial_uniform i f hf,hE,efficient i q hq P.refutationLength C hC f hf,fun _ => rfl,?_,?_,?_,?_⟩
  · intro x Y z hgood
    exact hgood.2.2.trans (congrArg tup (hEs x z)).symm
  · intro x z hz
    have he : (tup [x,z]).length=2*x.length+2*z.length+4 := by
      simp only [AdviceEncoding.tup_cons_length]
      change 2*x.length+2+(2*z.length+2+0)=_
      omega
    have h := hA (tup [x,z])
    rw [he,hz] at h
    simpa only [b,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_ofNat,Polynomial.eval_X] using h
  · intro x B z hgood
    obtain ⟨hH,hfalse,he⟩ := hgood
    have hB : B=f x 1 (history z) := by
      have hd := congrArg TupleCodec.decodeTuple he
      simpa only [TupleCodec.decode_tup] using hd
    rw [hB]
    refine ⟨hcount x 1 (history z) (by omega) hH,?_⟩
    have hbad := (first_false_iff P f q C hCs' x (history z) hH.1 (hfirst x)).mp hfalse
    have hpref : HistoryShape (history z).length (resource q x.length)
        (P.refutationLength.eval x.length) (history z) := by simpa only [hH.1] using hH
    have hterm := (terminal_round_characterization P f (fun _ => 2) q
      (by intro n; simp [resource])).mp hwin x (history z) hpref
      (by simp only [hH.1,resource])
    have hno : ∀ t,t<(history z).length → ∀ j,j<resource q x.length →
        ¬P.test x ((f x t ((history z).take t)).getD j []) (((history z).getD t []).getD j []) := by
      intro t ht j hj
      have ht0 : t=0 := by have hh := hH.1;omega
      subst t
      simpa only [List.take_zero] using hbad j hj
    have hout := hterm hno
    simpa only [hH.1] using hout
  · intro x hbad
    have href : ∀ j : Fin (resource q x.length),∃ z : Word,
        z.length=P.refutationLength.eval x.length ∧ ¬P.test x ((f x 0 []).getD j.val []) z := by
      intro j
      have hn := mt (P.represents x ((f x 0 []).getD j.val [])).mpr (hbad j.val j.isLt)
      push_neg at hn
      exact hn
    choose Z hZlen hZbad using href
    let H : List (List Word) := [List.ofFn Z]
    have hH : HistoryShape 1 (resource q x.length) (P.refutationLength.eval x.length) H := by
      refine ⟨rfl,?_⟩
      intro row hrow
      have he : row=List.ofFn Z := by simpa only [H,List.mem_singleton] using hrow
      subst row
      refine ⟨by simp,?_⟩
      intro w hw
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
      exact hZlen j
    have hno : ∀ j,j<resource q x.length →
        ¬P.test x ((f x 0 []).getD j []) ((H.getD 0 []).getD j []) := by
      intro j hj
      have he : (List.ofFn Z).getD j []=Z ⟨j,hj⟩ := by
        rw [List.getD_eq_getElem _ _ (by simpa using hj)]
        simp
      simpa only [H,List.getD_cons_zero,he] using hZbad ⟨j,hj⟩
    have hfalse := (first_false_iff P f q C hCs' x H hH.1 (hfirst x)).mpr hno
    let a := tup [tup (H.map tup)]
    let z := a ++ List.replicate (c.eval x.length-a.length) false
    have hlen : a.length≤c.eval x.length := hc x H hH
    have hhist : history z=H := by
      unfold history z a
      rw [LosingHistoryData.field_padded,TupleCodec.decode_tup]
      simp [List.map_map,Function.comp_def,TupleCodec.decode_tup]
    refine ⟨f x 1 H,z,?_,?_⟩
    · simp only [z,List.length_append,List.length_replicate]
      omega
    · change HistoryShape 1 (resource q x.length) (P.refutationLength.eval x.length) (history z) ∧
        (C (HonestTeacher.encode x (history z))).headD false=false ∧
        tup (f x 1 H)=tup (f x 1 (history z))
      rw [hhist]
      exact ⟨hH,hfalse,rfl⟩
end StudentTeacher976.Adaptivity.ReconstructibleParallelCertificates
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f) :
    ∃ (c b : Polynomial ℕ) (D : Word → Word) (E : Word → List Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ InFP i (fun s => tup (E s)) ∧ {s | ∃ x Y z,s=tup [x,Y,z] ∧ V x Y z}∈Delta i ∧
      (∀ x,D x=tup (f x 0 [])) ∧
      (∀ x Y z,V x Y z → Y=tup (E (tup [x,z]))) ∧
      (∀ x z,z.length=c.eval x.length → (tup (E (tup [x,z]))).length≤b.eval x.length) ∧
      (∀ (x : Word) (B : List Word) (z : Word),V x (tup B) z →
        B.length=resource q x.length ∧ ∃ j,j<resource q x.length ∧ R x (B.getD j [])) ∧
      (∀ x,(∀ j,j<resource q x.length → ¬R x ((f x 0 []).getD j [])) →
        ∃ (B : List Word) (z : Word),z.length=c.eval x.length ∧ V x (tup B) z) := ReconstructibleParallelCertificates.certificates i R P q hq f hf hcount hwin
end
