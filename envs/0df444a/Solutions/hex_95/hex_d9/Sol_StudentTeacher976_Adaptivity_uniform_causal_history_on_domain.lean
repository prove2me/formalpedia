-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_causal_history_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T15:26:01.868531+00:00
-- url     : https://prove2.me/submissions/a758f068-b214-457a-b830-87ee7fdc6f3c

import Theorems.hex_8f.hex_d0.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration_on_domain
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
namespace StudentTeacher976.Adaptivity.CausalTeacherRunBound
open QAdvFew.PoQOracle Turing.MultiTapeTM
open CausalTeacherData (step step_inFP iterates_encode prep prep_poly)
open CausalHonestTeacherRun (history history_length)

theorem history_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (f : Student) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (x : Word)
    (hwidth : ∀ t,t<resource r x.length →
      (teacher x t (history f teacher x t) (f x t (history f teacher x t))).length =
        (f x t (history f teacher x t)).length ∧
      ∀ z∈teacher x t (history f teacher x t) (f x t (history f teacher x t)),
        z.length=P.refutationLength.eval x.length)
    (t : ℕ) (ht : t≤resource r x.length) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length)
      (history f teacher x t) := by
  refine ⟨history_length _ _ _ _,?_⟩
  induction t with
  | zero => simp [history]
  | succ t ih =>
    have hprev : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length)
        (history f teacher x t) := ⟨history_length _ _ _ _,ih (by omega)⟩
    have hlen := (hshape.1.choose_spec x t _ (by omega) hprev).1
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · exact (ih (by omega)) B hB
    · have he : B=teacher x t (history f teacher x t) (f x t (history f teacher x t)) := by simpa using hB
      subst B
      exact ⟨(hwidth t (by omega)).1.trans hlen,(hwidth t (by omega)).2⟩

theorem encoded_history_on_domain (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word)
    (G T : Word → Word) (hG : InFP i G) (hT : InFP i T)
    (hGs : ∀ x t H,G (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (f x t H))
    (hTs : ∀ x t H C,T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C))
    (domain : Set Word)
    (hwidth : ∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (history f teacher x t) (f x t (history f teacher x t))).length =
        (f x t (history f teacher x t)).length ∧
      ∀ z∈teacher x t (history f teacher x t) (f x t (history f teacher x t)),
        z.length=P.refutationLength.eval x.length) :
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,
      U x=HonestTeacher.encode x (history f teacher x (resource r x.length)) := by
  obtain ⟨A,hA⟩ := (resource_function_pure r hr).polyBounded_length.exists_polynomial
  obtain ⟨Q,hQ⟩ := (resource_function_pure q hq).polyBounded_length.exists_polynomial
  simp only [encUnary_apply,List.length_replicate,encBits_apply] at hA hQ
  let B : Polynomial ℕ := 2*Polynomial.X+4*A*(2*Q*(P.refutationLength+1)+1)+4
  have horbit : ∀ x∈domain,∀ j≤(prep r x).1,
      ((step G T)^[j] (prep r x).2).length≤B.eval x.length := by
    intro x hx j hj
    change ((step G T)^[j] (HonestTeacher.encode x [])).length≤_
    rw [iterates_encode G T f teacher hGs hTs]
    have hstate := history_shape P r q f hshape teacher x (hwidth x hx) j hj
    have hstate' : HistoryShape (history f teacher x j).length (resource q x.length)
        (P.refutationLength.eval x.length) (history f teacher x j) := by
      simpa only [history_length] using hstate
    have hb := HonestTeacher.encode_length_bound x (history f teacher x j) _ _ hstate'
    simp only [history_length] at hb
    have hjA : j≤A.eval x.length := hj.trans (hA x)
    have hfac : 2*resource q x.length*(P.refutationLength.eval x.length+1)+1 ≤
        2*Q.eval x.length*(P.refutationLength.eval x.length+1)+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hQ x))) 1
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hjA) hfac
    simp only [B,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_X,Polynomial.eval_one]
    omega
  obtain ⟨U,hU,hUs⟩ := uniform_bounded_oracle_iteration_on_domain i (step G T)
    (step_inFP i G T hG hT) (prep r) (prep_poly r hr) B domain horbit
  refine ⟨U,hU,?_⟩
  intro x hx
  exact (hUs x hx).trans (iterates_encode G T f teacher hGs hTs x _)
end StudentTeacher976.Adaptivity.CausalTeacherRunBound
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalHistoryOnDomain
open QAdvFew.PoQOracle

theorem realization (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,
      U x=tup [x,tup ((H x (resource r x.length)).map tup)] := by
  dsimp only
  intro hwidth
  obtain ⟨G,hG,hGs⟩ := hf
  obtain ⟨T,hT,hTs⟩ := hTeacher
  have hrec (x : Word) (t : ℕ) : CausalHonestTeacherRun.history f teacher x t=Nat.rec []
      (fun u past => past ++ [teacher x u past (f x u past)]) t :=
    congrFun (CausalHonestTeacherRun.history_eq_rec f teacher x) t
  have hw : ∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (CausalHonestTeacherRun.history f teacher x t)
        (f x t (CausalHonestTeacherRun.history f teacher x t))).length=
        (f x t (CausalHonestTeacherRun.history f teacher x t)).length ∧
      ∀ z∈teacher x t (CausalHonestTeacherRun.history f teacher x t)
        (f x t (CausalHonestTeacherRun.history f teacher x t)),
        z.length=P.refutationLength.eval x.length := by
    intro x hx t ht
    simpa only [← hrec x t] using hwidth x hx t ht
  obtain ⟨U,hU,hUs⟩ := CausalTeacherRunBound.encoded_history_on_domain i P r q hr hq
    f hshape teacher G T hG hT hGs hTs domain hw
  refine ⟨U,hU,?_⟩
  intro x hx
  simpa only [HonestTeacher.encode,hrec] using hUs x hx
end StudentTeacher976.Adaptivity.CausalHistoryOnDomain
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hr : PolyTimeLength r) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P r q f)
    (teacher : Word → ℕ → List (List Word) → List Word → List Word) (domain : Set Word)
    (hTeacher : ∃ T : Word → Word,InFP i T ∧ ∀ x t H C,
      T (tup [x,List.replicate (t+1) true,tup (H.map tup),tup C])=tup (teacher x t H C)) :
    let H : Word → ℕ → List (List Word) := fun x => Nat.rec []
      (fun t past => past ++ [teacher x t past (f x t past)])
    (∀ x∈domain,∀ t,t<resource r x.length →
      (teacher x t (H x t) (f x t (H x t))).length=(f x t (H x t)).length ∧
      ∀ z∈teacher x t (H x t) (f x t (H x t)),z.length=P.refutationLength.eval x.length) →
    ∃ U : Word → Word,InFP i U ∧ ∀ x∈domain,
      U x=tup [x,tup ((H x (resource r x.length)).map tup)] := CausalHistoryOnDomain.realization i P r q hr hq f hf hshape teacher domain hTeacher
end
