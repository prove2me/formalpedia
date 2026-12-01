-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.sigma_preimage_under_uniform_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:05:33.591883+00:00
-- url     : https://prove2.me/submissions/d726a98b-3bd5-43b1-a207-7018e16cd129

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_8a.hex_20.Thm_StudentTeacher976_Adaptivity_witness_presentation_characterization
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_51.hex_a6.Thm_StudentTeacher976_Adaptivity_uniform_word_output_polynomial_bound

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
namespace StudentTeacher976.Adaptivity.SigmaFunctionPreimage
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

private theorem pair_mem (T : Word → Word → Prop) (x y : Word) :
    (∃ a b,tup [x,y]=tup [a,b] ∧ T a b) ↔ T x y := by
  constructor
  · rintro ⟨a,b,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,rfl,h⟩

private theorem poly_mono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n≤p.eval m := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)

def pairCode (s : Word) : Word := tup [field s 0,field s 1]
def query (c : Polynomial ℕ) (s : Word) : Word :=
  tup [field s 1,(field (field s 0) 1).take (c.eval (field s 1).length)]
def post (s : Word) : Word :=
  [decide (pairCode (field s 0)=field s 0) && (field s 1).headD false]

theorem pairCode_poly : ComputableTidilyInPolyTime pairCode encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold pairCode
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem query_poly (c : Polynomial ℕ) : ComputableTidilyInPolyTime (query c) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hc := ComputableTidilyInPolyTime.unary_eval c
  unfold query
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem post_poly : ComputableTidilyInPolyTime post encBits encBits := by
  have hp := pairCode_poly
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold post
  fun_prop

theorem matrix_efficient (i : ℕ) {L : Language} (W : WitnessPresentation i L)
    (F : Word → Word) (hF : InFP i F) :
    {s | ∃ x z,s=tup [x,z] ∧ W.test (F x) (z.take (W.length.eval (F x).length))}∈Delta i := by
  obtain ⟨D,hD,hDs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp W.efficient
  have hDtest (x w : Word) : (D (tup [x,w])).headD false=true ↔ W.test x w :=
    (hDs _).symm.trans (pair_mem W.test x w)
  let A := fun s => F (field s 0)
  have hA : InFP i A := uniform_oracle_function_composition i (fun s => field s 0) F
    (pure_inFP i _ (field_poly 0)) hF
  let Q := fun s => query W.length (tup [s,A s])
  have hQ : InFP i Q := uniform_oracle_function_composition i _ _
    (uniform_oracle_input_retention i A hA) (pure_inFP i _ (query_poly W.length))
  let C := fun s => D (Q s)
  have hC : InFP i C := uniform_oracle_function_composition i Q D hQ hD
  let E := fun s => post (tup [s,C s])
  have hE : InFP i E := uniform_oracle_function_composition i _ post
    (uniform_oracle_input_retention i C hC) (pure_inFP i _ post_poly)
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨E,hE,?_⟩
  intro s
  have hs : (E s).headD false=true ↔ pairCode s=s ∧
      W.test (F (field s 0)) ((field s 1).take (W.length.eval (F (field s 0)).length)) := by
    simp only [E,post,C,Q,A,query,field,TupleCodec.decode_tup,List.getD_cons_zero,
      List.getD_cons_succ,List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq,hDtest]
  rw [hs]
  constructor
  · rintro ⟨x,z,rfl,h⟩
    exact ⟨by simp [pairCode,field,TupleCodec.decode_tup],by simpa [field,TupleCodec.decode_tup] using h⟩
  · rintro ⟨he,h⟩
    exact ⟨field s 0,field s 1,he.symm,h⟩

theorem preimage (i : ℕ) (L : Language) (hL : L∈Sigma (i+1))
    (F : Word → Word) (hF : InFP i F) : F ⁻¹' L∈Sigma (i+1) := by
  obtain ⟨W⟩ := (witness_presentation_characterization i L).mpr hL
  obtain ⟨p,hp⟩ := uniform_word_output_polynomial_bound hF
  let b := W.length.comp p
  have hbound (x : Word) : W.length.eval (F x).length≤b.eval x.length := by
    dsimp only [b]
    rw [Polynomial.eval_comp]
    exact poly_mono W.length (hp x)
  apply (witness_presentation_characterization i (F ⁻¹' L)).mp
  refine ⟨{ length := b
            test := fun x z => W.test (F x) (z.take (W.length.eval (F x).length))
            efficient := matrix_efficient i W F hF
            represents := ?_ }⟩
  intro x
  change F x∈L ↔ ∃ z : Word,z.length=b.eval x.length ∧
    W.test (F x) (z.take (W.length.eval (F x).length))
  constructor
  · intro hx
    obtain ⟨w,hw,hW⟩ := (W.represents (F x)).mp hx
    let z := w ++ List.replicate (b.eval x.length-w.length) false
    refine ⟨z,?_,?_⟩
    · have hlen := hbound x
      simp only [z,List.length_append,List.length_replicate]
      omega
    · have ht : z.take (W.length.eval (F x).length)=w := by rw [←hw];exact List.take_left
      rwa [ht]
  · rintro ⟨z,hz,hW⟩
    apply (W.represents (F x)).mpr
    refine ⟨z.take (W.length.eval (F x).length),?_,hW⟩
    simp only [List.length_take,hz]
    exact Nat.min_eq_left (hbound x)
end StudentTeacher976.Adaptivity.SigmaFunctionPreimage
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (hL : L∈StudentTeacher976.Adaptivity.Sigma (i+1))
    (F : Word → Word) (hF : InFP i F) : F ⁻¹' L∈StudentTeacher976.Adaptivity.Sigma (i+1) := SigmaFunctionPreimage.preimage i L hL F hF
end
