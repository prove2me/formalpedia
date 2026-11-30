-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_bounded_oracle_iteration_on_domain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T13:38:25.06086+00:00
-- url     : https://prove2.me/submissions/070a21c9-67ad-4039-8550-a164ed2769b3

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e9.hex_4a.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition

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
namespace StudentTeacher976.Adaptivity.UniformDomainIteration
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
def post (B : Polynomial ℕ) (u : Word) : Word :=
  tup [field u 0,(field u 1).take (B.eval (field u 0).length)]
def step (F : Word → Word) (B : Polynomial ℕ) (u : Word) : Word :=
  post B (tup [field u 0,F (field u 1)])
def prepare (prep : Word → ℕ × Word) (x : Word) : ℕ × Word :=
  ((prep x).1,tup [x,(prep x).2])
private theorem post_poly (B : Polynomial ℕ) : ComputableTidilyInPolyTime (post B) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hn := ComputableTidilyInPolyTime.length_bits.comp h0
  have hb := (ComputableTidilyInPolyTime.unary_eval B).comp hn
  unfold post
  exact TupleCodec.encode_poly.comp (by fun_prop)
private theorem step_uniform (i : ℕ) (F : Word → Word) (hF : InFP i F) (B : Polynomial ℕ) :
    InFP i (step F B) := by
  have hcall := uniform_oracle_function_composition i (fun s => field s 1) F
    (pure_inFP i _ (field_poly 1)) hF
  have hpair := uniform_oracle_function_pairing i (fun s => field s 0) _
    (pure_inFP i _ (field_poly 0)) hcall
  exact uniform_oracle_function_composition i _ (post B) hpair (pure_inFP i _ (post_poly B))
private theorem prepare_poly (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits)) :
    ComputableTidilyInPolyTime (prepare prep) encBits (encPair encUnary encBits) := by
  have hs := hp.snd'
  have he := TupleCodec.encode_poly.comp (ComputableTidilyInPolyTime.id'.cons'
    (hs.cons' (ComputableTidilyInPolyTime.const [])))
  exact hp.fst'.prod he
private theorem step_encoded (F : Word → Word) (B : Polynomial ℕ) (x s : Word) :
    step F B (tup [x,s])=tup [x,(F s).take (B.eval x.length)] := by
  simp [step,post,field,TupleCodec.decode_tup]
private theorem bounded_orbit (F : Word → Word) (B : Polynomial ℕ) (x s : Word)
    (hs : s.length≤B.eval x.length) (j : ℕ) :
    ∃ v : Word,v.length≤B.eval x.length ∧ (step F B)^[j] (tup [x,s])=tup [x,v] := by
  induction j with
  | zero => exact ⟨s,hs,rfl⟩
  | succ j ih =>
    obtain ⟨v,hv,he⟩ := ih
    rw [Function.iterate_succ_apply',he,step_encoded]
    exact ⟨_,by simp only [List.length_take];omega,rfl⟩
private theorem correct_at (F : Word → Word) (prep : Word → ℕ × Word) (B : Polynomial ℕ)
    (x : Word) (horbit : ∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length)
    (j : ℕ) (hj : j≤(prep x).1) :
    (step F B)^[j] (tup [x,(prep x).2])=tup [x,F^[j] (prep x).2] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih (by omega),step_encoded]
    rw [List.take_of_length_le (by simpa only [Function.iterate_succ_apply'] using horbit (j+1) hj)]
    rw [Function.iterate_succ_apply']
/-- A uniform clipped machine agrees with the original bounded orbit on its domain. -/
theorem uniform (i : ℕ) (F : Word → Word) (hF : InFP i F)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    ∃ G : Word → Word,InFP i G ∧ ∀ x∈D,G x=F^[(prep x).1] (prep x).2 := by
  obtain ⟨Q,hQ⟩ := hp.polyBounded_length.exists_polynomial
  have hinit (x : Word) : (prep x).2.length≤Q.eval x.length := by
    have h := hQ x
    simp only [encPair_apply,List.length_append,length_frame,encUnary_apply,
      List.length_replicate,encBits_apply] at h
    omega
  let C := B+Q
  have hinitC (x : Word) : (prep x).2.length≤C.eval x.length := by
    have h := hinit x
    simp only [C,Polynomial.eval_add]
    omega
  have hgood (x : Word) (hx : x∈D) :
      ∀ j≤(prep x).1,(F^[j] (prep x).2).length≤C.eval x.length := by
    intro j hj
    have h := horbit x hx j hj
    simp only [C,Polynomial.eval_add]
    omega
  let K := 2*Polynomial.X+2*C+4
  have hbound : ∀ x : Word,∀ j≤(prepare prep x).1,
      ((step F C)^[j] (prepare prep x).2).length≤K.eval x.length := by
    intro x j hj
    obtain ⟨v,hv,he⟩ := bounded_orbit F C x (prep x).2 (hinitC x) j
    change ((step F C)^[j] (tup [x,(prep x).2])).length≤_
    rw [he,AdviceEncoding.tup_pair_length]
    simp only [K,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
    omega
  have hiter := uniform_bounded_oracle_iteration i (step F C) (step_uniform i F hF C)
    (prepare prep) (prepare_poly prep hp) K hbound
  let G := fun x => field ((step F C)^[(prepare prep x).1] (prepare prep x).2) 1
  have hG : InFP i G := uniform_oracle_function_composition i _ (fun u => field u 1) hiter
    (pure_inFP i _ (field_poly 1))
  refine ⟨G,hG,?_⟩
  intro x hx
  change field ((step F C)^[(prep x).1] (tup [x,(prep x).2])) 1 = _
  rw [correct_at F prep C x (hgood x hx) _ le_rfl]
  simp [field,TupleCodec.decode_tup]
end StudentTeacher976.Adaptivity.UniformDomainIteration
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity Turing.MultiTapeTM
theorem solution (i : ℕ) (F : Word → Word) (hF : InFP i F)
    (prep : Word → ℕ × Word)
    (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
    (B : Polynomial ℕ) (D : Set Word)
    (horbit : ∀ x∈D,∀ j≤(prep x).1,(F^[j] (prep x).2).length≤B.eval x.length) :
    ∃ G : Word → Word,InFP i G ∧ ∀ x∈D,G x=F^[(prep x).1] (prep x).2 := UniformDomainIteration.uniform i F hF prep hp B D horbit
end
