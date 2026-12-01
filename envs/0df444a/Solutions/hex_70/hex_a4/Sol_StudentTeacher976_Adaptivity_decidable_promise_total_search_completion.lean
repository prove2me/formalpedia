-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.decidable_promise_total_search_completion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:52:09.81665+00:00
-- url     : https://prove2.me/submissions/d89d2d8a-5467-43bc-95e5-d64eccb15a4a

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Theorems.hex_0d.hex_6e.Thm_StudentTeacher976_Adaptivity_delta_boolean_closure
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_c0.hex_65.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_conditional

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
namespace StudentTeacher976.Adaptivity.PromiseSearchCompletion
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def fallbackGuard (s : Word) : Bool :=
  decide (tup [field s 0,field s 1]=s) && decide (field s 1=[])

theorem fallbackGuard_poly : ComputableTidilyInPolyTime fallbackGuard encBits encBool := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp : ComputableTidilyInPolyTime (fun s : Word => tup [field s 0,field s 1]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold fallbackGuard
  exact (hp.decide_eq' ComputableTidilyInPolyTime.id').bool_and'
    (h1.decide_eq' (ComputableTidilyInPolyTime.const []))

theorem off_promise_graph (i : ℕ) (V : Language) (hV : V∈Delta i) :
    {s | ∃ x y,s=tup [x,y] ∧ x∉V ∧ y=[]}∈Delta i := by
  have hc := (delta_boolean_closure i V V hV hV).1
  have h := delta_uniform_guarded_preimage i Vᶜ hc (fun s => field s 0)
    (pure_inFP i _ (field_poly 0)) fallbackGuard fallbackGuard_poly
  have heq : {s : Word | fallbackGuard s=true ∧ field s 0∈Vᶜ}=
      {s | ∃ x y,s=tup [x,y] ∧ x∉V ∧ y=[]} := by
    ext s
    constructor
    · rintro ⟨hg,hv⟩
      have hguard : tup [field s 0,field s 1]=s ∧ field s 1=[] := by
        simpa only [fallbackGuard,Bool.and_eq_true_iff,decide_eq_true_eq] using hg
      exact ⟨field s 0,field s 1,hguard.1.symm,hv,hguard.2⟩
    · rintro ⟨x,y,rfl,hv,rfl⟩
      simpa [fallbackGuard,field,TupleCodec.decode_tup] using hv
  rwa [heq] at h

theorem completion (i : ℕ) (V : Language) (T : SearchRelation)
    (hV : V∈Delta i)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ x∈V ∧ T x y}∈Delta i)
    (htotal : ∀ x,x∈V → ∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,x∈V → T x y → y.length ≤ b.eval x.length) :
    ∃ U : SearchRelation,
      {s | ∃ x y,s=tup [x,y] ∧ U x y}∈Delta i ∧
      (∀ x,∃ y,U x y) ∧
      (∀ x y,U x y → y.length ≤ b.eval x.length) ∧
      (∀ x y,U x y ↔ (x∈V ∧ T x y) ∨ (x∉V ∧ y=[])) ∧
      ((∃ F : Word → Word,InFP i F ∧ ∀ x,U x (F x)) ↔
        ∃ F : Word → Word,InFP i F ∧ ∀ x,x∈V → T x (F x)) := by
  classical
  let U : SearchRelation := fun x y => (x∈V ∧ T x y) ∨ (x∉V ∧ y=[])
  have hU : {s | ∃ x y,s=tup [x,y] ∧ U x y}∈Delta i := by
    have h := (delta_boolean_closure i _ _ hT (off_promise_graph i V hV)).2.2
    have heq : ({s | ∃ x y,s=tup [x,y] ∧ x∈V ∧ T x y} ∪
        {s | ∃ x y,s=tup [x,y] ∧ x∉V ∧ y=[]})=
        {s | ∃ x y,s=tup [x,y] ∧ U x y} := by
      ext s
      constructor
      · rintro (⟨x,y,rfl,hv,ht⟩|⟨x,y,rfl,hv,hy⟩)
        · exact ⟨x,y,rfl,Or.inl ⟨hv,ht⟩⟩
        · exact ⟨x,y,rfl,Or.inr ⟨hv,hy⟩⟩
      · rintro ⟨x,y,rfl,(hv|hv)⟩
        · exact Or.inl ⟨x,y,rfl,hv⟩
        · exact Or.inr ⟨x,y,rfl,hv⟩
    rwa [heq] at h
  refine ⟨U,hU,?_,?_,fun _ _ => Iff.rfl,?_⟩
  · intro x
    by_cases hx : x∈V
    · obtain ⟨y,hy⟩ := htotal x hx
      exact ⟨y,Or.inl ⟨hx,hy⟩⟩
    · exact ⟨[],Or.inr ⟨hx,rfl⟩⟩
  · intro x y h
    rcases h with h|h
    · exact hbound x y h.1 h.2
    · rw [h.2]
      exact Nat.zero_le _
  · constructor
    · rintro ⟨F,hF,hs⟩
      refine ⟨F,hF,?_⟩
      intro x hx
      rcases hs x with h|h
      · exact h.2
      · exact (h.1 hx).elim
    · rintro ⟨F,hF,hs⟩
      obtain ⟨C,hC,hCs⟩ := (delta_decision_iff_uniform_boolean_function i V).mp hV
      let G := fun x => if (C x).headD false then F x else []
      have hG : InFP i G := uniform_oracle_function_conditional i C F (fun _ => []) hC hF
        (pure_inFP i _ (ComputableTidilyInPolyTime.const []))
      refine ⟨G,hG,?_⟩
      intro x
      by_cases hx : x∈V
      · have hb := (hCs x).mp hx
        exact Or.inl ⟨hx,by simpa only [G,hb,↓reduceIte] using hs x hx⟩
      · have hb : (C x).headD false=false := Bool.eq_false_iff.mpr (fun h => hx ((hCs x).mpr h))
        refine Or.inr ⟨hx,?_⟩
        change (if (C x).headD false=true then F x else [])=[]
        exact if_neg (by rw [hb];decide)
end StudentTeacher976.Adaptivity.PromiseSearchCompletion
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (V : Language) (T : SearchRelation)
    (hV : V∈Delta i)
    (hT : {s | ∃ x y,s=tup [x,y] ∧ x∈V ∧ T x y}∈Delta i)
    (htotal : ∀ x,x∈V → ∃ y,T x y) (b : Polynomial ℕ)
    (hbound : ∀ x y,x∈V → T x y → y.length ≤ b.eval x.length) :
    ∃ U : SearchRelation,
      {s | ∃ x y,s=tup [x,y] ∧ U x y}∈Delta i ∧
      (∀ x,∃ y,U x y) ∧
      (∀ x y,U x y → y.length ≤ b.eval x.length) ∧
      (∀ x y,U x y ↔ (x∈V ∧ T x y) ∨ (x∉V ∧ y=[])) ∧
      ((∃ F : Word → Word,InFP i F ∧ ∀ x,U x (F x)) ↔
        ∃ F : Word → Word,InFP i F ∧ ∀ x,x∈V → T x (F x)) := PromiseSearchCompletion.completion i V T hV hT htotal b hbound
end
