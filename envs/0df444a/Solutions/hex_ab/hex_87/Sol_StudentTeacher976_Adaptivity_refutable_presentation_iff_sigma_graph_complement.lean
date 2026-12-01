-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.refutable_presentation_iff_sigma_graph_complement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:40:59.070496+00:00
-- url     : https://prove2.me/submissions/54230f36-2a64-416e-8af1-eb3c7068bb63

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_a8.hex_75.Thm_StudentTeacher976_Adaptivity_bounded_universal_relation_graph_complement
import Theorems.hex_60.hex_71.Thm_StudentTeacher976_Adaptivity_bounded_relation_positive_graph_certificates
import Theorems.hex_9f.hex_56.Thm_StudentTeacher976_Adaptivity_sigma_preimage_under_uniform_function
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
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
namespace StudentTeacher976.Adaptivity.RefutableGraphCharacterization
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

private theorem pair_mem (R : SearchRelation) (x y : Word) :
    (∃ a b,tup [x,y]=tup [a,b] ∧ R a b) ↔ R x y := by
  constructor
  · rintro ⟨a,b,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,rfl,h⟩

private theorem triple_mem (V : Word → Word → Word → Prop) (x y z : Word) :
    (∃ a b c,tup [x,y,z]=tup [a,b,c] ∧ V a b c) ↔ V x y z := by
  constructor
  · rintro ⟨a,b,c,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,z,rfl,h⟩

def pairCode (s : Word) : Word := tup [field s 0,field s 1]
theorem pairCode_poly : ComputableTidilyInPolyTime pairCode encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold pairCode
  apply TupleCodec.encode_poly.comp
  fun_prop

def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
theorem triple_poly : ComputableTidilyInPolyTime triple encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold triple
  apply TupleCodec.encode_poly.comp
  fun_prop

def guard (b : Polynomial ℕ) (reject : Word) (s : Word) : Word :=
  if pairCode s=s ∧ (field s 1).length≤b.eval (field s 0).length then s else reject

theorem guard_poly (b : Polynomial ℕ) (reject : Word) :
    ComputableTidilyInPolyTime (guard b reject) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hc := pairCode_poly
  have hb := ComputableTidilyInPolyTime.unary_eval b
  unfold guard
  apply ComputableTidilyInPolyTime.ite_decide
  · fun_prop
  · exact ComputableTidilyInPolyTime.id'
  · exact ComputableTidilyInPolyTime.const reject

def test (b : Polynomial ℕ) (V : Word → Word → Word → Prop) (x y z : Word) : Prop :=
  y.length≤b.eval x.length ∧ ¬V x y z

def post (b : Polynomial ℕ) (v : Word) : Word :=
  [decide (triple (field v 0)=field v 0) &&
    (decide ((field (field v 0) 1).length≤b.eval (field (field v 0) 0).length) &&
      !(field v 1).headD false)]

theorem post_poly (b : Polynomial ℕ) : ComputableTidilyInPolyTime (post b) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have ht := triple_poly
  have hb := ComputableTidilyInPolyTime.unary_eval b
  unfold post
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem efficient (i : ℕ) (b : Polynomial ℕ) (V : Word → Word → Word → Prop)
    (hV : {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ test b V x y z}∈Delta i := by
  obtain ⟨F,hF,hFs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp hV
  have hFtr (x y z : Word) : (F (tup [x,y,z])).headD false=true ↔ V x y z :=
    (hFs _).symm.trans (triple_mem V x y z)
  let E := fun s => F (triple s)
  have hE : InFP i E := uniform_oracle_function_composition i _ F
    (pure_inFP i _ triple_poly) hF
  let C := fun s => post b (tup [s,E s])
  have hC : InFP i C := uniform_oracle_function_composition i _ (post b)
    (uniform_oracle_input_retention i E hE) (pure_inFP i _ (post_poly b))
  have hCs (s : Word) : (C s).headD false=true ↔
      triple s=s ∧ test b V (field s 0) (field s 1) (field s 2) := by
    simp only [C,post,E,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
      List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq,Bool.not_eq_true',
      Bool.eq_false_iff,ne_eq,test,triple,hFtr]
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨C,hC,?_⟩
  intro s
  rw [hCs]
  constructor
  · rintro ⟨x,y,z,rfl,h⟩
    simp [triple,field,TupleCodec.decode_tup,h]
  · rintro ⟨he,h⟩
    exact ⟨field s 0,field s 1,field s 2,he.symm,h⟩

theorem characterization (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y) (hbound : ∀ x y,R x y → y.length≤b.eval x.length) :
    Nonempty (RefutablePresentation i R) ↔
      ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈Sigma (i+1) := by
  constructor
  · rintro ⟨P⟩
    exact bounded_universal_relation_graph_complement i R P.test P.refutationLength P.efficient P.represents
  · intro hco
    classical
    let L : Language := ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ
    let S : SearchRelation := fun x y => y.length≤b.eval x.length ∧ ¬R x y
    obtain ⟨y0,hy0⟩ := htotal []
    let reject := tup [[],y0]
    have hbad : reject∉L := by
      intro h
      exact h ⟨[],y0,rfl,hy0⟩
    let G := guard b reject
    have hpre : G ⁻¹' L∈Sigma (i+1) := sigma_preimage_under_uniform_function i L hco G
      (pure_inFP i _ (guard_poly b reject))
    have heq : G ⁻¹' L={s | ∃ x y,s=tup [x,y] ∧ S x y} := by
      ext s
      constructor
      · intro hm
        by_cases hg : pairCode s=s ∧ (field s 1).length≤b.eval (field s 0).length
        · have hgs : G s=s := by simp [G,guard,hg]
          change G s∈L at hm
          rw [hgs] at hm
          refine ⟨field s 0,field s 1,hg.1.symm,hg.2,?_⟩
          intro hR
          exact hm ⟨field s 0,field s 1,hg.1.symm,hR⟩
        · have hgs : G s=reject := by simp [G,guard,hg]
          change G s∈L at hm
          rw [hgs] at hm
          exact False.elim (hbad hm)
      · rintro ⟨x,y,rfl,hsize,hnot⟩
        have hgs : G (tup [x,y])=tup [x,y] := by
          simp [G,guard,pairCode,field,TupleCodec.decode_tup,hsize]
        change G (tup [x,y])∈L
        rw [hgs]
        intro hm
        exact hnot ((pair_mem R x y).mp hm)
    rw [heq] at hpre
    obtain ⟨c,V,hV,hVs⟩ := bounded_relation_positive_graph_certificates i S b
      (fun x y h => h.1) hpre
    refine ⟨{
      answerBound := b
      refutationLength := c
      test := test b V
      efficient := efficient i b V hV
      total := htotal
      bounded := hbound
      represents := ?_}⟩
    intro x y
    constructor
    · intro hR z hz
      refine ⟨hbound x y hR,?_⟩
      intro hv
      exact ((hVs x y).mpr ⟨z,hz,hv⟩).2 hR
    · intro hall
      have hsize := (hall (List.replicate (c.eval x.length) false) (by simp)).1
      by_contra hnot
      obtain ⟨z,hz,hv⟩ := (hVs x y).mp ⟨hsize,hnot⟩
      exact (hall z hz).2 hv
end StudentTeacher976.Adaptivity.RefutableGraphCharacterization
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (b : Polynomial ℕ)
    (htotal : ∀ x,∃ y,R x y) (hbound : ∀ x y,R x y → y.length≤b.eval x.length) :
    Nonempty (RefutablePresentation i R) ↔
      ({s : Word | ∃ x y,s=tup [x,y] ∧ R x y} : Language)ᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) := RefutableGraphCharacterization.characterization i R b htotal hbound
end
