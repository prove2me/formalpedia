-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.two_round_strategy_yields_conditional_positive_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T20:46:28.661421+00:00
-- url     : https://prove2.me/submissions/d250db7d-2c7f-455d-afb5-20b2ad98b8d2

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing

set_option autoImplicit false

section

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TwoRoundCertificates

def first (f : Student) (x : Word) : Word := (f x 0 []).getD 0 []
def second (f : Student) (x z : Word) : Word := (f x 1 [[z]]).getD 0 []

/-- For one query in each of two rounds, refuting the first candidate forces
the final candidate to be a genuine answer. This is an exact semantic
characterization, with no efficiency condition on the teacher. -/
theorem wins_iff {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) :
    StudentWins P (fun _ => 2) (fun _ => 1) f ↔
      ∀ x z, z.length = P.refutationLength.eval x.length →
        P.test x (first f x) z ∨ R x (second f x z) := by
  classical
  constructor
  · intro hwin x z hz
    by_cases hfirst : P.test x (first f x) z
    · exact Or.inl hfirst
    · right
      apply (P.represents _ _).mpr
      intro w hw
      have hshape : HistoryShape (resource (fun _ => 2) x.length)
          (resource (fun _ => 1) x.length) (P.refutationLength.eval x.length)
          [[z],[w]] := by simp [HistoryShape, resource, hz, hw]
      obtain ⟨t, ht, j, hj, hgood⟩ := hwin x [[z],[w]] hshape
      have hj0 : j = 0 := by change j < 1 at hj; omega
      have ht01 : t = 0 ∨ t = 1 := by change t < 2 at ht; omega
      subst j
      rcases ht01 with rfl | rfl
      · exact False.elim (hfirst (by simpa [first] using hgood))
      · simpa [second] using hgood
  · intro hlocal x H hH
    have hlen : H.length = 2 := hH.1
    obtain ⟨B, C, rfl⟩ := List.length_eq_two.mp hlen
    obtain ⟨hB, hzB⟩ := hH.2 B (by simp)
    obtain ⟨hC, hzC⟩ := hH.2 C (by simp)
    obtain ⟨z, rfl⟩ := List.length_eq_one_iff.mp hB
    obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hC
    have hz : z.length = P.refutationLength.eval x.length := hzB z (by simp)
    have hw : w.length = P.refutationLength.eval x.length := hzC w (by simp)
    rcases hlocal x z hz with hfirst | hfinal
    · exact ⟨0, by simp [resource], 0, by simp [resource], by simpa [first] using hfirst⟩
    · exact ⟨1, by simp [resource], 0, by simp [resource],
        by simpa [second] using (P.represents _ _).mp hfinal w hw⟩

def certificate {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (f : Student) (x y z : Word) : Prop :=
  ¬ P.test x (first f x) z ∧ y = second f x z

theorem certificate_sound {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student)
    (hwin : StudentWins P (fun _ => 2) (fun _ => 1) f)
    (x y z : Word) (hz : z.length = P.refutationLength.eval x.length)
    (hcert : certificate P f x y z) : R x y := by
  obtain ⟨hbad, rfl⟩ := hcert
  exact ((wins_iff P f).mp hwin x z hz).resolve_left hbad

theorem certificate_exists {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (x : Word)
    (hbad : ¬ R x (first f x)) :
    ∃ y z, z.length = P.refutationLength.eval x.length ∧ certificate P f x y z := by
  classical
  have hn := mt (P.represents x (first f x)).mpr hbad
  push_neg at hn
  obtain ⟨z, hz, htest⟩ := hn
  exact ⟨second f x z, z, hz, htest, rfl⟩

end StudentTeacher976.Adaptivity.TwoRoundCertificates
end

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
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem delta_iff_uniform_boolean (i : ℕ) (L : Language) :
    L∈Delta i ↔ ∃ F : Word → Word,InFP i F ∧ ∀ x,x∈L ↔ (F x).headD false=true :=
  delta_decision_iff_uniform_boolean_function i L
namespace OracleComputations
 theorem inFP_compose (i : ℕ) (F G : Word → Word) (hF : InFP i F) (hG : InFP i G) :
    InFP i (fun x => G (F x)) := uniform_oracle_function_composition i F G hF hG
 theorem inFP_post (i : ℕ) (F G : Word → Word) (hF : InFP i F)
    (hG : ComputableTidilyInPolyTime G encBits encBits) : InFP i (fun x => G (F x)) :=
  uniform_oracle_function_composition i F G hF (pure_inFP i G hG)
 theorem inFP_retain (i : ℕ) (F : Word → Word) (hF : InFP i F) :
    InFP i (fun x => tup [x,F x]) := uniform_oracle_input_retention i F hF
end OracleComputations
namespace OracleProducts
 theorem pair_inFP (i : ℕ) (F G : Word → Word) (hF : InFP i F) (hG : InFP i G) :
    InFP i (fun x => tup [F x,G x]) := uniform_oracle_function_pairing i F G hF hG
end OracleProducts
end StudentTeacher976.Adaptivity
end

section

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TwoRoundCertificates
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def defaultArgument (x : Word) : Word := tup [x,[true],tup []]
def firstArgument (s : Word) : Word := tup [field s 0,[true],tup []]
def secondArgument (s : Word) : Word :=
  tup [field s 0,[true,true],tup [tup [field s 2]]]
def testArgument (u : Word) : Word :=
  let s := field u 0
  tup [field s 0,field u 1,field s 2]
def canonicalTriple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def certificatePost (u : Word) : Word :=
  let s := field u 0
  let bits := field u 1
  [decide (canonicalTriple s = s) &&
    !(field bits 1).headD false && decide (field s 1 = field bits 0)]

theorem defaultArgument_poly : ComputableTidilyInPolyTime defaultArgument encBits encBits := by
  unfold defaultArgument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem firstArgument_poly : ComputableTidilyInPolyTime firstArgument encBits encBits := by
  have h0 := field_poly 0
  unfold firstArgument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem secondArgument_poly : ComputableTidilyInPolyTime secondArgument encBits encBits := by
  have h0 := field_poly 0
  have h2 := field_poly 2
  have hz : ComputableTidilyInPolyTime (fun s : Word => tup [field s 2]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hh : ComputableTidilyInPolyTime (fun s : Word => tup [tup [field s 2]])
      encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold secondArgument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem testArgument_poly : ComputableTidilyInPolyTime testArgument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold testArgument
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem canonicalTriple_poly : ComputableTidilyInPolyTime canonicalTriple encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold canonicalTriple
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem certificatePost_poly : ComputableTidilyInPolyTime certificatePost encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have ht := canonicalTriple_poly
  unfold certificatePost
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

private theorem triple_mem (T : Word → Word → Word → Prop) (x y z : Word) :
    (∃ a b c, tup [x,y,z] = tup [a,b,c] ∧ T a b c) ↔ T x y z := by
  constructor
  · rintro ⟨a,b,c,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,z,rfl,h⟩

theorem certificate_efficient {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (hf : UniformStudent i f) :
    {s | ∃ x y z, s = tup [x,y,z] ∧ certificate P f x y z} ∈ Delta i := by
  obtain ⟨F,hF,hFs⟩ := hf
  obtain ⟨T,hT,hTs⟩ := (delta_iff_uniform_boolean i _).mp P.efficient
  have htest (x y z : Word) : (T (tup [x,y,z])).headD false = true ↔ P.test x y z :=
    (hTs _).symm.trans (triple_mem P.test x y z)
  let A := fun s => field (F (firstArgument s)) 0
  let B := fun s => field (F (secondArgument s)) 0
  have hA : InFP i A := OracleComputations.inFP_post i _ (fun s => field s 0)
    (OracleComputations.inFP_compose i firstArgument F (pure_inFP i _ firstArgument_poly) hF)
    (field_poly 0)
  have hB : InFP i B := OracleComputations.inFP_post i _ (fun s => field s 0)
    (OracleComputations.inFP_compose i secondArgument F (pure_inFP i _ secondArgument_poly) hF)
    (field_poly 0)
  have hAs (s : Word) : A s = first f (field s 0) := by
    change field (F (tup [field s 0,List.replicate (0+1) true,
      tup (([] : List (List Word)).map tup)])) 0 = _
    rw [hFs]
    simp [first,field,TupleCodec.decode_tup]
  have hBs (s : Word) : B s = second f (field s 0) (field s 2) := by
    change field (F (tup [field s 0,List.replicate (1+1) true,
      tup (([[field s 2]] : List (List Word)).map tup)])) 0 = _
    rw [hFs]
    simp [second,field,TupleCodec.decode_tup]
  let argument := fun s => testArgument (tup [s,A s])
  have harg : InFP i argument := OracleComputations.inFP_post i _ testArgument
    (OracleComputations.inFP_retain i A hA) testArgument_poly
  let flag := fun s => T (argument s)
  have hflag : InFP i flag := OracleComputations.inFP_compose i argument T harg hT
  let bits := fun s => tup [B s,flag s]
  have hbits : InFP i bits := OracleProducts.pair_inFP i B flag hB hflag
  let C := fun s => certificatePost (tup [s,bits s])
  have hC : InFP i C := OracleComputations.inFP_post i _ certificatePost
    (OracleComputations.inFP_retain i bits hbits) certificatePost_poly
  apply (delta_iff_uniform_boolean i _).mpr
  refine ⟨C,hC,?_⟩
  intro s
  have hhead : (C s).headD false = true ↔ canonicalTriple s = s ∧
      certificate P f (field s 0) (field s 1) (field s 2) := by
    simp only [C,certificatePost,bits,flag,argument,testArgument,field,
      TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,List.headD_cons,
      Bool.and_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,decide_eq_true_eq]
    rw [htest,hAs,hBs]
    simp only [certificate]
    tauto
  rw [hhead]
  constructor
  · rintro ⟨x,y,z,rfl,h⟩
    simpa [canonicalTriple,field,TupleCodec.decode_tup] using h
  · rintro ⟨he,h⟩
    exact ⟨field s 0,field s 1,field s 2,he.symm,h⟩

theorem first_uniform {i : ℕ} (f : Student) (hf : UniformStudent i f) :
    InFP i (first f) := by
  obtain ⟨F,hF,hFs⟩ := hf
  have h := OracleComputations.inFP_post i _ (fun s => field s 0)
    (OracleComputations.inFP_compose i defaultArgument F
      (pure_inFP i _ defaultArgument_poly) hF) (field_poly 0)
  convert h using 1
  funext x
  change (f x 0 []).getD 0 [] =
    field (F (tup [x,List.replicate (0+1) true,tup (([] : List (List Word)).map tup)])) 0
  rw [hFs]
  simp [field,TupleCodec.decode_tup]

/-- A two-round one-query strategy yields an efficient default and a sound
positive refinement on precisely the inputs where that default is invalid. -/
theorem extracted_refinement {i : ℕ} {R : SearchRelation}
    (P : RefutablePresentation i R) (f : Student) (hf : UniformStudent i f)
    (hwin : StudentWins P (fun _ => 2) (fun _ => 1) f) :
    ∃ (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x y z, s = tup [x,y,z] ∧ V x y z} ∈ Delta i ∧
      (∀ x y z, z.length = P.refutationLength.eval x.length → V x y z → R x y) ∧
      (∀ x, ¬ R x (D x) →
        ∃ y z, z.length = P.refutationLength.eval x.length ∧ V x y z) := by
  exact ⟨first f,certificate P f,first_uniform f hf,certificate_efficient P f hf,
    certificate_sound P f hwin,certificate_exists P f⟩

end StudentTeacher976.Adaptivity.TwoRoundCertificates
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.TwoRoundCertificateExtraction
open QAdvFew.PoQOracle

theorem certificates (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (f : Student) (hf : UniformStudent i f)
    (hwin : StudentWins P (fun _ => 2) (fun _ => 1) f) :
    ∃ (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      (∀ x,D x=(f x 0 []).getD 0 []) ∧
      (∀ x y z,V x y z ↔
        ¬P.test x ((f x 0 []).getD 0 []) z ∧ y=(f x 1 [[z]]).getD 0 []) ∧
      (∀ x y z,z.length=P.refutationLength.eval x.length → V x y z → R x y) ∧
      (∀ x,¬R x (D x) → ∃ y z,z.length=P.refutationLength.eval x.length ∧ V x y z) := by
  exact ⟨TwoRoundCertificates.first f,TwoRoundCertificates.certificate P f,
    TwoRoundCertificates.first_uniform f hf,TwoRoundCertificates.certificate_efficient P f hf,
    fun _ => rfl,fun _ _ _ => Iff.rfl,
    TwoRoundCertificates.certificate_sound P f hwin,TwoRoundCertificates.certificate_exists P f⟩
end StudentTeacher976.Adaptivity.TwoRoundCertificateExtraction
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (f : Student) (hf : UniformStudent i f)
    (hwin : StudentWins P (fun _ => 2) (fun _ => 1) f) :
    ∃ (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      (∀ x,D x=(f x 0 []).getD 0 []) ∧
      (∀ x y z,V x y z ↔
        ¬P.test x ((f x 0 []).getD 0 []) z ∧ y=(f x 1 [[z]]).getD 0 []) ∧
      (∀ x y z,z.length=P.refutationLength.eval x.length → V x y z → R x y) ∧
      (∀ x,¬R x (D x) → ∃ y z,z.length=P.refutationLength.eval x.length ∧ V x y z) := TwoRoundCertificateExtraction.certificates i R P f hf hwin
end
