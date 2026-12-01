-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.parallel_two_round_batch_consolidation_certificates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T22:13:06.439659+00:00
-- url     : https://prove2.me/submissions/8258cd47-a035-4c75-88ef-c7bd580f03ff

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_55.hex_6f.Thm_StudentTeacher976_Adaptivity_parallel_two_round_certificates_with_uniform_reconstruction
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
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
namespace StudentTeacher976.Adaptivity.ParallelBatchConsolidation
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
def post (u : Word) : Word :=
  [decide (triple (field u 0)=field u 0) &&
    ((field (field u 1) 0).headD false && decide (field (field u 0) 1=field (field u 1) 1))]

theorem post_poly : ComputableTidilyInPolyTime post encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have ht : ComputableTidilyInPolyTime triple encBits encBits := by
    unfold triple
    apply TupleCodec.encode_poly.comp
    fun_prop
  have hh : ComputableTidilyInPolyTime (fun w : Word => w.headD false) encBits encBool := by fun_prop
  unfold post
  exact (((ht.comp h0).decide_eq' h0).bool_and'
    ((hh.comp (h0.comp h1)).bool_and' ((h1.comp h0).decide_eq' (h1.comp h1)))).bitsCons
      (ComputableTidilyInPolyTime.const [])

def mergedPredicate (V : Word → Word → Word → Prop) (E : Word → List Word)
    (M : Word → Word) (x y z : Word) : Prop :=
  V x (tup (E (tup [x,z]))) z ∧ y=M (tup [x,tup (E (tup [x,z]))])

private theorem triple_mem (V : Word → Word → Word → Prop) (x y z : Word) :
    (∃ a b c,tup [x,y,z]=tup [a,b,c] ∧ V a b c) ↔ V x y z := by
  constructor
  · rintro ⟨a,b,c,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,z,rfl,h⟩

theorem efficient (i : ℕ) (V : Word → Word → Word → Prop)
    (hV : {s | ∃ x Y z,s=tup [x,Y,z] ∧ V x Y z}∈Delta i)
    (E : Word → List Word) (hE : InFP i (fun s => tup (E s)))
    (M : Word → Word) (hM : InFP i M) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ mergedPredicate V E M x y z}∈Delta i := by
  obtain ⟨C,hC,hCs⟩ := (delta_decision_iff_uniform_boolean_function i _).mp hV
  let a := fun s : Word => tup [field s 0,field s 2]
  have ha : ComputableTidilyInPolyTime a encBits encBits := by
    have h0 := field_poly 0
    have h2 := field_poly 2
    apply TupleCodec.encode_poly.comp
    fun_prop
  let B := fun s => tup (E (a s))
  have hB : InFP i B := uniform_oracle_function_composition i a _ (pure_inFP i _ ha) hE
  let U := fun s => tup [s,B s]
  have hU : InFP i U := uniform_oracle_input_retention i B hB
  let ca := fun u : Word => tup [field (field u 0) 0,field u 1,field (field u 0) 2]
  have hca : ComputableTidilyInPolyTime ca encBits encBits := by
    have h0 := field_poly 0
    have h1 := field_poly 1
    have h2 := field_poly 2
    apply TupleCodec.encode_poly.comp
    fun_prop
  let ma := fun u : Word => tup [field (field u 0) 0,field u 1]
  have hma : ComputableTidilyInPolyTime ma encBits encBits := by
    have h0 := field_poly 0
    have h1 := field_poly 1
    apply TupleCodec.encode_poly.comp
    fun_prop
  let C' := fun s => C (ca (U s))
  let M' := fun s => M (ma (U s))
  have hC' : InFP i C' := uniform_oracle_function_composition i _ C
    (uniform_oracle_function_composition i U ca hU (pure_inFP i _ hca)) hC
  have hM' : InFP i M' := uniform_oracle_function_composition i _ M
    (uniform_oracle_function_composition i U ma hU (pure_inFP i _ hma)) hM
  let bits := fun s => tup [C' s,M' s]
  have hbits : InFP i bits := uniform_oracle_function_pairing i C' M' hC' hM'
  let G := fun s => post (tup [s,bits s])
  have hG : InFP i G := uniform_oracle_function_composition i _ post
    (uniform_oracle_input_retention i bits hbits) (pure_inFP i _ post_poly)
  have hC'e (x y z : Word) :
      C' (tup [x,y,z])=C (tup [x,tup (E (tup [x,z])),z]) := by
    simp [C',ca,U,B,a,field,TupleCodec.decode_tup]
  have hM'e (x y z : Word) :
      M' (tup [x,y,z])=M (tup [x,tup (E (tup [x,z]))]) := by
    simp [M',ma,U,B,a,field,TupleCodec.decode_tup]
  have hGe (x y z : Word) :
      (G (tup [x,y,z])).headD false=true ↔ mergedPredicate V E M x y z := by
    have htest : (C (tup [x,tup (E (tup [x,z])),z])).headD false=true ↔
        V x (tup (E (tup [x,z]))) z := by
      rw [←hCs]
      exact triple_mem V x (tup (E (tup [x,z]))) z
    simp only [G,bits,hC'e,hM'e,post,triple,field,TupleCodec.decode_tup,
      List.getD_cons_zero,List.getD_cons_succ,List.headD_cons,Bool.and_eq_true_iff,
      decide_eq_true_eq,true_and,mergedPredicate]
    exact and_congr htest Iff.rfl
  have hcanon (s : Word) (h : (G s).headD false=true) : triple s=s := by
    simp only [G,bits,post,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ,
      List.headD_cons,Bool.and_eq_true_iff,decide_eq_true_eq] at h
    exact h.1
  apply (delta_decision_iff_uniform_boolean_function i _).mpr
  refine ⟨G,hG,?_⟩
  intro s
  constructor
  · rintro ⟨x,y,z,rfl,h⟩
    exact (hGe x y z).mpr h
  · intro h
    have hc := hcanon s h
    refine ⟨field s 0,field s 1,field s 2,hc.symm,?_⟩
    apply (hGe _ _ _).mp
    change (G (triple s)).headD false=true
    rwa [hc]

theorem certificates (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f)
    (M : Word → Word) (hM : InFP i M)
    (hmerge : ∀ (x : Word) (B : List Word),B.length=resource q x.length →
      (∃ j,j<resource q x.length ∧ R x (B.getD j [])) → R x (M (tup [x,tup B]))) :
    ∃ (c : Polynomial ℕ) (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      (∀ x,D x=M (tup [x,tup (f x 0 [])])) ∧
      (∀ x y z,V x y z → R x y) ∧
      (∀ x,¬R x (D x) → ∃ y z,z.length=c.eval x.length ∧ V x y z) := by
  classical
  obtain ⟨c,b,D,E,V,hD,hE,hV,hinit,hrec,hbound,hsound,hcomp⟩ :=
    parallel_two_round_certificates_with_uniform_reconstruction i R P q hq f hf hcount hwin
  let D' := fun x => M (tup [x,D x])
  have hD' : InFP i D' := uniform_oracle_function_composition i _ M
    (uniform_oracle_input_retention i D hD) hM
  refine ⟨c,D',mergedPredicate V E M,hD',efficient i V hV E hE M hM,?_,?_,?_⟩
  · intro x
    simp only [D',hinit]
  · intro x y z h
    obtain ⟨hlen,hvalid⟩ := hsound x (E (tup [x,z])) z h.1
    rw [h.2]
    exact hmerge x _ hlen hvalid
  · intro x hbad
    have hfirst : (f x 0 []).length=resource q x.length :=
      hcount x 0 [] (by omega) (by simp [HistoryShape])
    have hbadall : ∀ j,j<resource q x.length → ¬R x ((f x 0 []).getD j []) := by
      intro j hj hr
      apply hbad
      have hm := hmerge x (f x 0 []) hfirst ⟨j,hj,hr⟩
      simpa only [D',hinit] using hm
    obtain ⟨B,z,hz,hcert⟩ := hcomp x hbadall
    have he := hrec x (tup B) z hcert
    refine ⟨M (tup [x,tup (E (tup [x,z]))]),z,hz,?_,rfl⟩
    rwa [←he]
end StudentTeacher976.Adaptivity.ParallelBatchConsolidation
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) (P : RefutablePresentation i R)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : Student) (hf : UniformStudent i f)
    (hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
      HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H →
      (f x t H).length=resource q x.length)
    (hwin : StudentWins P (fun _ => 2) q f)
    (M : Word → Word) (hM : InFP i M)
    (hmerge : ∀ (x : Word) (B : List Word),B.length=resource q x.length →
      (∃ j,j<resource q x.length ∧ R x (B.getD j [])) → R x (M (tup [x,tup B]))) :
    ∃ (c : Polynomial ℕ) (D : Word → Word) (V : Word → Word → Word → Prop),
      InFP i D ∧ {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
      (∀ x,D x=M (tup [x,tup (f x 0 [])])) ∧
      (∀ x y z,V x y z → R x y) ∧
      (∀ x,¬R x (D x) → ∃ y z,z.length=c.eval x.length ∧ V x y z) := ParallelBatchConsolidation.certificates i R P q hq f hf hcount hwin M hM hmerge
end
