-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.two_round_refinement_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:01:42.38843+00:00
-- url     : https://prove2.me/submissions/5b1b8c3e-6a9b-4d40-afea-32bcc75e50aa

import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_14.hex_e0.Thm_StudentTeacher976_Adaptivity_parallel_two_round_strategy_yields_conditional_list_certificates
import Theorems.hex_92.hex_c7.Thm_StudentTeacher976_Adaptivity_efficient_default_certified_refinement_resources
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_4e.hex_a6.Thm_StudentTeacher976_Adaptivity_delta_uniform_guarded_preimage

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
namespace StudentTeacher976.Adaptivity.ParallelTwoRoundConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
theorem triple_poly : ComputableTidilyInPolyTime triple encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold triple
  apply TupleCodec.encode_poly.comp
  fun_prop

def argument (s : Word) : Word := tup [field s 0,tup [field s 1],field s 2]
theorem argument_poly : ComputableTidilyInPolyTime argument encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  have hs : ComputableTidilyInPolyTime (fun s : Word => tup [field s 1]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop

private theorem triple_mem (V : Word → Word → Word → Prop) (x y z : Word) :
    (∃ a b c,tup [x,y,z]=tup [a,b,c] ∧ V a b c) ↔ V x y z := by
  constructor
  · rintro ⟨a,b,c,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,z,rfl,h⟩

theorem single_efficient (i : ℕ) (V : Word → Word → Word → Prop)
    (hV : {s | ∃ x Y z,s=tup [x,Y,z] ∧ V x Y z}∈Delta i) :
    {s | ∃ x y z,s=tup [x,y,z] ∧ V x (tup [y]) z}∈Delta i := by
  have hflag : ComputableTidilyInPolyTime (fun s : Word => decide (triple s=s)) encBits encBool :=
    triple_poly.decide_eq' ComputableTidilyInPolyTime.id'
  have h := delta_uniform_guarded_preimage i _ hV argument (pure_inFP i _ argument_poly)
    (fun s => decide (triple s=s)) hflag
  have heq : {s | decide (triple s=s)=true ∧ argument s∈{u | ∃ x Y z,u=tup [x,Y,z] ∧ V x Y z}}=
      {s | ∃ x y z,s=tup [x,y,z] ∧ V x (tup [y]) z} := by
    ext s
    constructor
    · rintro ⟨hs,hm⟩
      have hc : triple s=s := of_decide_eq_true hs
      refine ⟨field s 0,field s 1,field s 2,hc.symm,?_⟩
      exact (triple_mem V _ _ _).mp hm
    · rintro ⟨x,y,z,rfl,hv⟩
      refine ⟨by simp [triple,field,TupleCodec.decode_tup],?_⟩
      change ∃ a B c,argument (tup [x,y,z])=tup [a,B,c] ∧ V a B c
      simp only [argument,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
      exact ⟨x,tup [y],z,rfl,hv⟩
  rwa [heq] at h

theorem characterization (i : ℕ) (R : SearchRelation) :
    R ∈ ST i (fun _ => 2) (fun _ => 1) ↔
      ∃ (P : RefutablePresentation i R) (c : Polynomial ℕ)
        (V : Word → Word → Word → Prop) (D : Word → Word),
        InFP i D ∧ {s | ∃ x y z,s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
        (∀ x y z,z.length=c.eval x.length → V x y z → R x y) ∧
        (∀ x,¬R x (D x) → ∃ y z,z.length=c.eval x.length ∧ V x y z) := by
  constructor
  · rintro ⟨P,f,hf,hs,hw⟩
    have hq : PolyTimeLength (fun _ => 1) := pure_inFP 0 _ (ComputableTidilyInPolyTime.const [true])
    have hcount : ∀ (x : Word) (t : ℕ) (H : List (List Word)),t<2 →
        HistoryShape t (resource (fun _ => 1) x.length) (P.refutationLength.eval x.length) H →
        (f x t H).length=resource (fun _ => 1) x.length := by
      obtain ⟨b,hb⟩ := hs.1
      intro x t H ht hH
      exact (hb x t H (by simpa only [resource] using ht) hH).1
    obtain ⟨c,D,V,hD,hV,hDs,hSound,hComplete⟩ :=
      parallel_two_round_strategy_yields_conditional_list_certificates i R P (fun _ => 1) hq f hf hcount hw
    let d := fun x => field (D x) 0
    have hd : InFP i d := uniform_oracle_function_composition i D (fun s => field s 0) hD
      (pure_inFP i _ (field_poly 0))
    have hds (x : Word) : d x=(f x 0 []).getD 0 [] := by
      dsimp only [d]
      rw [hDs]
      simp [field,TupleCodec.decode_tup]
    refine ⟨P,c,fun x y z => V x (tup [y]) z,d,hd,single_efficient i V hV,?_,?_⟩
    · intro x y z hz hv
      obtain ⟨j,hj,hR⟩ := (hSound x [y] z hv).2
      have hj0 : j=0 := by change j<1 at hj;omega
      subst j
      simpa using hR
    · intro x hnot
      have hbad : ∀ j,j<resource (fun _ => 1) x.length → ¬R x ((f x 0 []).getD j []) := by
        intro j hj
        have hj0 : j=0 := by change j<1 at hj;omega
        subst j
        rwa [←hds]
      obtain ⟨B,z,hz,hv⟩ := hComplete x hbad
      have hlen : B.length=1 := by simpa only [resource] using (hSound x B z hv).1
      obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp hlen
      exact ⟨y,z,hz,hv⟩
  · rintro ⟨P,c,V,D,hD,hV,hsound,hconditional⟩
    have hr : PolyTimeLength (fun _ => 2) := pure_inFP 0 _ (ComputableTidilyInPolyTime.const [true,true])
    have hq : PolyTimeLength (fun _ => 1) := pure_inFP 0 _ (ComputableTidilyInPolyTime.const [true])
    exact efficient_default_certified_refinement_resources P c V D hV hD hsound hconditional
      (fun _ => 2) (fun _ => 1) hr hq
      (by intro n; simp [resource]) (by intro n; simp [resource])
      ⟨0,by intro n hn; simp [resource]⟩
end StudentTeacher976.Adaptivity.ParallelTwoRoundConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (R : SearchRelation) :
    R ∈ ST i (fun _ => 2) (fun _ => 1) ↔
      ∃ (P : RefutablePresentation i R) (c : Polynomial ℕ)
        (V : Word → Word → Word → Prop) (D : Word → Word),
        InFP i D ∧ {s | ∃ x y z, s=tup [x,y,z] ∧ V x y z}∈Delta i ∧
        (∀ x y z, z.length=c.eval x.length → V x y z → R x y) ∧
        (∀ x, ¬ R x (D x) → ∃ y z, z.length=c.eval x.length ∧ V x y z) := ParallelTwoRoundConnection.characterization i R
end
