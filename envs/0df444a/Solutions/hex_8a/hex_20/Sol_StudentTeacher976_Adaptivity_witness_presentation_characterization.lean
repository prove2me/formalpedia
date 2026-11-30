-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.witness_presentation_characterization
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:08:14.102405+00:00
-- url     : https://prove2.me/submissions/2876881f-4117-47d3-bc14-94777dd312fb

import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_e4.hex_b7.Thm_StudentTeacher976_Adaptivity_clocked_oracle_pure_simulation
import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation

set_option autoImplicit false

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
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem native_boolean_pure (M : OTM) (p : Polynomial ℕ) :
     ComputableTidilyInPolyTime (fun x : Word => (M.result (fun _ => false) x (p.eval x.length)).getD false) encBits encBool :=
   (clocked_oracle_pure_simulation (fun _ => false) (ComputableTidilyInPolyTime.const false) M p).1
end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

/-- One quantified block, using the same polarity convention as AltLen. -/
def Q (b : Bool) (α : Type) (P : α → Prop) : Prop :=
  if b then ∃ x,P x else ∀ x,P x

theorem q_surjective (b : Bool) {α β : Type} (f : α → β) (hf : Function.Surjective f)
    (P : β → Prop) : Q b α (fun x => P (f x)) ↔ Q b β P := by
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun h y => let ⟨x,hx⟩ := hf y; hx ▸ h x,fun h x => h (f x)⟩
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · exact fun ⟨x,hx⟩ => ⟨f x,hx⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hf y
      exact ⟨x,hy⟩

theorem q_forall_product (b : Bool) {J : Type} (X : J → Type)
    (hne : ∀ j,Nonempty (X j)) (P : ∀ j,X j → Prop) :
    (∀ j,Q b (X j) (P j)) ↔ Q b (∀ j,X j) (fun f => ∀ j,P j (f j)) := by
  classical
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    constructor
    · exact fun h f j => h j (f j)
    · intro h j x
      let f : ∀ k,X k := fun k => if hk : k=j then hk.symm ▸ x else Classical.choice (hne k)
      simpa [f] using h f j
  | true =>
    simp only [Q,↓reduceIte]
    constructor
    · intro h
      choose f hf using h
      exact ⟨f,hf⟩
    · exact fun ⟨f,hf⟩ j => ⟨f j,hf j⟩

abbrev ExactWord (n : ℕ) := {w : Word // w.length=n}

def defaultWord (n : ℕ) : ExactWord n := ⟨List.replicate n false,by simp⟩

def pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (v : ∀ j,ExactWord (a j)) : Word :=
  (List.ofFn (fun j => (v j).val ++ List.replicate (B-a j) false)).flatten

theorem padded_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((v j).val ++ List.replicate (B-a j) false).length=B := by
  simp only [List.length_append,List.length_replicate,(v j).property]
  have hj := hab j
  omega

theorem pack_length {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) : (pack a B v).length=N*B := by
  simp only [pack,List.length_flatten,List.map_ofFn]
  change (List.ofFn (fun j : Fin N => ((v j).val ++ List.replicate (B-a j) false).length)).sum=N*B
  simp_rw [padded_length a B hab v]
  simp

private theorem chunk_flatten (X : List Word) (B j : ℕ) (hj : j<X.length)
    (hlen : ∀ w∈X,w.length=B) :
    (X.flatten.drop (j*B)).take B=X.getD j [] := by
  induction X generalizing j with
  | nil => simp at hj
  | cons a X ih =>
    have ha := hlen a List.mem_cons_self
    cases j with
    | zero => simpa [ha] using (show ((a++X.flatten).take a.length)=a by simp)
    | succ j =>
      have hh := ih j (by simpa using hj) (fun w hw => hlen w (List.mem_cons_of_mem a hw))
      have he : a.drop (j*B+B)=[] := List.drop_eq_nil_iff.mpr (by omega)
      simpa [Nat.succ_mul,List.drop_append,ha,Nat.add_sub_cancel,he] using hh

theorem project_pack {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (v : ∀ j,ExactWord (a j)) (j : Fin N) :
    ((pack a B v).drop (j.val*B)).take (a j)=(v j).val := by
  have hh := chunk_flatten
    (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)) B j.val
    (by simpa using j.isLt) (by
      intro w hw
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hw
      exact padded_length a B hab v k)
  have hd : (List.ofFn (fun k => (v k).val ++ List.replicate (B-a k) false)).getD j.val []=
      (v j).val ++ List.replicate (B-a j) false := by
    rw [List.getD_eq_getElem _ _ (by simpa using j.isLt)]
    simp
  rw [hd] at hh
  have ht := congrArg (List.take (a j)) hh
  simp only [List.take_take,Nat.min_eq_left (hab j)] at ht
  simpa only [pack,← (v j).property,List.take_left] using ht

def project {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (w : ExactWord (N*B)) (j : Fin N) : ExactWord (a j) :=
  ⟨(w.val.drop (j.val*B)).take (a j),by
    have hh : (j.val+1)*B≤N*B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt j.isLt)
    simp only [List.length_take,List.length_drop,w.property]
    apply Nat.min_eq_left
    have hj := hab j
    have hh' : j.val*B+B≤N*B := by simpa [Nat.add_mul] using hh
    omega⟩

theorem project_surjective {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B) :
    Function.Surjective (project a B hab) := by
  intro v
  refine ⟨⟨pack a B v,pack_length a B hab v⟩,?_⟩
  funext j
  apply Subtype.ext
  exact project_pack a B hab v j

theorem word_quantifier_product {N : ℕ} (a : Fin N → ℕ) (B : ℕ) (hab : ∀ j,a j≤B)
    (b : Bool) (P : ∀ j,ExactWord (a j) → Prop) :
    (∀ j,Q b (ExactWord (a j)) (P j)) ↔
      Q b (ExactWord (N*B)) (fun w => ∀ j,P j (project a B hab w j)) := by
  exact (q_forall_product b _ (fun j => ⟨defaultWord (a j)⟩) P).trans
    (q_surjective b (project a B hab) (project_surjective a B hab) (fun v => ∀ j,P j (v j))).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

 theorem q_congr (b : Bool) {α : Type} (P P' : α → Prop) (h : ∀ x,P x↔P' x) :
     Q b α P ↔ Q b α P' := by
   cases b <;> simp only [Q,Bool.false_eq_true,↓reduceIte]
   · exact forall_congr' h
   · exact exists_congr h

 theorem altLen_cons_Q (n : ℕ) (ns : List ℕ) (b : Bool) (P : List Word → Prop) :
     AvgPHETH.AltLen (n::ns) b P ↔
       Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ws => P (w.val::ws))) := by
   cases b with
   | false =>
     simp only [AvgPHETH.AltLen,Q,Bool.false_eq_true,↓reduceIte,Bool.not_false]
     exact ⟨fun h w => h w.val w.property,fun h w hw => h ⟨w,hw⟩⟩
   | true =>
     simp only [AvgPHETH.AltLen,Q,↓reduceIte,Bool.not_true]
     exact ⟨fun ⟨w,hw,h⟩ => ⟨⟨w,hw⟩,h⟩,fun ⟨w,h⟩ => ⟨w.val,w.property,h⟩⟩

def projectMoves (bs : List ℕ) (ys : List Word) (j : ℕ) : List Word :=
  List.zipWith (fun B w => (w.drop (j*B)).take B) bs ys

theorem altLen_forall_fin (N : ℕ) (bs : List ℕ) (b : Bool) (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen bs b (V j)) ↔
      AvgPHETH.AltLen (bs.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (projectMoves bs ys j.val)) := by
  induction bs generalizing b V with
  | nil => simp [AvgPHETH.AltLen,projectMoves]
  | cons B bs ih =>
    let a : Fin N → ℕ := fun _ => B
    have hab : ∀ j,a j≤B := fun _ => le_rfl
    calc
      (∀ j,AvgPHETH.AltLen (B::bs) b (V j)) ↔
          ∀ j,Q b (ExactWord B)
            (fun w => AvgPHETH.AltLen bs (!b) (fun xs => V j (w.val::xs))) :=
        forall_congr' (fun j => altLen_cons_Q B bs b (V j))
      _ ↔ Q b (ExactWord (N*B)) (fun w => ∀ j,
          AvgPHETH.AltLen bs (!b) (fun xs => V j ((project a B hab w j).val::xs))) :=
        word_quantifier_product a B hab b _
      _ ↔ Q b (ExactWord (N*B)) (fun w =>
          AvgPHETH.AltLen (bs.map (fun B => N*B)) (!b)
            (fun xs => ∀ j,V j ((project a B hab w j).val::projectMoves bs xs j.val))) :=
        q_congr b _ _ (fun w => ih (!b) (fun j xs => V j ((project a B hab w j).val::xs)))
      _ ↔ AvgPHETH.AltLen ((B::bs).map (fun B => N*B)) b
          (fun ys => ∀ j,V j (projectMoves (B::bs) ys j.val)) := by
        simpa only [List.map_cons,projectMoves,List.zipWith_cons_cons,project,a] using
          (altLen_cons_Q (N*B) (bs.map (fun B => N*B)) b
            (fun ys => ∀ j,V j (projectMoves (B::bs) ys j.val))).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem q_and (b : Bool) {α : Type} (hne : Nonempty α) (P : Prop) (R : α → Prop) :
    Q b α (fun x => P∧R x) ↔ P∧Q b α R := by
  classical
  cases b with
  | false =>
    simp only [Q,Bool.false_eq_true,↓reduceIte]
    exact ⟨fun h => ⟨(h (Classical.choice hne)).1,fun x => (h x).2⟩,
      fun ⟨hP,hR⟩ x => ⟨hP,hR x⟩⟩
  | true =>
    simp only [Q,↓reduceIte]
    exact ⟨fun ⟨x,hP,hR⟩ => ⟨hP,x,hR⟩,fun ⟨hP,x,hR⟩ => ⟨x,hP,hR⟩⟩

theorem altLen_and (ls : List ℕ) (b : Bool) (P : Prop) (V : List Word → Prop) :
    AvgPHETH.AltLen ls b (fun ys => P∧V ys) ↔ P∧AvgPHETH.AltLen ls b V := by
  induction ls generalizing b V with
  | nil => rfl
  | cons n ns ih =>
    calc
      AvgPHETH.AltLen (n::ns) b (fun ys => P∧V ys) ↔
          Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ys => P∧V (w.val::ys))) :=
        altLen_cons_Q n ns b _
      _ ↔ Q b (ExactWord n) (fun w => P∧AvgPHETH.AltLen ns (!b) (fun ys => V (w.val::ys))) :=
        q_congr b _ _ (fun w => ih (!b) (fun ys => V (w.val::ys)))
      _ ↔ P∧Q b (ExactWord n) (fun w => AvgPHETH.AltLen ns (!b) (fun ys => V (w.val::ys))) :=
        q_and b ⟨defaultWord n⟩ P _
      _ ↔ P∧AvgPHETH.AltLen (n::ns) b V := and_congr Iff.rfl (altLen_cons_Q n ns b V).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity
private theorem extend_word (n m : ℕ) (hnm : n ≤ m) (u : Word) (hu : u.length = n) :
    ∃ w : Word, w.length = m ∧ w.take n = u := by
  refine ⟨u ++ List.replicate (m - n) false, ?_, ?_⟩
  · simp [hu]; omega
  · rw [← hu, List.take_left]

 theorem altLen_trim {short long : List ℕ} (hrel : List.Forall₂ (· ≤ ·) short long)
    (start : Bool) (P : List Word → Prop) :
    AvgPHETH.AltLen long start
        (fun ys => P (List.zipWith (fun n w => w.take n) short ys)) ↔
      AvgPHETH.AltLen short start P := by
  induction hrel generalizing start P with
  | nil => rfl
  | @cons n m ns ms hnm htail ih =>
    cases start with
    | true =>
      change (∃ w : Word, w.length = m ∧ AvgPHETH.AltLen ms false
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∃ u : Word, u.length = n ∧ AvgPHETH.AltLen ns false (fun ys => P (u :: ys))
      constructor
      · rintro ⟨w, hw, hrec⟩
        refine ⟨w.take n, by simp [hw, Nat.min_eq_left hnm], ?_⟩
        exact (ih false (fun ys => P (w.take n :: ys))).mp hrec
      · rintro ⟨u, hu, hrec⟩
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        refine ⟨w, hw, ?_⟩
        rw [ht]
        exact (ih false (fun ys => P (u :: ys))).mpr hrec
    | false =>
      change (∀ w : Word, w.length = m → AvgPHETH.AltLen ms true
        (fun ys => P (w.take n :: List.zipWith (fun n w => w.take n) ns ys))) ↔
        ∀ u : Word, u.length = n → AvgPHETH.AltLen ns true (fun ys => P (u :: ys))
      constructor
      · intro h u hu
        obtain ⟨w, hw, ht⟩ := extend_word n m hnm u hu
        have hrec := h w hw
        rw [ht] at hrec
        exact (ih true (fun ys => P (u :: ys))).mp hrec
      · intro h w hw
        have hrec := h (w.take n) (by simp [hw, Nat.min_eq_left hnm])
        exact (ih true (fun ys => P (w.take n :: ys))).mpr hrec


end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem altLen_forall_fin_padded (N : ℕ) (short : Fin N → List ℕ) (long : List ℕ)
    (hrel : ∀ j,List.Forall₂ (·≤·) (short j) long) (b : Bool)
    (V : Fin N → List Word → Prop) :
    (∀ j,AvgPHETH.AltLen (short j) b (V j)) ↔
      AvgPHETH.AltLen (long.map (fun B => N*B)) b
        (fun ys => ∀ j,V j (List.zipWith (fun n w => w.take n) (short j)
          (projectMoves long ys j.val))) := by
  exact (forall_congr' (fun j => (altLen_trim (hrel j) b (V j)).symm)).trans
    (altLen_forall_fin N long b (fun j ws =>
      V j (List.zipWith (fun n w => w.take n) (short j) ws)))

theorem q_pair (b : Bool) {α β : Type} (P : α → β → Prop) :
    Q b α (fun x => Q b β (P x)) ↔ Q b (α×β) (fun p => P p.1 p.2) := by
  cases b <;> simp [Q]

def splitWord (A B : ℕ) (w : ExactWord (A+B)) : ExactWord A × ExactWord B :=
  (⟨w.val.take A,by simp [List.length_take,w.property]⟩,
   ⟨w.val.drop A,by simp [List.length_drop,w.property]⟩)

theorem splitWord_surjective (A B : ℕ) : Function.Surjective (splitWord A B) := by
  rintro ⟨u,v⟩
  refine ⟨⟨u.val++v.val,by simp [u.property,v.property]⟩,?_⟩
  apply Prod.ext <;> apply Subtype.ext
  · simp [splitWord,← u.property,List.take_left]
  · simp [splitWord,← u.property,List.drop_left]

theorem q_merge_words (b : Bool) (A B : ℕ) (P : ExactWord A → ExactWord B → Prop) :
    Q b (ExactWord A) (fun u => Q b (ExactWord B) (P u)) ↔
      Q b (ExactWord (A+B)) (fun w => P (splitWord A B w).1 (splitWord A B w).2) := by
  exact (q_pair b P).trans (q_surjective b (splitWord A B) (splitWord_surjective A B)
    (fun p => P p.1 p.2)).symm

theorem altLen_merge_first_block (b : Bool) (A B : ℕ) (bs : List ℕ)
    (P : ExactWord A → List Word → Prop) :
    Q b (ExactWord A) (fun u => AvgPHETH.AltLen (B::bs) b (P u)) ↔
      Q b (ExactWord (A+B)) (fun w => AvgPHETH.AltLen bs (!b)
        (fun ys => P (splitWord A B w).1 ((splitWord A B w).2.val::ys))) := by
  exact (q_congr b _ _ (fun u => altLen_cons_Q B bs b (P u))).trans
    (q_merge_words b A B (fun u v => AvgPHETH.AltLen bs (!b) (fun ys => P u (v.val::ys))))

end StudentTeacher976.Adaptivity.QuantifierProduct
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
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle
namespace OracleAnswerTrace
 def sourcePredicate (V : OTM) (clock : Polynomial ℕ) (q : Word) (ys : List Word) : Prop :=
   V.result (fun _ => false) (tup (q::ys)) (clock.eval (tup (q::ys)).length)=some true
end OracleAnswerTrace
 theorem delta_subset_sigma_succ (i : ℕ) : Delta i⊆Sigma (i+1) := by
   rintro L ⟨O,M,p,hO,htotal,hL⟩
   have h := clocked_oracle_language_in_next_level i O hO M p
   have he : L={x : Word | M.result O x (p.eval x.length)=some true} := Set.ext hL
   rwa [he]
end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SigmaBoundedExists
open QAdvFew.PoQOracle Turing.MultiTapeTM QuantifierProduct OracleAnswerTrace
open AdviceTeacherData (field field_poly)
noncomputable section

def pairSize (b : Polynomial ℕ) : Polynomial ℕ := 2*Polynomial.X+2*b+4

def polynomials (b p0 : Polynomial ℕ) (ps : List (Polynomial ℕ)) : List (Polynomial ℕ) :=
  (b+p0.comp (pairSize b))::ps.map (fun p => p.comp (pairSize b))

def matrix (b : Polynomial ℕ) (V : OTM) (clock : Polynomial ℕ) (x : Word) (ys : List Word) : Prop :=
  sourcePredicate V clock (tup [x,(ys.headD []).take (b.eval x.length)])
    ((ys.headD []).drop (b.eval x.length)::ys.tail)

def argument (b : Polynomial ℕ) (s : Word) : Word :=
  let x := field s 0
  let w := field s 1
  tup (tup [x,w.take (b.eval x.length)]::w.drop (b.eval x.length)::(TupleCodec.decodeTuple s).drop 2)

theorem argument_poly (b : Polynomial ℕ) :
    ComputableTidilyInPolyTime (argument b) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hb := ComputableTidilyInPolyTime.unary_eval b
  have hd := TupleCodec.decoder_poly.tidy
  have hp : ComputableTidilyInPolyTime
      (fun s : Word => tup [field s 0,(field s 1).take (b.eval (field s 0).length)]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  unfold argument
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem argument_encoded (b : Polynomial ℕ) (x : Word) (ys : List Word) :
    argument b (tup (x::ys))=
      tup (tup [x,(ys.headD []).take (b.eval x.length)]::(ys.headD []).drop (b.eval x.length)::ys.tail) := by
  cases ys <;> simp [argument,field,TupleCodec.decode_tup]

theorem pair_length (b : Polynomial ℕ) (x y : Word) (hy : y.length=b.eval x.length) :
    (tup [x,y]).length=(pairSize b).eval x.length := by
  rw [AdviceEncoding.tup_pair_length,hy]
  simp [pairSize]

theorem exists_iff_normal_form (L : Language) (V : OTM) (clock p0 : Polynomial ℕ)
    (ps : List (Polynomial ℕ))
    (hrep : ∀ s : Word,s∈L ↔ AvgPHETH.AltLen ((p0::ps).map (fun p => p.eval s.length)) true
      (sourcePredicate V clock s))
    (b : Polynomial ℕ) (x : Word) :
    (∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L) ↔
      AvgPHETH.AltLen ((polynomials b p0 ps).map (fun p => p.eval x.length)) true
        (matrix b V clock x) := by
  let A := b.eval x.length
  let D := (pairSize b).eval x.length
  let B := p0.eval D
  let bs := ps.map (fun p => p.eval D)
  let P : ExactWord A → List Word → Prop := fun y => sourcePredicate V clock (tup [x,y.val])
  have hp : (polynomials b p0 ps).map (fun p => p.eval x.length)=(A+B)::bs := by
    simp [polynomials,A,B,bs,D,List.map_map,Polynomial.eval_comp]
  rw [hp]
  have hold (y : ExactWord A) : tup [x,y.val]∈L ↔ AvgPHETH.AltLen (B::bs) true (P y) := by
    have hy := pair_length b x y.val y.property
    simpa only [hy,List.map_cons,P,B,bs,D] using hrep (tup [x,y.val])
  have hfirst : (∃ y : Word,y.length=A ∧ tup [x,y]∈L) ↔
      QuantifierProduct.Q true (ExactWord A) (fun y => AvgPHETH.AltLen (B::bs) true (P y)) := by
    constructor
    · rintro ⟨y,hy,hL⟩
      exact ⟨⟨y,hy⟩,(hold ⟨y,hy⟩).mp hL⟩
    · rintro ⟨y,hy⟩
      exact ⟨y.val,y.property,(hold y).mpr hy⟩
  have hm := altLen_merge_first_block true A B bs P
  have hlast : QuantifierProduct.Q true (ExactWord (A+B))
      (fun w => AvgPHETH.AltLen bs false
        (fun ys => P (splitWord A B w).1 ((splitWord A B w).2.val::ys))) ↔
      AvgPHETH.AltLen ((A+B)::bs) true (matrix b V clock x) := by
    simpa only [P,splitWord,matrix,List.headD_cons,List.tail_cons,Bool.not_true,A] using
      (altLen_cons_Q (A+B) bs true (matrix b V clock x)).symm
  exact hfirst.trans (hm.trans hlast)

end
end StudentTeacher976.Adaptivity.SigmaBoundedExists
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

 theorem pure_existential_sigma_one (F : Word → Word) (hF : ComputableTidilyInPolyTime F encBits encBits)
     (p : Polynomial ℕ) : {x | ∃ z : Word,z.length=p.eval x.length ∧ (F (tup [x,z])).headD false=true} ∈ Sigma 1 := by
   obtain ⟨M,b,hM⟩ := pure_word_machine F hF (fun _ => false)
   refine ⟨M,b,[p],rfl,?_,?_⟩
   · intro s
     rw [(hM s).1]
     rfl
   · intro x
     simp only [List.map_cons,List.map_nil,AvgPHETH.AltLen,Set.mem_setOf_eq,(hM _).1,Option.some.injEq]

 def RelationLanguage (R : SearchRelation) : Language := {s | ∃ x y,s=tup [x,y] ∧ R x y}
 theorem pair_mem_relation (R : SearchRelation) (x y : Word) : tup [x,y]∈RelationLanguage R ↔ R x y := by
   constructor
   · rintro ⟨a,b,he,h⟩
     have hd := congrArg TupleCodec.decodeTuple he
     simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
     obtain ⟨rfl,rfl⟩ := hd
     exact h
   · exact fun h => ⟨x,y,rfl,h⟩

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM
open OracleAnswerTrace SigmaBoundedExists

theorem sigma_succ_bounded_exists (i : ℕ) (L : Language) (hL : L∈Sigma (i+1)) (b : Polynomial ℕ) :
    {x : Word | ∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L}∈Sigma (i+1) := by
  obtain ⟨V,clock,ps,hps,hVtotal,hrep⟩ := hL
  cases ps with
  | nil => simp at hps
  | cons p0 ps =>
    let F := fun s : Word => (V.result (fun _ => false) s (clock.eval s.length)).getD false
    have hF : ComputableTidilyInPolyTime F encBits encBool := native_boolean_pure V clock
    let cpu := fun s : Word => F (SigmaBoundedExists.argument b s)
    have hcpu : ComputableTidilyInPolyTime cpu encBits encBool := hF.comp (argument_poly b)
    have hword : ComputableTidilyInPolyTime (fun s : Word => [cpu s]) encBits encBits :=
      hcpu.bitsCons (ComputableTidilyInPolyTime.const [])
    obtain ⟨N,t,hN⟩ := pure_word_machine _ hword (fun _ => false)
    refine ⟨N,t,polynomials b p0 ps,?_,?_,?_⟩
    · simpa only [polynomials,List.length_cons,List.length_map] using hps
    · intro s
      rw [(hN s).1]
      rfl
    · intro x
      change (∃ y : Word,y.length=b.eval x.length ∧ tup [x,y]∈L) ↔
        AvgPHETH.AltLen ((polynomials b p0 ps).map (fun p => p.eval x.length)) true
          (fun ys => N.result (fun _ => false) (tup (x::ys)) (t.eval (tup (x::ys)).length)=some true)
      have he : (fun ys : List Word =>
          N.result (fun _ => false) (tup (x::ys)) (t.eval (tup (x::ys)).length)=some true)=
            SigmaBoundedExists.matrix b V clock x := by
        funext ys
        apply propext
        rw [(hN (tup (x::ys))).1]
        simp only [List.headD_cons,Option.some.injEq]
        change F (SigmaBoundedExists.argument b (tup (x::ys)))=true ↔ _
        rw [argument_encoded]
        exact getD_true_iff _
      rw [he]
      exact exists_iff_normal_form L V clock p0 ps hrep b x

theorem witness_presentation_mem_sigma (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    L∈Sigma (i+1) := by
  have hg := delta_subset_sigma_succ i W.efficient
  have he := sigma_succ_bounded_exists i _ hg W.length
  have hgraph : {x : Word | ∃ y : Word,y.length=W.length.eval x.length ∧
      tup [x,y]∈{s | ∃ a b : Word,s=tup [a,b] ∧ W.test a b}}=L := by
    ext x
    change (∃ y : Word,y.length=W.length.eval x.length ∧ tup [x,y]∈RelationLanguage W.test) ↔ x∈L
    simp only [pair_mem_relation]
    exact (W.represents x).symm
  rwa [hgraph] at he

theorem witness_presentation_iff_sigma (i : ℕ) (L : Language) :
    Nonempty (WitnessPresentation i L) ↔ L∈Sigma (i+1) :=
  ⟨fun ⟨W⟩ => witness_presentation_mem_sigma i L W,sigma_witness_presentation i L⟩

end StudentTeacher976.Adaptivity
end

section
open StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : StudentTeacher976.Adaptivity.Language) :
    Nonempty (WitnessPresentation i L) ↔ L∈StudentTeacher976.Adaptivity.Sigma (i+1) :=
  witness_presentation_iff_sigma i L
end
