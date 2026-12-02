-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.winning_iff_all_honest_causal_teachers_solve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:43:56.857598+00:00
-- url     : https://prove2.me/submissions/333e0f06-6c5e-4e5c-942f-860acadcc6b7

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ef.hex_e0.Thm_StudentTeacher976_Adaptivity_finite_honest_causal_teacher_extension

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalCharacterization

abbrev Teacher := Word → ℕ → List (List Word) → List Word

def run (teacher : Teacher) (x : Word) : ℕ → List (List Word)
  | 0 => []
  | t+1 => let H := run teacher x t; H ++ [teacher x t H]

theorem run_length (teacher : Teacher) (x : Word) (t : ℕ) :
    (run teacher x t).length=t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run,List.length_append,List.length_cons,List.length_nil,ih]

theorem run_take (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s≤t) :
    (run teacher x t).take s=run teacher x s := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    subst s
    rfl
  | succ t ih =>
    by_cases hs : s=t+1
    · subst s
      exact List.take_of_length_le (by rw [run_length])
    · rw [run,List.take_append_of_le_length (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_get (teacher : Teacher) (x : Word) (s t : ℕ) (hst : s<t) :
    (run teacher x t).getD s []=teacher x s (run teacher x s) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hs : s=t
    · subst s
      rw [run,List.getD_append_right _ _ _ _ (by rw [run_length])]
      simp only [run_length,Nat.sub_self,List.getD_cons_zero]
    · rw [run,List.getD_append _ _ _ _ (by rw [run_length];omega)]
      exact ih (by omega)

theorem run_eq_rec (teacher : Teacher) (x : Word) :
    run teacher x=Nat.rec [] (fun t past => past ++ [teacher x t past]) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simpa only [run,ih]

theorem run_shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (q : ℕ→ℕ) (teacher : Teacher)
    (hlegal : ∀ x t H,(teacher x t H).length=resource q x.length ∧
      ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length)
    (x : Word) (t : ℕ) :
    HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (run teacher x t) := by
  induction t with
  | zero => exact ⟨rfl,by simp [run]⟩
  | succ t ih =>
    refine ⟨run_length teacher x _,?_⟩
    intro B hB
    rcases List.mem_append.mp hB with hp | hn
    · exact ih.2 B hp
    · have he : B=teacher x t (run teacher x t) := by simpa only [List.mem_singleton] using hn
      rw [he]
      exact hlegal x t _

end StudentTeacher976.Adaptivity.CausalUniversalCharacterization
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
namespace StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
open QAdvFew.PoQOracle
open AdviceTeacherData (field)

def argument (x : Word) (t : ℕ) (H : List (List Word)) (C : List Word) : Word :=
  tup [x,List.replicate (t+1) true,tup (H.map tup),tup C]

theorem argument_inj (x a : Word) (t u : ℕ) (H K : List (List Word)) (C D : List Word)
    (h : argument x t H C=argument a u K D) : x=a ∧ t=u ∧ H=K ∧ C=D := by
  have hd := congrArg TupleCodec.decodeTuple h
  simp only [argument,TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
  obtain ⟨hx,hn,hH,hC⟩ := hd
  have ht := congrArg List.length hn
  simp only [List.length_replicate] at ht
  have hh := congrArg (fun w => (TupleCodec.decodeTuple w).map TupleCodec.decodeTuple) hH
  simp only [TupleCodec.decode_tup,List.map_map,Function.comp_def,List.map_id_fun] at hh
  have hc := congrArg TupleCodec.decodeTuple hC
  simp only [TupleCodec.decode_tup] at hc
  exact ⟨hx,by omega,by simpa using hh,hc⟩

def indexed (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) : List Word :=
  (List.range (resource q x.length)).map fun j => (f x t H).getD j []

theorem indexed_length (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    (indexed f q x t H).length=resource q x.length := by simp [indexed]

theorem indexed_get (f : Student) (q : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word))
    (j : ℕ) (hj : j<resource q x.length) :
    (indexed f q x t H).getD j []=(f x t H).getD j [] := by
  rw [List.getD_eq_getElem _ _ (by simpa only [indexed_length] using hj)]
  simp only [indexed,List.getElem_map,List.getElem_range]

def tableValue (H : List (List Word)) (s : Word) : List Word :=
  H.getD ((field s 1).length-1) []

theorem tableValue_argument (H : List (List Word)) (x : Word) (t : ℕ)
    (K : List (List Word)) (C : List Word) : tableValue H (argument x t K C)=H.getD t [] := by
  simp only [tableValue,argument,field,TupleCodec.decode_tup,List.getD_cons_succ,
    List.getD_cons_zero,List.length_replicate,Nat.add_sub_cancel]
end StudentTeacher976.Adaptivity.FiniteTeacherConstraintData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalUniversalViaFiniteTeachers
open QAdvFew.PoQOracle
open CausalUniversalCharacterization FiniteTeacherConstraintData

theorem characterization {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ teacher : Word→ℕ→List (List Word)→List Word,
        (∀ x t H,(teacher x t H).length=resource q x.length ∧
          ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length) →
        (∀ x t H j,j<resource q x.length →
          P.test x ((f x t H).getD j []) ((teacher x t H).getD j []) →
          R x ((f x t H).getD j [])) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [teacher x t past])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := by
  classical
  constructor
  · intro hwin teacher hlegal hhonest x
    simp only [←run_eq_rec]
    obtain ⟨t,ht,j,hj,hpass⟩ := hwin x (run teacher x (resource r x.length))
      (run_shape P q teacher hlegal x _)
    rw [run_take teacher x t _ ht.le,run_get teacher x t _ ht] at hpass
    exact ⟨t,ht,j,hj,hhonest x t _ j hj hpass⟩
  · intro hall x H hH
    by_contra hfail
    have hbad : ∀ t,t<resource r x.length → ∀ j,j<resource q x.length →
        ¬P.test x ((f x t (H.take t)).getD j []) ((H.getD t []).getD j []) := by
      intro t ht j hj hp
      exact hfail ⟨t,ht,j,hj,hp⟩
    let A : Finset Word := (Finset.range (resource r x.length)).image
      (fun t => argument x t (H.take t) (indexed f q x t (H.take t)))
    have hA : ∀ (a : Word) (t : ℕ) (K : List (List Word)) (C : List Word),
        argument a t K C∈A →
        (tableValue H (argument a t K C)).length=C.length ∧
        (∀ z∈tableValue H (argument a t K C),z.length=P.refutationLength.eval a.length) ∧
        ∀ j,j<C.length →
          P.test a (C.getD j []) ((tableValue H (argument a t K C)).getD j []) →
          R a (C.getD j []) := by
      intro a t K C ha
      obtain ⟨u,hu,heq⟩ := Finset.mem_image.mp ha
      have hu' : u<resource r x.length := Finset.mem_range.mp hu
      obtain ⟨rfl,rfl,rfl,rfl⟩ := argument_inj x a u t (H.take u) K
        (indexed f q x u (H.take u)) C heq
      rw [tableValue_argument]
      have huH : u<H.length := by rwa [hH.1]
      have hrow : (H.getD u []).length=resource q x.length ∧
          ∀ z∈H.getD u [],z.length=P.refutationLength.eval x.length := by
        apply hH.2
        rw [List.getD_eq_getElem _ _ huH]
        exact List.getElem_mem _
      refine ⟨hrow.1.trans (indexed_length f q x u (H.take u)).symm,hrow.2,?_⟩
      intro j hj hp
      have hjq : j<resource q x.length := by rwa [indexed_length] at hj
      rw [indexed_get f q x u (H.take u) j hjq] at hp
      exact False.elim (hbad u hu' j hjq hp)
    obtain ⟨teacher,T,hT,hTs,hlegal,hhonest,hext⟩ :=
      finite_honest_causal_teacher_extension i P A (tableValue H) hA
    let actual := fun a t K => teacher a t K (indexed f q a t K)
    have halegal : ∀ a t K,(actual a t K).length=resource q a.length ∧
        ∀ z∈actual a t K,z.length=P.refutationLength.eval a.length := by
      intro a t K
      exact ⟨(hlegal a t K _).1.trans (indexed_length f q a t K),(hlegal a t K _).2⟩
    have hahonest : ∀ a t K j,j<resource q a.length →
        P.test a ((f a t K).getD j []) ((actual a t K).getD j []) →
        R a ((f a t K).getD j []) := by
      intro a t K j hj hp
      have hlen : j<(indexed f q a t K).length := by rwa [indexed_length]
      have hP : P.test a ((indexed f q a t K).getD j []) ((actual a t K).getD j []) := by
        rwa [indexed_get f q a t K j hj]
      have hR := hhonest a t K (indexed f q a t K) j hlen hP
      rwa [indexed_get f q a t K j hj] at hR
    have hforced (t : ℕ) (ht : t<resource r x.length) : actual x t (H.take t)=H.getD t [] := by
      have hm : argument x t (H.take t) (indexed f q x t (H.take t))∈A :=
        Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht,rfl⟩
      exact (hext x t (H.take t) _ hm).trans (tableValue_argument H x t (H.take t) _)
    have hrun : ∀ t,t≤resource r x.length → run actual x t=H.take t := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hlt : t<resource r x.length := by omega
        have htH : t<H.length := by rwa [hH.1]
        rw [run,ih (by omega),hforced t hlt,List.take_succ_eq_append_getElem htH,
          List.getD_eq_getElem _ _ htH]
    obtain ⟨t,ht,j,hj,hR⟩ := hall actual halegal hahonest x
    rw [←run_eq_rec,hrun t ht.le] at hR
    have htH : t<H.length := by rwa [hH.1]
    have hrow := hH.2 (H.getD t []) (by
      rw [List.getD_eq_getElem _ _ htH]
      exact List.getElem_mem _)
    have hz : ((H.getD t []).getD j []).length=P.refutationLength.eval x.length := by
      apply hrow.2
      rw [List.getD_eq_getElem (H.getD t []) [] (by rw [hrow.1];exact hj)]
      exact List.getElem_mem _
    exact hbad t ht j hj ((P.represents x _).mp hR _ hz)
end StudentTeacher976.Adaptivity.CausalUniversalViaFiniteTeachers
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (r q : ℕ→ℕ) (f : Student) :
    StudentWins P r q f ↔
      ∀ teacher : Word→ℕ→List (List Word)→List Word,
        (∀ x t H,(teacher x t H).length=resource q x.length ∧
          ∀ z∈teacher x t H,z.length=P.refutationLength.eval x.length) →
        (∀ x t H j,j<resource q x.length →
          P.test x ((f x t H).getD j []) ((teacher x t H).getD j []) →
          R x ((f x t H).getD j [])) →
        ∀ x,
          let H : ℕ→List (List Word) := Nat.rec []
            (fun t past => past ++ [teacher x t past])
          ∃ t,t<resource r x.length ∧ ∃ j,j<resource q x.length ∧
            R x ((f x t (H t)).getD j []) := CausalUniversalViaFiniteTeachers.characterization P r q f
end
