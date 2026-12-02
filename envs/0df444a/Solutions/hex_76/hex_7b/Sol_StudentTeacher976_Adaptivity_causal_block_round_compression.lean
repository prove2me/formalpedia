-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.causal_block_round_compression
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T11:10:40.86416+00:00
-- url     : https://prove2.me/submissions/bc19a8e9-7516-4822-bbdf-6e19c4f20d03

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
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
namespace StudentTeacher976.Adaptivity.UnaryDivision
open Turing.MultiTapeTM

 def step (d : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
   if s.2+1=d then (s.1+1,0) else (s.1,s.2+1)

 theorem step_poly : ComputableTidilyInPolyTime (fun p : ℕ × (ℕ × ℕ) => step p.1 p.2)
     (encPair encUnary (encPair encUnary encUnary)) (encPair encUnary encUnary) := by
   unfold step
   apply ComputableTidilyInPolyTime.ite_decide <;> fun_prop

 def Inv (d n : ℕ) (s : ℕ × ℕ) : Prop :=
   d*s.1+s.2=n ∧ (d=0 ∨ s.2<d) ∧ s.1≤n ∧ s.2≤n ∧ (d=0 → s.1=0)

 theorem preserve (d n : ℕ) (s : ℕ × ℕ) (h : Inv d n s) : Inv d (n+1) (step d s) := by
   rcases s with ⟨q,r⟩
   unfold Inv at *
   dsimp only at h
   unfold step
   split
   · rename_i he
     dsimp only
     refine ⟨by nlinarith [h.1], by omega, by omega, by omega, by omega⟩
   · rename_i he
     dsimp only
     refine ⟨by omega, by omega, by omega, by omega, h.2.2.2.2⟩

 theorem invariant (d n : ℕ) : Inv d n ((step d)^[n] (0,0)) := by
   induction n with
   | zero => simp [Inv] <;> omega
   | succ n ih => rw [Function.iterate_succ_apply']; exact preserve d n _ ih

 theorem correct (d n : ℕ) : (step d)^[n] (0,0) = (n/d,n%d) := by
   have h := invariant d n
   unfold Inv at h
   by_cases hd : d=0
   · subst d
     apply Prod.ext <;> simp only [Nat.div_zero, Nat.mod_zero]
     · exact h.2.2.2.2 rfl
     · omega
   · have hrem : ((step d)^[n] (0,0)).2 < d := by omega
     have hdiv : n/d = ((step d)^[n] (0,0)).1 := Nat.div_eq_of_lt_le (by nlinarith [h.1]) (by nlinarith [h.1])
     have he := Nat.div_add_mod n d
     apply Prod.ext
     · exact hdiv.symm
     · rw [hdiv] at he
       omega

 theorem fold_ticks {α : Type} (f : α → α) (n : ℕ) (a : α) :
     (List.replicate n ()).foldl (fun s _ => f s) a = f^[n] a := by
   induction n generalizing a with
   | zero => rfl
   | succ n ih => rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]

 theorem divmod_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => (p.1/p.2,p.1%p.2))
     (encPair encUnary encUnary) (encPair encUnary encUnary) := by
   have hpar := ComputableTidilyInPolyTime.snd encUnary encUnary
   have hlist : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => List.replicate p.1 ())
       (encPair encUnary encUnary) (encList encUnit) :=
     ComputableTidilyInPolyTime.replicate (ComputableTidilyInPolyTime.fst encUnary encUnary)
       (ComputableTidilyInPolyTime.const ())
   have hinit : ComputableTidilyInPolyTime (fun _ : ℕ × ℕ => ((0,0) : ℕ × ℕ))
       (encPair encUnary encUnary) (encPair encUnary encUnary) := ComputableTidilyInPolyTime.const _
   have hstep := step_poly.comp
     (ComputableTidilyInPolyTime.fst (encPair encUnary (encPair encUnary encUnary)) encUnit)
   have hbound : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => 3*p.1+1)
       (encPair encUnary encUnary) encUnary := by fun_prop
   have hfold := ComputableTidilyInPolyTime.foldlWith (encA := encUnit) (step := fun d s (_ : Unit) => step d s) hpar hlist hinit hstep hbound.polyBounded
   have hf : ComputableTidilyInPolyTime
       (fun p : ℕ × ℕ => (List.replicate p.1 ()).foldl (fun s _ => step p.2 s) (0,0))
       (encPair encUnary encUnary) (encPair encUnary encUnary) := by
     apply hfold
     intro p i hi
     simp only [List.length_replicate] at hi
     rw [List.take_replicate, Nat.min_eq_left hi, fold_ticks]
     have h := invariant p.2 i
     unfold Inv at h
     simp only [length_encPair, encUnary_apply, List.length_replicate]
     omega
   apply hf.of_enc_eq
   intro p
   rw [fold_ticks, correct]

 theorem div_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1/p.2)
     (encPair encUnary encUnary) encUnary := divmod_poly.fst'
 theorem mod_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => p.1%p.2)
     (encPair encUnary encUnary) encUnary := divmod_poly.snd'

end StudentTeacher976.Adaptivity.UnaryDivision
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RoundBlockData
open QAdvFew.PoQOracle Turing.MultiTapeTM

/-- Expand each compressed reply batch into L successive batches of q replies. -/
def expand (L q t : ℕ) (H : List (List Word)) : List (List Word) :=
  (List.range t).map fun a => (List.range q).map fun j =>
    ((H.getD (a/L) []).getD ((a%L)*q+j) [])

theorem expand_length (L q t : ℕ) (H : List (List Word)) : (expand L q t H).length=t := by
  simp [expand]

theorem expand_get (L q t : ℕ) (H : List (List Word)) (a j : ℕ) (ha : a<t) (hj : j<q) :
    ((expand L q t H).getD a []).getD j []=(H.getD (a/L) []).getD ((a%L)*q+j) [] := by
  have he : (expand L q t H).getD a []=(List.range q).map fun j =>
      (H.getD (a/L) []).getD ((a%L)*q+j) [] := by
    rw [List.getD_eq_getElem _ _ (by simpa [expand_length] using ha)]
    simp only [expand,List.getElem_map,List.getElem_range]
  rw [he,List.getD_eq_getElem _ _ (by simpa using hj)]
  simp only [List.getElem_map,List.getElem_range]

theorem expand_take (L q t u : ℕ) (H : List (List Word)) (hu : u≤t) :
    (expand L q t H).take u=expand L q u H := by
  simp only [expand,←List.map_take,List.take_range,Nat.min_eq_left hu]

theorem getD_take (H : List (List Word)) (t a : ℕ) (ha : a<t) (hH : a<H.length) :
    (H.take t).getD a []=H.getD a [] := by
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_take];omega),List.getD_eq_getElem _ _ hH]
  simp

theorem expand_prefix (L q t b : ℕ) (H : List (List Word))
    (hL : 0<L) (ht : t≤b*L) (hb : b≤H.length) :
    expand L q t (H.take b)=expand L q t H := by
  unfold expand
  apply List.map_congr_left
  intro a ha
  have hat : a<t := List.mem_range.mp ha
  have hadiv : a/L<b := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
  rw [getD_take H b (a/L) hadiv (hadiv.trans_le hb)]

theorem expand_shape (L q b t w : ℕ) (H : List (List Word))
    (hL : 0<L) (hH : HistoryShape b (L*q) w H) (ht : t≤b*L) :
    HistoryShape t q w (expand L q t H) := by
  refine ⟨expand_length L q t H,?_⟩
  intro B hB
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hB
  refine ⟨by simp,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  have hat := List.mem_range.mp ha
  have hjq := List.mem_range.mp hj
  have hadiv : a/L<b := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
  have hmod : a%L<L := Nat.mod_lt a hL
  have hidx : (a%L)*q+j<L*q := by nlinarith
  have hrowmem : H.getD (a/L) []∈H := by
    rw [List.getD_eq_getElem _ _ (by rw [hH.1];exact hadiv)]
    exact List.getElem_mem _
  have hrow := hH.2 _ hrowmem
  have hin : (H.getD (a/L) []).getD ((a%L)*q+j) []∈H.getD (a/L) [] := by
    rw [List.getD_eq_getElem (H.getD (a/L) []) [] (by rwa [hrow.1])]
    exact List.getElem_mem _
  exact hrow.2 _ hin

theorem expand_poly : ComputableTidilyInPolyTime
    (fun p : ℕ×(ℕ×(ℕ×List (List Word))) => expand p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encBits)))))
    (encList (encList encBits)) := by
  let encP := encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encBits))))
  have hlist : ComputableTidilyInPolyTime
      (fun p : ℕ×(ℕ×(ℕ×List (List Word))) => List.range p.2.2.1) encP (encList encUnary) := by fun_prop
  unfold expand
  apply ComputableTidilyInPolyTime.mapWithInput hlist
  apply ComputableTidilyInPolyTime.mapWithInput
  · exact ComputableTidilyInPolyTime.range.comp (by fun_prop)
  · have hpair : ComputableTidilyInPolyTime
        (fun p : ((ℕ×(ℕ×(ℕ×List (List Word))))×ℕ)×ℕ => (p.1.2,p.1.1.1))
        (encPair (encPair encP encUnary) encUnary) (encPair encUnary encUnary) := by fun_prop
    have hdiv : ComputableTidilyInPolyTime
        (fun p : ((ℕ×(ℕ×(ℕ×List (List Word))))×ℕ)×ℕ => p.1.2/p.1.1.1)
        (encPair (encPair encP encUnary) encUnary) encUnary := UnaryDivision.div_poly.comp hpair
    have hmod : ComputableTidilyInPolyTime
        (fun p : ((ℕ×(ℕ×(ℕ×List (List Word))))×ℕ)×ℕ => p.1.2%p.1.1.1)
        (encPair (encPair encP encUnary) encUnary) encUnary := UnaryDivision.mod_poly.comp hpair
    have hH : ComputableTidilyInPolyTime
        (fun p : ((ℕ×(ℕ×(ℕ×List (List Word))))×ℕ)×ℕ => p.1.1.2.2.2)
        (encPair (encPair encP encUnary) encUnary) (encList (encList encBits)) := by fun_prop
    have hrow : ComputableTidilyInPolyTime
        (fun p : ((ℕ×(ℕ×(ℕ×List (List Word))))×ℕ)×ℕ => p.1.1.2.2.2.getD (p.1.2/p.1.1.1) [])
        (encPair (encPair encP encUnary) encUnary) (encList encBits) :=
      (ComputableTidilyInPolyTime.listGetD (encA := encList encBits)
        (encL := encList (encList encBits)) ([] : List Word)).comp (hH.prod hdiv)
    have hq : ComputableTidilyInPolyTime
        (fun p : ((ℕ×(ℕ×(ℕ×List (List Word))))×ℕ)×ℕ => p.1.1.2.1)
        (encPair (encPair encP encUnary) encUnary) encUnary := by fun_prop
    have hj : ComputableTidilyInPolyTime
        (fun p : ((ℕ×(ℕ×(ℕ×List (List Word))))×ℕ)×ℕ => p.2)
        (encPair (encPair encP encUnary) encUnary) encUnary := by fun_prop
    have hidx := ComputableTidilyInPolyTime.unary_add.comp
      ((ComputableTidilyInPolyTime.unary_mul.comp (hmod.prod hq)).prod hj)
    exact (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) ([] : Word)).comp
      (hrow.prod hidx)

def zeroBatch (q w : ℕ) : List Word := List.replicate q (List.replicate w false)
def fake (L q t u w : ℕ) (H : List (List Word)) : List (List Word) :=
  expand L q (t*L) H ++ List.replicate u (zeroBatch q w)

theorem take_shape (b q w t : ℕ) (H : List (List Word))
    (hH : HistoryShape b q w H) (ht : t≤b) : HistoryShape t q w (H.take t) := by
  refine ⟨by simp [List.length_take,hH.1,Nat.min_eq_left ht],?_⟩
  exact fun B hB => hH.2 B (List.mem_of_mem_take hB)

theorem fake_shape (L q t u w : ℕ) (H : List (List Word))
    (hL : 0<L) (hH : HistoryShape t (L*q) w H) :
    HistoryShape (t*L+u) q w (fake L q t u w H) := by
  have he := expand_shape L q t (t*L) w H hL hH le_rfl
  refine ⟨by simp [fake,expand_length],?_⟩
  intro B hB
  rcases List.mem_append.mp hB with hleft | hright
  · exact he.2 B hleft
  · have hh : B=zeroBatch q w := (List.mem_replicate.mp hright).2
    subst B
    refine ⟨by simp [zeroBatch],?_⟩
    intro z hz
    have hz' : z=List.replicate w false := (List.mem_replicate.mp hz).2
    rw [hz',List.length_replicate]

theorem fake_take (L q t u w : ℕ) (H : List (List Word)) :
    (fake L q t u w H).take (t*L)=expand L q (t*L) H := by
  have he := List.take_left (l₁ := expand L q (t*L) H) (l₂ := List.replicate u (zeroBatch q w))
  simpa only [fake,expand_length] using he
end StudentTeacher976.Adaptivity.RoundBlockData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RoundBlockGame
open QAdvFew.PoQOracle
open RoundBlockData

def student (c : Polynomial ℕ) (b L q : ℕ→ℕ) (f : Student) : Student := fun x t H =>
  if t<resource b x.length then
    (List.range (resource L x.length*resource q x.length)).map fun v =>
      (f x (t*resource L x.length+v/resource q x.length)
        (fake (resource L x.length) (resource q x.length) t (v/resource q x.length)
          (c.eval x.length) H)).getD (v%resource q x.length) []
  else []

theorem shape {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (hwidth : P.refutationLength=c) (b L q : ℕ→ℕ)
    (hL : ∀ n,0<resource L n) (hQ : ∀ n,0<resource q n)
    (f : Student) (hs : StudentShape P (fun n => b n*L n) q f) :
    StudentShape P b (fun n => L n*q n) (student c b L q f) := by
  obtain ⟨d,hd⟩ := hs.1
  refine ⟨⟨d,?_⟩,?_⟩
  · intro x t H ht hH
    have hH' : HistoryShape t (resource L x.length*resource q x.length) (c.eval x.length) H := by
      simpa only [hwidth,resource] using hH
    dsimp only [student]
    rw [if_pos ht]
    refine ⟨by simp [resource],?_⟩
    intro y hy
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
    have hv' : v<resource L x.length*resource q x.length := List.mem_range.mp hv
    have hu : v/resource q x.length<resource L x.length := (Nat.div_lt_iff_lt_mul (hQ x.length)).mpr hv'
    have ha : t*resource L x.length+v/resource q x.length<resource b x.length*resource L x.length := by nlinarith
    have hfake := fake_shape (resource L x.length) (resource q x.length) t (v/resource q x.length)
      (c.eval x.length) H (hL x.length) hH'
    have hbf := hd x (t*resource L x.length+v/resource q x.length) _
      (by simpa only [resource] using ha) (by simpa only [hwidth] using hfake)
    apply hbf.2
    rw [List.getD_eq_getElem _ _ (by rw [hbf.1];exact Nat.mod_lt v (hQ x.length))]
    exact List.getElem_mem _
  · intro x t H ht
    simp only [student,if_neg (Nat.not_lt.mpr ht)]

theorem wins {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R)
    (c : Polynomial ℕ) (hwidth : P.refutationLength=c) (b L q : ℕ→ℕ)
    (hL : ∀ n,0<resource L n) (hQ : ∀ n,0<resource q n)
    (f : Student) (hw : StudentWins P (fun n => b n*L n) q f)
    (hlag : ∀ x a H K,a<resource b x.length*resource L x.length →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) K →
      H.take (a/resource L x.length*resource L x.length)=K.take (a/resource L x.length*resource L x.length) →
      f x a H=f x a K) :
    StudentWins P b (fun n => L n*q n) (student c b L q f) := by
  intro x H hH
  let B := resource b x.length
  let l := resource L x.length
  let Q := resource q x.length
  have hl : 0<l := hL x.length
  have hq : 0<Q := hQ x.length
  have hHc : HistoryShape B (l*Q) (c.eval x.length) H := by
    simpa only [hwidth,resource,B,l,Q] using hH
  let K := expand l Q (B*l) H
  have hK : HistoryShape (B*l) Q (c.eval x.length) K :=
    expand_shape l Q B (B*l) (c.eval x.length) H hl hHc le_rfl
  obtain ⟨a,ha,j,hj,hpass⟩ := hw x K (by simpa only [hwidth,resource,B,l,Q] using hK)
  have ha' : a<B*l := ha
  have hj' : j<Q := hj
  let T := a/l
  let U := a%l
  let V := U*Q+j
  have hT : T<B := (Nat.div_lt_iff_lt_mul hl).mpr ha'
  have hU : U<l := Nat.mod_lt a hl
  have haeq : T*l+U=a := by
    have hh := Nat.mod_add_div a l
    dsimp only [T,U]
    nlinarith
  have hV : V<l*Q := by dsimp only [V];nlinarith
  have hVdiv : V/Q=U := Nat.div_eq_of_lt_le (by dsimp only [V];nlinarith) (by dsimp only [V];nlinarith)
  have hVmod : V%Q=j := by
    have hh := Nat.mod_add_div V Q
    rw [hVdiv] at hh
    dsimp only [V] at hh ⊢
    nlinarith
  have hpartial := take_shape B (l*Q) (c.eval x.length) T H hHc hT.le
  have hfake : HistoryShape a Q (c.eval x.length)
      (fake l Q T U (c.eval x.length) (H.take T)) := by
    simpa only [haeq] using fake_shape l Q T U (c.eval x.length) (H.take T) hl hpartial
  have hprefix := take_shape (B*l) Q (c.eval x.length) a K hK ha'.le
  have hbase : (K.take a).take (T*l)=
      (fake l Q T U (c.eval x.length) (H.take T)).take (T*l) := by
    rw [List.take_take,Nat.min_eq_left (by omega : T*l≤a),fake_take]
    change (expand l Q (B*l) H).take (T*l)=expand l Q (T*l) (H.take T)
    rw [expand_take l Q (B*l) (T*l) H (by nlinarith)]
    exact (expand_prefix l Q (T*l) T H hl le_rfl (by rw [hHc.1];exact hT.le)).symm
  have hsame := hlag x a (K.take a) (fake l Q T U (c.eval x.length) (H.take T)) ha'
    (by simpa only [hwidth] using hprefix) (by simpa only [hwidth] using hfake) hbase
  have hstudent : (student c b L q f x T (H.take T)).getD V []=
      (f x a (fake l Q T U (c.eval x.length) (H.take T))).getD j [] := by
    change (if T<B then (List.range (l*Q)).map (fun v =>
      (f x (T*l+v/Q) (fake l Q T (v/Q) (c.eval x.length) (H.take T))).getD (v%Q) []) else []).getD V []=_
    rw [if_pos hT,List.getD_eq_getElem _ _ (by simpa using hV),List.getElem_map,List.getElem_range]
    rw [hVdiv,hVmod,haeq]
  have hreply : ((K.getD a []).getD j [])=(H.getD T []).getD V [] :=
    expand_get l Q (B*l) H a j ha' hj'
  refine ⟨T,hT,V,by simpa only [resource,l,Q] using hV,?_⟩
  rw [hstudent]
  rw [hsame,hreply] at hpass
  exact hpass
end StudentTeacher976.Adaptivity.RoundBlockGame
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
namespace StudentTeacher976.Adaptivity.RoundBlockUniformData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

abbrev Args := ℕ×(ℕ×(ℕ×(ℕ×(ℕ×List (List Word)))))
def encArgs : Args ↪ List Bool := encPair encUnary (encPair encUnary (encPair encUnary
  (encPair encUnary (encPair encUnary (encList (encList encBits))))))

theorem fake_poly : ComputableTidilyInPolyTime
    (fun a : Args => RoundBlockData.fake a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2.1 a.2.2.2.2.2)
    encArgs (encList (encList encBits)) := by
  have harg : ComputableTidilyInPolyTime
      (fun a : Args => (a.1,(a.2.1,(a.2.2.1*a.1,a.2.2.2.2.2))))
      encArgs (encPair encUnary (encPair encUnary (encPair encUnary (encList (encList encBits))))) := by
    unfold encArgs
    fun_prop
  have he := RoundBlockData.expand_poly.comp harg
  have hw : ComputableTidilyInPolyTime (fun a : Args => a.2.2.2.2.1) encArgs encUnary := by
    unfold encArgs
    fun_prop
  have hz : ComputableTidilyInPolyTime (fun a : Args => List.replicate a.2.2.2.2.1 false) encArgs encBits := by
    apply (bits_encList_polyTime encBool).2.tidy.comp
    exact ComputableTidilyInPolyTime.replicate hw (ComputableTidilyInPolyTime.const false)
  have hq : ComputableTidilyInPolyTime (fun a : Args => a.2.1) encArgs encUnary := by unfold encArgs;fun_prop
  have hu : ComputableTidilyInPolyTime (fun a : Args => a.2.2.2.1) encArgs encUnary := by unfold encArgs;fun_prop
  have hb := ComputableTidilyInPolyTime.replicate hq hz
  have ht := ComputableTidilyInPolyTime.replicate hu hb
  unfold RoundBlockData.fake RoundBlockData.zeroBatch
  exact ComputableTidilyInPolyTime.listAppend' he ht

def time (s : Word) : ℕ := (field s 1).length-1
def factor (r : ℕ→ℕ) (s : Word) : ℕ := resource r (field s 0).length
def past (s : Word) : List (List Word) := (TupleCodec.decodeTuple (field s 2)).map TupleCodec.decodeTuple

theorem time_poly : ComputableTidilyInPolyTime time encBits encUnary := by
  have h1 := field_poly 1
  unfold time
  fun_prop

theorem factor_poly (r : ℕ→ℕ) (hr : PolyTimeLength r) :
    ComputableTidilyInPolyTime (factor r) encBits encUnary :=
  (resource_function_pure r hr).comp (field_poly 0)

theorem past_poly : ComputableTidilyInPolyTime past encBits (encList (encList encBits)) :=
  TupleCodec.decoder_poly.tidy.map.comp (TupleCodec.decoder_poly.tidy.comp (field_poly 2))

def sourceArgument (c : Polynomial ℕ) (L q : ℕ→ℕ) (s : Word) (v : ℕ) : Word :=
  tup [field s 0,List.replicate (time s*factor L s+v/factor q s+1) true,
    tup ((RoundBlockData.fake (factor L s) (factor q s) (time s) (v/factor q s)
      (c.eval (field s 0).length) (past s)).map tup)]
def record (c : Polynomial ℕ) (L q : ℕ→ℕ) (s : Word) (v : ℕ) : Word :=
  tup [sourceArgument c L q s v,List.replicate (v%factor q s) true]
def calls (c : Polynomial ℕ) (L q : ℕ→ℕ) (s : Word) : Word :=
  tup ((List.range (factor L s*factor q s)).map (record c L q s))
def post (s : Word) : Word :=
  (TupleCodec.decodeTuple (field s 1)).getD ((field (field s 0) 1).length) []
def gate (b : ℕ→ℕ) (s : Word) : Word := [decide (time s<factor b s)]

theorem post_poly : ComputableTidilyInPolyTime post encBits encBits := by
  have hd := TupleCodec.decoder_poly.tidy.comp (field_poly 1)
  have hi := ComputableTidilyInPolyTime.length_bits.comp ((field_poly 1).comp (field_poly 0))
  exact (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp (hd.prod hi)

theorem gate_poly (b : ℕ→ℕ) (hb : PolyTimeLength b) : ComputableTidilyInPolyTime (gate b) encBits encBits := by
  have ht := time_poly
  have hf := factor_poly b hb
  unfold gate
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem sourceArgument_poly (c : Polynomial ℕ) (L q : ℕ→ℕ)
    (hL : PolyTimeLength L) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (fun p : Word×ℕ => sourceArgument c L q p.1 p.2)
      (encPair encBits encUnary) encBits := by
  have hs := ComputableTidilyInPolyTime.fst encBits encUnary
  have hv := ComputableTidilyInPolyTime.snd encBits encUnary
  have hx := (field_poly 0).comp hs
  have ht := time_poly.comp hs
  have hl := (factor_poly L hL).comp hs
  have hq' := (factor_poly q hq).comp hs
  have hu : ComputableTidilyInPolyTime (fun p : Word×ℕ => p.2/factor q p.1)
      (encPair encBits encUnary) encUnary := UnaryDivision.div_poly.comp (hv.prod hq')
  have hw := (ComputableTidilyInPolyTime.unary_eval c).comp (ComputableTidilyInPolyTime.length_bits.comp hx)
  have hpast := past_poly.comp hs
  have hargs : ComputableTidilyInPolyTime (fun p : Word×ℕ =>
      (factor L p.1,(factor q p.1,(time p.1,(p.2/factor q p.1,(c.eval (field p.1 0).length,past p.1))))))
      (encPair encBits encUnary) encArgs := by
    unfold encArgs
    fun_prop
  have hfake := fake_poly.comp hargs
  have hhist := TupleCodec.encode_poly.comp (TupleCodec.encode_poly.map.comp hfake)
  have hn : ComputableTidilyInPolyTime (fun p : Word×ℕ => time p.1*factor L p.1+p.2/factor q p.1+1)
      (encPair encBits encUnary) encUnary := by fun_prop
  have hcode : ComputableTidilyInPolyTime
      (fun p : Word×ℕ => List.replicate (time p.1*factor L p.1+p.2/factor q p.1+1) true)
      (encPair encBits encUnary) encBits := by
    simpa only [Function.comp_def,encUnary_apply] using (ComputableTidilyInPolyTime.encode encUnary).comp hn
  unfold sourceArgument
  exact TupleCodec.encode_poly.comp (hx.cons' (hcode.cons' (hhist.cons' (ComputableTidilyInPolyTime.const []))))

theorem record_poly (c : Polynomial ℕ) (L q : ℕ→ℕ)
    (hL : PolyTimeLength L) (hq : PolyTimeLength q) :
    ComputableTidilyInPolyTime (fun p : Word×ℕ => record c L q p.1 p.2)
      (encPair encBits encUnary) encBits := by
  have ha := sourceArgument_poly c L q hL hq
  have hj : ComputableTidilyInPolyTime (fun p : Word×ℕ => p.2%factor q p.1)
      (encPair encBits encUnary) encUnary := UnaryDivision.mod_poly.comp
    ((ComputableTidilyInPolyTime.snd encBits encUnary).prod ((factor_poly q hq).comp
      (ComputableTidilyInPolyTime.fst encBits encUnary)))
  have hcode : ComputableTidilyInPolyTime (fun p : Word×ℕ => List.replicate (p.2%factor q p.1) true)
      (encPair encBits encUnary) encBits := by
    simpa only [Function.comp_def,encUnary_apply] using (ComputableTidilyInPolyTime.encode encUnary).comp hj
  unfold record
  exact TupleCodec.encode_poly.comp (ha.cons' (hcode.cons' (ComputableTidilyInPolyTime.const [])))

theorem calls_poly (c : Polynomial ℕ) (L q : ℕ→ℕ)
    (hL : PolyTimeLength L) (hq : PolyTimeLength q) : ComputableTidilyInPolyTime (calls c L q) encBits encBits := by
  have hr := ComputableTidilyInPolyTime.range.comp
    (ComputableTidilyInPolyTime.unary_mul.comp ((factor_poly L hL).prod (factor_poly q hq)))
  unfold calls
  exact TupleCodec.encode_poly.comp (ComputableTidilyInPolyTime.mapWithInput hr (record_poly c L q hL hq))

theorem time_encoded (x : Word) (t : ℕ) (H : List (List Word)) :
    time (tup [x,List.replicate (t+1) true,tup (H.map tup)])=t := by
  simp [time,field,TupleCodec.decode_tup]

theorem factor_encoded (r : ℕ→ℕ) (x : Word) (t : ℕ) (H : List (List Word)) :
    factor r (tup [x,List.replicate (t+1) true,tup (H.map tup)])=resource r x.length := by
  simp [factor,field,TupleCodec.decode_tup]

theorem past_encoded (x : Word) (t : ℕ) (H : List (List Word)) :
    past (tup [x,List.replicate (t+1) true,tup (H.map tup)])=H := by
  simp [past,field,TupleCodec.decode_tup,List.map_map,Function.comp_def]

theorem sourceArgument_encoded (c : Polynomial ℕ) (L q : ℕ→ℕ)
    (x : Word) (t v : ℕ) (H : List (List Word)) :
    sourceArgument c L q (tup [x,List.replicate (t+1) true,tup (H.map tup)]) v=
      tup [x,List.replicate (t*resource L x.length+v/resource q x.length+1) true,
        tup ((RoundBlockData.fake (resource L x.length) (resource q x.length) t (v/resource q x.length)
          (c.eval x.length) H).map tup)] := by
  simp only [sourceArgument,time_encoded,factor_encoded,past_encoded,field,TupleCodec.decode_tup,List.getD_cons_zero]

theorem post_encoded (a : Word) (v : ℕ) (C : List Word) :
    post (tup [tup [a,List.replicate v true],tup C])=C.getD v [] := by
  simp [post,field,TupleCodec.decode_tup]
end StudentTeacher976.Adaptivity.RoundBlockUniformData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RoundBlockUniform
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open RoundBlockUniformData

theorem uniform (i : ℕ) (c : Polynomial ℕ) (b L q : ℕ→ℕ)
    (hb : PolyTimeLength b) (hL : PolyTimeLength L) (hq : PolyTimeLength q)
    (f : Student) (hf : UniformStudent i f) :
    UniformStudent i (RoundBlockGame.student c b L q f) := by
  obtain ⟨U,hU,hUs⟩ := hf
  let V := fun s => post (tup [s,U (field s 0)])
  have hcall : InFP i (fun s => U (field s 0)) := uniform_oracle_function_composition i _ U
    (pure_inFP i _ (field_poly 0)) hU
  have hV : InFP i V := uniform_oracle_function_composition i _ post
    (uniform_oracle_input_retention i _ hcall) (pure_inFP i _ post_poly)
  obtain ⟨M,hM,hMs⟩ := uniform_oracle_batch_map i V hV
  let C := fun s => M (calls c L q s)
  have hC : InFP i C := uniform_oracle_function_composition i (calls c L q) M
    (pure_inFP i _ (calls_poly c L q hL hq)) hM
  let F := fun s => if (gate b s).headD false then C s else []
  have hF : InFP i F := uniform_oracle_function_conditional i (gate b) C (fun _ => [])
    (pure_inFP i _ (gate_poly b hb)) hC (pure_inFP i _ (ComputableTidilyInPolyTime.const []))
  have hVs (x : Word) (t v : ℕ) (H : List (List Word)) :
      V (record c L q (tup [x,List.replicate (t+1) true,tup (H.map tup)]) v)=
        (f x (t*resource L x.length+v/resource q x.length)
          (RoundBlockData.fake (resource L x.length) (resource q x.length) t (v/resource q x.length)
            (c.eval x.length) H)).getD (v%resource q x.length) [] := by
    let s := tup [x,List.replicate (t+1) true,tup (H.map tup)]
    have hfirst : field (record c L q s v) 0=sourceArgument c L q s v := by
      simp only [record,field,TupleCodec.decode_tup,List.getD_cons_zero]
    have harg := sourceArgument_encoded c L q x t v H
    have hUc : U (sourceArgument c L q s v)=
        tup (f x (t*resource L x.length+v/resource q x.length)
          (RoundBlockData.fake (resource L x.length) (resource q x.length) t (v/resource q x.length)
            (c.eval x.length) H)) := by
      change U (sourceArgument c L q (tup [x,List.replicate (t+1) true,tup (H.map tup)]) v)=_
      rw [harg]
      exact hUs x _ _
    change post (tup [record c L q s v,U (field (record c L q s v) 0)])=_
    rw [hfirst,hUc]
    simpa only [record,s,factor_encoded] using post_encoded (sourceArgument c L q s v)
      (v%resource q x.length) (f x (t*resource L x.length+v/resource q x.length)
        (RoundBlockData.fake (resource L x.length) (resource q x.length) t (v/resource q x.length)
          (c.eval x.length) H))
  have hcalc (x : Word) (t : ℕ) (H : List (List Word)) :
      C (tup [x,List.replicate (t+1) true,tup (H.map tup)])=
        tup ((List.range (resource L x.length*resource q x.length)).map fun v =>
          (f x (t*resource L x.length+v/resource q x.length)
            (RoundBlockData.fake (resource L x.length) (resource q x.length) t (v/resource q x.length)
              (c.eval x.length) H)).getD (v%resource q x.length) []) := by
    change M (calls c L q (tup [x,List.replicate (t+1) true,tup (H.map tup)]))=_
    simp only [calls,hMs,List.map_map,factor_encoded]
    congr 1
    apply List.map_congr_left
    intro v hv
    exact hVs x t v H
  refine ⟨F,hF,?_⟩
  intro x t H
  have hg : (gate b (tup [x,List.replicate (t+1) true,tup (H.map tup)])).headD false=
      decide (t<resource b x.length) := by
    simp only [gate,time_encoded,factor_encoded,List.headD_cons]
  change (if (gate b (tup [x,List.replicate (t+1) true,tup (H.map tup)])).headD false then
    C (tup [x,List.replicate (t+1) true,tup (H.map tup)]) else [])=_
  rw [hg]
  by_cases ht : t<resource b x.length
  · simpa only [RoundBlockGame.student,ht,decide_true,↓reduceIte] using hcalc x t H
  · simp only [RoundBlockGame.student,ht,decide_false,Bool.false_eq_true,↓reduceIte,tup,List.flatMap_nil]
end StudentTeacher976.Adaptivity.RoundBlockUniform
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.RoundBlockCompression

theorem compress (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (b L q : ℕ→ℕ) (hb : PolyTimeLength b) (hL : PolyTimeLength L) (hq : PolyTimeLength q)
    (hLpos : ∀ n,0<resource L n) (hqpos : ∀ n,0<resource q n)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P (fun n => b n*L n) q f)
    (hwin : StudentWins P (fun n => b n*L n) q f)
    (hlag : ∀ x a H K,a<resource b x.length*resource L x.length →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) K →
      H.take (a/resource L x.length*resource L x.length)=K.take (a/resource L x.length*resource L x.length) →
      f x a H=f x a K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P b (fun n => L n*q n) g ∧
      StudentWins P b (fun n => L n*q n) g := by
  exact ⟨RoundBlockGame.student P.refutationLength b L q f,
    RoundBlockUniform.uniform i P.refutationLength b L q hb hL hq f hf,
    RoundBlockGame.shape P P.refutationLength rfl b L q hLpos hqpos f hshape,
    RoundBlockGame.wins P P.refutationLength rfl b L q hLpos hqpos f hwin hlag⟩
end StudentTeacher976.Adaptivity.RoundBlockCompression
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) {R : SearchRelation} (P : RefutablePresentation i R)
    (b L q : ℕ→ℕ) (hb : PolyTimeLength b) (hL : PolyTimeLength L) (hq : PolyTimeLength q)
    (hLpos : ∀ n,0<resource L n) (hqpos : ∀ n,0<resource q n)
    (f : Student) (hf : UniformStudent i f) (hshape : StudentShape P (fun n => b n*L n) q f)
    (hwin : StudentWins P (fun n => b n*L n) q f)
    (hlag : ∀ x a H K,a<resource b x.length*resource L x.length →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) H →
      HistoryShape a (resource q x.length) (P.refutationLength.eval x.length) K →
      H.take (a/resource L x.length*resource L x.length)=K.take (a/resource L x.length*resource L x.length) →
      f x a H=f x a K) :
    ∃ g : Student,UniformStudent i g ∧ StudentShape P b (fun n => L n*q n) g ∧
      StudentWins P b (fun n => L n*q n) g := RoundBlockCompression.compress i P b L q hb hL hq hLpos hqpos f hf hshape hwin hlag
end
