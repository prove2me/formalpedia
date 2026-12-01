-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.uniform_refutation_translation_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T00:04:50.025564+00:00
-- url     : https://prove2.me/submissions/b9530506-550a-41a5-aa1b-a9e0cfe532c0

import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_e9.hex_4a.Thm_StudentTeacher976_Adaptivity_uniform_bounded_oracle_iteration
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_35.hex_fe.Thm_StudentTeacher976_Adaptivity_uniform_causal_history_presentation_transfer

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
namespace StudentTeacher976.Adaptivity.OracleComputations
open QAdvFew.PoQOracle Turing.MultiTapeTM
theorem inFP_compose (i : ℕ) (f g : Word → Word) (hf : InFP i f) (hg : InFP i g) : InFP i (fun x => g (f x)) := uniform_oracle_function_composition i f g hf hg
theorem inFP_retain (i : ℕ) (f : Word → Word) (hf : InFP i f) : InFP i (fun x => tup [x,f x]) := uniform_oracle_input_retention i f hf
theorem inFP_post (i : ℕ) (f g : Word → Word) (hf : InFP i f) (hg : ComputableTidilyInPolyTime g encBits encBits) : InFP i (fun x => g (f x)) := inFP_compose i f g hf (pure_inFP i g hg)
end StudentTeacher976.Adaptivity.OracleComputations
end

section
namespace StudentTeacher976.Adaptivity.OracleWordMap
open QAdvFew.PoQOracle Turing.MultiTapeTM
theorem uniform (i : ℕ) (F : Word → Word) (hF : InFP i F) : InFP i (fun s => tup ((TupleCodec.decodeTuple s).map F)) := by
  obtain ⟨G,hG,hGs⟩ := uniform_oracle_batch_map i F hF
  have hp : ComputableTidilyInPolyTime (fun s : Word => tup (TupleCodec.decodeTuple s)) encBits encBits := TupleCodec.encode_poly.comp TupleCodec.decoder_poly.tidy
  have h := OracleComputations.inFP_compose i _ G (pure_inFP i _ hp) hG
  have he : (fun s : Word => G (tup (TupleCodec.decodeTuple s)))=(fun s : Word => tup ((TupleCodec.decodeTuple s).map F)) := by
    funext s
    exact hGs _
  rwa [he] at h
end StudentTeacher976.Adaptivity.OracleWordMap
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeIteration
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem inFP_iterate (i : ℕ) (f : Word → Word) (hf : InFP i f)
     (prep : Word → ℕ × Word) (hp : ComputableTidilyInPolyTime prep encBits (encPair encUnary encBits))
     (B : Polynomial ℕ) (horbit : ∀ x : Word,∀ j≤(prep x).1,(f^[j] (prep x).2).length≤B.eval x.length) :
     InFP i (fun x => f^[(prep x).1] (prep x).2) :=
   uniform_bounded_oracle_iteration i f hf prep hp B horbit
end StudentTeacher976.Adaptivity.NativeIteration
end

section
namespace StudentTeacher976.Adaptivity.NativeBatch
theorem polyEvalMono (p : Polynomial ℕ) {n m : ℕ} (h : n ≤ m) : p.eval n ≤ p.eval m := by
  simp only [Polynomial.eval_eq_sum,Polynomial.sum]
  apply Finset.sum_le_sum
  intro j hj
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h j)
end StudentTeacher976.Adaptivity.NativeBatch
end

section

end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalPresentationTranslation
open QAdvFew.PoQOracle

def batch (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (K : List (List Word)) (B : List Word) : List Word :=
  List.zipWith (ψ x) (g x K.length K) B
def advance (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (K : List (List Word)) (B : List Word) : List (List Word) := K++[batch ψ g x K B]
def history (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (H : List (List Word)) : List (List Word) := H.foldl (advance ψ g x) []
def student (ψ : Word → Word → Word → Word) (g : Student) : Student :=
  fun x t H => g x t (history ψ g x H)

theorem foldl_length (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (H K : List (List Word)) :
    (H.foldl (advance ψ g x) K).length=K.length+H.length := by
  induction H generalizing K with
  | nil => simp
  | cons B H ih => simp [List.foldl_cons,ih,advance,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
theorem history_length (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (H : List (List Word)) : (history ψ g x H).length=H.length := by
  simpa [history] using foldl_length ψ g x H []
theorem foldl_extends (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (H K : List (List Word)) : ∃ T : List (List Word),H.foldl (advance ψ g x) K=K++T := by
  induction H generalizing K with
  | nil => exact ⟨[],by simp⟩
  | cons B H ih =>
    obtain ⟨T,hT⟩ := ih (advance ψ g x K B)
    refine ⟨batch ψ g x K B::T,?_⟩
    simpa [advance,List.append_assoc] using hT
theorem history_append (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (H : List (List Word)) (B : List Word) :
    history ψ g x (H++[B])=history ψ g x H++[batch ψ g x (history ψ g x H) B] := by
  simp [history,List.foldl_append,advance]
theorem history_take (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (H : List (List Word)) (t : ℕ) (ht : t≤H.length) :
    (history ψ g x H).take t=history ψ g x (H.take t) := by
  obtain ⟨T,hT⟩ := foldl_extends ψ g x (H.drop t) (history ψ g x (H.take t))
  have he : history ψ g x H=history ψ g x (H.take t)++T := by
    calc
      history ψ g x H = history ψ g x (H.take t++H.drop t) := by rw [List.take_append_drop]
      _ = (H.drop t).foldl (advance ψ g x) (history ψ g x (H.take t)) := by
        simp only [history,List.foldl_append]
      _ = _ := hT
  rw [he]
  have hl : (history ψ g x (H.take t)).length=t := by
    rw [history_length,List.length_take,Nat.min_eq_left ht]
  simpa only [hl] using
    (show (history ψ g x (H.take t)++T).take (history ψ g x (H.take t)).length =
      history ψ g x (H.take t) by simp)
theorem take_succ (H : List (List Word)) (t : ℕ) (ht : t<H.length) :
    H.take (t+1)=H.take t++[H.getD t []] := by
  induction H generalizing t with
  | nil => simp at ht
  | cons B H ih =>
    cases t with
    | zero => simp
    | succ t =>
      have hh : t<H.length := by simpa using ht
      simpa [List.take_succ_cons] using congrArg (fun K => B::K) (ih t hh)
theorem history_getD (ψ : Word → Word → Word → Word) (g : Student) (x : Word)
    (H : List (List Word)) (t : ℕ) (ht : t<H.length) :
    (history ψ g x H).getD t []=
      batch ψ g x (history ψ g x (H.take t)) (H.getD t []) := by
  have hh := history_take ψ g x H (t+1) (by omega)
  rw [take_succ H t ht,history_append] at hh
  have he := congrArg (fun K : List (List Word) => K.getD t []) hh
  have hk : (history ψ g x (H.take t)).length=t := by
    rw [history_length,List.length_take,Nat.min_eq_left (by omega)]
  have ht' : t<(history ψ g x H).length := by simpa [history_length] using ht
  have hleft : ((history ψ g x H).take (t+1)).getD t []=(history ψ g x H).getD t [] := by
    rw [List.getD_eq_getElem _ _ (by simp [history_length]; omega),
      List.getD_eq_getElem _ _ ht']
    simp only [List.getElem_take]
  have hright : (history ψ g x (H.take t)++[batch ψ g x (history ψ g x (H.take t)) (H.getD t [])]).getD t []=
      batch ψ g x (history ψ g x (H.take t)) (H.getD t []) := by
    simpa only [hk] using
      (show (history ψ g x (H.take t)++[batch ψ g x (history ψ g x (H.take t)) (H.getD t [])]).getD
        (history ψ g x (H.take t)).length []=batch ψ g x (history ψ g x (H.take t)) (H.getD t []) by simp)
  exact hleft.symm.trans (he.trans hright)

theorem zip_width (ψ : Word → Word → Word → Word) (x : Word) (u v : ℕ)
    (hlen : ∀ y z : Word,z.length=u → (ψ x y z).length=v)
    (C B : List Word) (hB : ∀ z∈B,z.length=u) :
    ∀ z∈List.zipWith (ψ x) C B,z.length=v := by
  induction C generalizing B with
  | nil => simp
  | cons y C ih =>
    cases B with
    | nil => simp
    | cons z B =>
      intro w hw
      simp only [List.zipWith_cons_cons,List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hlen y z (hB z List.mem_cons_self)
      · exact ih B (fun a ha => hB a (List.mem_cons_of_mem z ha)) w hw
theorem zip_getD (ψ : Word → Word → Word → Word) (x : Word) (C B : List Word) (j : ℕ)
    (hC : j<C.length) (hB : j<B.length) :
    (List.zipWith (ψ x) C B).getD j []=ψ x (C.getD j []) (B.getD j []) := by
  induction C generalizing B j with
  | nil => simp at hC
  | cons y C ih =>
    cases B with
    | nil => simp at hB
    | cons z B =>
      cases j with
      | zero => rfl
      | succ j => simpa using ih B j (by simpa using hC) (by simpa using hB)

theorem foldl_shape {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (ψ : Word → Word → Word → Word)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (g : Student) (hg : StudentShape Q r q g) (x : Word) (H K : List (List Word))
    (hH : ∀ B∈H,B.length=resource q x.length ∧ ∀ z∈B,z.length=P.refutationLength.eval x.length)
    (hK : HistoryShape K.length (resource q x.length) (Q.refutationLength.eval x.length) K)
    (hbudget : K.length+H.length≤resource r x.length) :
    HistoryShape (K.length+H.length) (resource q x.length) (Q.refutationLength.eval x.length)
      (H.foldl (advance ψ g x) K) := by
  induction H generalizing K with
  | nil => simpa using hK
  | cons B H ih =>
    have hB := hH B List.mem_cons_self
    have hround : K.length<resource r x.length := by simp only [List.length_cons] at hbudget; omega
    obtain ⟨b,hgshape⟩ := hg.1
    have hC := (hgshape x K.length K hround hK).1
    have hbatch : (batch ψ g x K B).length=resource q x.length ∧
        ∀ z∈batch ψ g x K B,z.length=Q.refutationLength.eval x.length := by
      refine ⟨?_,zip_width ψ x _ _ (hlen x) _ _ hB.2⟩
      simp only [batch,List.length_zipWith,hC,hB.1,Nat.min_self]
    have hnext : HistoryShape (advance ψ g x K B).length (resource q x.length)
        (Q.refutationLength.eval x.length) (advance ψ g x K B) := by
      refine ⟨rfl,?_⟩
      intro D hD
      rcases List.mem_append.mp hD with hD | hD
      · exact hK.2 D hD
      · simpa using (List.mem_singleton.mp hD) ▸ hbatch
    have hrest := ih (advance ψ g x K B)
      (fun D hD => hH D (List.mem_cons_of_mem B hD)) hnext (by
        simp only [advance,List.length_append,List.length_singleton,List.length_cons,List.length_nil] at *
        omega)
    simpa [advance,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hrest

theorem history_shape {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (ψ : Word → Word → Word → Word)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (g : Student) (hg : StudentShape Q r q g) (x : Word) (t : ℕ) (H : List (List Word))
    (ht : t≤resource r x.length)
    (hH : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) H) :
    HistoryShape t (resource q x.length) (Q.refutationLength.eval x.length) (history ψ g x H) := by
  have hh := foldl_shape P Q r q ψ hlen g hg x H [] hH.2
    ⟨rfl,by simp⟩ (by simpa [hH.1] using ht)
  simpa [history,hH.1] using hh

theorem shape {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (ψ : Word → Word → Word → Word)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (g : Student) (hg : StudentShape Q r q g) : StudentShape P r q (student ψ g) := by
  obtain ⟨b,hb⟩ := hg.1
  refine ⟨⟨b,?_⟩,?_⟩
  · intro x t H ht hH
    exact hb x t _ ht (history_shape P Q r q ψ hlen g hg x t H (by omega) hH)
  · intro x t H ht
    exact hg.2 x t _ ht

theorem wins {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (ψ : Word → Word → Word → Word)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (htest : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      Q.test x y (ψ x y z) → P.test x y z)
    (g : Student) (hshape : StudentShape Q r q g) (hwin : StudentWins Q r q g) :
    StudentWins P r q (student ψ g) := by
  intro x H hH
  have hK := history_shape P Q r q ψ hlen g hshape x _ H le_rfl hH
  obtain ⟨t,ht,j,hj,haccept⟩ := hwin x (history ψ g x H) hK
  have htH : t<H.length := by rw [hH.1]; exact ht
  have hHp : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H.take t) :=
    ⟨by simp [hH.1,Nat.min_eq_left (by omega : t≤resource r x.length)],
      fun B hB => hH.2 B (List.mem_of_mem_take hB)⟩
  have hKp := history_shape P Q r q ψ hlen g hshape x t (H.take t) (by omega) hHp
  obtain ⟨b,hb⟩ := hshape.1
  have hC := (hb x t _ ht hKp).1
  have hBmem : H.getD t [] ∈ H := by
    rw [List.getD_eq_getElem _ _ htH]
    exact List.getElem_mem _
  have hB := hH.2 _ hBmem
  rw [history_take ψ g x H t (by omega),history_getD ψ g x H t htH] at haccept
  have he : (batch ψ g x (history ψ g x (H.take t)) (H.getD t [])).getD j []=
      ψ x ((g x t (history ψ g x (H.take t))).getD j []) ((H.getD t []).getD j []) := by
    unfold batch
    rw [history_length,hHp.1]
    exact zip_getD ψ x _ _ j (by rw [hC]; exact hj) (by rw [hB.1]; exact hj)
  rw [he] at haccept
  refine ⟨t,ht,j,hj,htest x _ _ ?_ haccept⟩
  have hjB : j<(H.getD t []).length := by rw [hB.1]; exact hj
  exact hB.2 _ (by
    rw [List.getD_eq_getElem (H.getD t []) [] hjB]
    exact List.getElem_mem _)

end StudentTeacher976.Adaptivity.CausalPresentationTranslation
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalTranslationData
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def encode (x : Word) (u : ℕ) (K H : List (List Word)) : Word :=
  tup [x,List.replicate u true,tup (K.map tup),tup (H.map tup)]
def index (s : Word) : ℕ := (field s 1).length
def converted (s : Word) : List (List Word) :=
  (TupleCodec.decodeTuple (field s 2)).map TupleCodec.decodeTuple
def original (s : Word) : List (List Word) :=
  (TupleCodec.decodeTuple (field s 3)).map TupleCodec.decodeTuple
def guessInput (s : Word) : Word :=
  tup [field s 0,List.replicate (index s+1) true,field s 2]
def reply (s : Word) : List Word := (original s).getD (index s) []
def pairArguments (s : Word) : Word :=
  let state := field s 0
  let C := TupleCodec.decodeTuple (field s 1)
  tup ((C.zip (reply state)).map (fun yz => tup [field state 0,yz.1,yz.2]))
def finish (s : Word) : Word :=
  let state := field s 0
  encode (field state 0) (index state+1)
    (converted state++[TupleCodec.decodeTuple (field s 1)]) (original state)
def step (F T : Word → Word) (s : Word) : Word :=
  finish (tup [s,T (pairArguments (tup [s,F (guessInput s)]))])
def code (ψ : Word → Word → Word → Word) (s : Word) : Word :=
  ψ (field s 0) (field s 1) (field s 2)
def mappedCode (ψ : Word → Word → Word → Word) (s : Word) : Word :=
  tup ((TupleCodec.decodeTuple s).map (code ψ))

theorem encode_poly :
    ComputableTidilyInPolyTime (fun p : Word × ℕ × List (List Word) × List (List Word) =>
      encode p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encPair encBits (encPair encUnary (encPair (encList (encList encBits)) (encList (encList encBits))))) encBits := by
  have hK := (ComputableTidilyInPolyTime.map TupleCodec.encode_poly).comp
    (encIn := encPair encBits (encPair encUnary (encPair (encList (encList encBits)) (encList (encList encBits)))))
    (g := fun p : Word × ℕ × List (List Word) × List (List Word) => p.2.2.1) (by fun_prop)
  have hH := (ComputableTidilyInPolyTime.map TupleCodec.encode_poly).comp
    (encIn := encPair encBits (encPair encUnary (encPair (encList (encList encBits)) (encList (encList encBits)))))
    (g := fun p : Word × ℕ × List (List Word) × List (List Word) => p.2.2.2) (by fun_prop)
  have hKe := TupleCodec.encode_poly.comp hK
  have hHe := TupleCodec.encode_poly.comp hH
  unfold encode
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem index_poly : ComputableTidilyInPolyTime index encBits encUnary :=
  ComputableTidilyInPolyTime.length_bits.comp (field_poly 1)
theorem converted_poly : ComputableTidilyInPolyTime converted encBits (encList (encList encBits)) :=
  (ComputableTidilyInPolyTime.map TupleCodec.decoder_poly.tidy).comp
    (TupleCodec.decoder_poly.tidy.comp (field_poly 2))
theorem original_poly : ComputableTidilyInPolyTime original encBits (encList (encList encBits)) :=
  (ComputableTidilyInPolyTime.map TupleCodec.decoder_poly.tidy).comp
    (TupleCodec.decoder_poly.tidy.comp (field_poly 3))
theorem guessInput_poly : ComputableTidilyInPolyTime guessInput encBits encBits := by
  have hx := field_poly 0
  have hi := index_poly
  have hK := field_poly 2
  unfold guessInput
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem reply_poly : ComputableTidilyInPolyTime reply encBits (encList encBits) := by
  exact (ComputableTidilyInPolyTime.listGetD (encA := encList encBits)
    (encL := encList (encList encBits)) []).comp (original_poly.prod index_poly)
theorem pairArguments_poly : ComputableTidilyInPolyTime pairArguments encBits encBits := by
  have hs := field_poly 0
  have hC := TupleCodec.decoder_poly.tidy.comp (field_poly 1)
  have hB := reply_poly.comp hs
  have hz := (ComputableTidilyInPolyTime.zip encBits encBits).comp (hC.prod hB)
  unfold pairArguments
  apply TupleCodec.encode_poly.comp
  apply ComputableTidilyInPolyTime.mapWithInput hz
  apply TupleCodec.encode_poly.comp
  have hx := ((field_poly 0).comp hs).comp
    (ComputableTidilyInPolyTime.fst encBits (encPair encBits encBits))
  fun_prop
theorem finish_poly : ComputableTidilyInPolyTime finish encBits encBits := by
  have hs := field_poly 0
  have hx := (field_poly 0).comp hs
  have hi := index_poly.comp hs
  have hK := converted_poly.comp hs
  have hH := original_poly.comp hs
  have hB := TupleCodec.decoder_poly.tidy.comp (field_poly 1)
  unfold finish
  apply encode_poly.comp (g := fun s : Word =>
    (field (field s 0) 0,index (field s 0)+1,
      converted (field s 0)++[TupleCodec.decodeTuple (field s 1)],original (field s 0)))
  fun_prop
theorem step_inFP (i : ℕ) (F T : Word → Word) (hF : InFP i F) (hT : InFP i T) :
    InFP i (step F T) := by
  have hG := OracleComputations.inFP_compose i guessInput F (pure_inFP i _ guessInput_poly) hF
  have hA := OracleComputations.inFP_post i _ pairArguments
    (OracleComputations.inFP_retain i _ hG) pairArguments_poly
  have hB := OracleComputations.inFP_compose i _ T hA hT
  exact OracleComputations.inFP_post i _ finish (OracleComputations.inFP_retain i _ hB) finish_poly
theorem mappedCode_inFP (i : ℕ) (ψ : Word → Word → Word → Word) (hψ : InFP i (code ψ)) :
    InFP i (mappedCode ψ) := OracleWordMap.uniform i _ hψ

theorem index_encode (x : Word) (u : ℕ) (K H : List (List Word)) : index (encode x u K H)=u := by
  simp [index,encode,field,TupleCodec.decode_tup]
theorem converted_encode (x : Word) (u : ℕ) (K H : List (List Word)) : converted (encode x u K H)=K := by
  simp [converted,encode,field,TupleCodec.decode_tup,List.map_map,Function.comp_def]
theorem original_encode (x : Word) (u : ℕ) (K H : List (List Word)) : original (encode x u K H)=H := by
  simp [original,encode,field,TupleCodec.decode_tup,List.map_map,Function.comp_def]
theorem guessInput_encode (x : Word) (u : ℕ) (K H : List (List Word)) :
    guessInput (encode x u K H)=tup [x,List.replicate (u+1) true,tup (K.map tup)] := by
  simp [guessInput,index,encode,field,TupleCodec.decode_tup]
theorem pairArguments_encode (x : Word) (u : ℕ) (K H : List (List Word)) (C : List Word) :
    pairArguments (tup [encode x u K H,tup C])=
      tup ((C.zip (H.getD u [])).map (fun yz => tup [x,yz.1,yz.2])) := by
  simp [pairArguments,reply,index,original,encode,field,TupleCodec.decode_tup,List.map_map,Function.comp_def]
theorem zip_map (f : Word → Word → Word) (C B : List Word) :
    (C.zip B).map (fun yz => f yz.1 yz.2)=List.zipWith f C B := by
  induction C generalizing B with
  | nil => simp
  | cons y C ih =>
    cases B with
    | nil => simp
    | cons z B => simpa using congrArg (fun l => f y z::l) (ih B)
theorem mappedCode_pairArguments (ψ : Word → Word → Word → Word)
    (x : Word) (u : ℕ) (K H : List (List Word)) (C : List Word) :
    mappedCode ψ (pairArguments (tup [encode x u K H,tup C]))=
      tup (List.zipWith (ψ x) C (H.getD u [])) := by
  rw [pairArguments_encode]
  simp [mappedCode,TupleCodec.decode_tup,List.map_map,Function.comp_def,code,field,
    zip_map]
theorem step_encode (ψ : Word → Word → Word → Word) (F : Word → Word) (g : Student)
    (hF : ∀ x t H,F (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H))
    (x : Word) (u : ℕ) (K H : List (List Word)) :
    step F (mappedCode ψ) (encode x u K H)=
      encode x (u+1) (K++[List.zipWith (ψ x) (g x u K) (H.getD u [])]) H := by
  unfold step
  rw [guessInput_encode,hF,mappedCode_pairArguments]
  simp [finish,index,converted,original,field,TupleCodec.decode_tup,encode,List.map_map,Function.comp_def]

end StudentTeacher976.Adaptivity.CausalTranslationData
end

section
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
 theorem tup_bound (l : List Word) (B : ℕ) (h : ∀ w ∈ l, w.length ≤ B) :
     (tup l).length ≤ 2*l.length*(B+1) := by
   induction l with
   | nil => simp [tup]
   | cons a l ih =>
     have ha := h a List.mem_cons_self
     have hl := ih (fun w hw => h w (List.mem_cons_of_mem a hw))
     rw [tup_cons_length,List.length_cons]
     nlinarith

end StudentTeacher976.Adaptivity.AdviceEncoding
end

section
namespace StudentTeacher976.Adaptivity.SerializationBounds
open QAdvFew.PoQOracle
 theorem word_le_tup (l : List Word) (w : Word) (hw : w ∈ l) : w.length ≤ (tup l).length := by
   induction l with
   | nil => simp at hw
   | cons a l ih =>
     rw [AdviceEncoding.tup_cons_length]
     rcases List.mem_cons.mp hw with rfl | hw
     · omega
     · have hh := ih hw
       omega
 theorem count_le_tup (l : List Word) : l.length ≤ (tup l).length := by
   induction l with
   | nil => rfl
   | cons a l ih => rw [List.length_cons,AdviceEncoding.tup_cons_length]; omega

end StudentTeacher976.Adaptivity.SerializationBounds
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalTranslationClamp
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def fit (w : ℕ) (z : Word) : Word := (z++List.replicate w false).take w
def batch (q w : ℕ) (B : List Word) : List Word := (List.range q).map (fun j => fit w (B.getD j []))
def histories (q w : ℕ) (H : List (List Word)) : List (List Word) := H.map (batch q w)
def parsed (s : Word) : List (List Word) :=
  (TupleCodec.decodeTuple (field s 2)).map TupleCodec.decodeTuple
def normalized (q : ℕ → ℕ) (p : Polynomial ℕ) (s : Word) : List (List Word) :=
  histories (resource q (field s 0).length) (p.eval (field s 0).length) (parsed s)
def prep (q : ℕ → ℕ) (p : Polynomial ℕ) (s : Word) : ℕ × Word :=
  ((normalized q p s).length,CausalTranslationData.encode (field s 0) 0 [] (normalized q p s))

theorem fit_length (w : ℕ) (z : Word) : (fit w z).length=w := by simp [fit]
theorem fit_eq (w : ℕ) (z : Word) (hz : z.length=w) : fit w z=z := by
  unfold fit
  rw [← hz,List.take_left]
theorem batch_shape (q w : ℕ) (B : List Word) :
    (batch q w B).length=q ∧ ∀ z∈batch q w B,z.length=w := by
  refine ⟨by simp [batch],?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hz
  exact fit_length w _
theorem histories_shape (q w : ℕ) (H : List (List Word)) :
    HistoryShape H.length q w (histories q w H) := by
  refine ⟨by simp [histories],?_⟩
  intro B hB
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hB
  exact batch_shape q w C
theorem batch_eq (q w : ℕ) (B : List Word)
    (hB : B.length=q ∧ ∀ z∈B,z.length=w) : batch q w B=B := by
  apply List.ext_getElem
  · simp [batch,hB.1]
  · intro j hj hjB
    simp only [batch,List.getElem_map,List.getElem_range]
    have he := List.getD_eq_getElem B [] hjB
    rw [fit_eq w _ (hB.2 _ (by rw [he]; exact List.getElem_mem _)),he]
theorem histories_eq (q w t : ℕ) (H : List (List Word)) (hH : HistoryShape t q w H) :
    histories q w H=H := by
  apply List.ext_getElem
  · simp [histories]
  · intro j hj hjH
    simp only [histories,List.getElem_map]
    exact batch_eq q w H[j] (hH.2 _ (List.getElem_mem _))

theorem fit_poly : ComputableTidilyInPolyTime (fun p : ℕ × Word => fit p.1 p.2)
    (encPair encUnary encBits) encBits := by
  unfold fit
  fun_prop
theorem batch_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × List Word => batch p.1 p.2.1 p.2.2)
    (encPair encUnary (encPair encUnary (encList encBits))) (encList encBits) := by
  unfold batch
  apply ComputableTidilyInPolyTime.mapWithInput (by fun_prop)
  apply fit_poly.comp (g := fun p : (ℕ × ℕ × List Word) × ℕ => (p.1.2.1,p.1.2.2.getD p.2 []))
  fun_prop
theorem histories_poly :
    ComputableTidilyInPolyTime (fun p : ℕ × ℕ × List (List Word) => histories p.1 p.2.1 p.2.2)
      (encPair encUnary (encPair encUnary (encList (encList encBits)))) (encList (encList encBits)) := by
  unfold histories
  apply ComputableTidilyInPolyTime.mapWithInput (by fun_prop)
  apply batch_poly.comp (g := fun p : (ℕ × ℕ × List (List Word)) × List Word => (p.1.1,p.1.2.1,p.2))
  fun_prop
theorem parsed_poly : ComputableTidilyInPolyTime parsed encBits (encList (encList encBits)) :=
  (ComputableTidilyInPolyTime.map TupleCodec.decoder_poly.tidy).comp
    (TupleCodec.decoder_poly.tidy.comp (field_poly 2))
theorem normalized_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (normalized q p) encBits (encList (encList encBits)) := by
  have hx := field_poly 0
  have hqv := (resource_function_pure q hq).comp hx
  have hp := (ComputableTidilyInPolyTime.unary_eval p).comp (ComputableTidilyInPolyTime.length_bits.comp hx)
  unfold normalized
  apply histories_poly.comp (g := fun s : Word =>
    (resource q (field s 0).length,p.eval (field s 0).length,parsed s))
  exact hqv.prod (hp.prod parsed_poly)
theorem prep_poly (q : ℕ → ℕ) (hq : PolyTimeLength q) (p : Polynomial ℕ) :
    ComputableTidilyInPolyTime (prep q p) encBits (encPair encUnary encBits) := by
  have hH := normalized_poly q hq p
  have hx := field_poly 0
  have he := CausalTranslationData.encode_poly.comp
    (hx.prod ((ComputableTidilyInPolyTime.const 0).prod ((ComputableTidilyInPolyTime.const []).prod hH)))
  exact ((ComputableTidilyInPolyTime.length_list (encList encBits)).comp hH).prod he

theorem normalized_encoded (q : ℕ → ℕ) (p : Polynomial ℕ)
    (x : Word) (t : ℕ) (H : List (List Word)) :
    normalized q p (tup [x,List.replicate (t+1) true,tup (H.map tup)])=
      histories (resource q x.length) (p.eval x.length) H := by
  simp [normalized,parsed,field,TupleCodec.decode_tup,List.map_map,Function.comp_def]

end StudentTeacher976.Adaptivity.CausalTranslationClamp
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalTranslationRuntime
open QAdvFew.PoQOracle
open CausalPresentationTranslation (history history_length)

theorem history_bounds {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (ψ : Word → Word → Word → Word)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (g : Student) (hg : StudentShape Q r q g) (x : Word) (H : List (List Word))
    (hH : ∀ B∈H,B.length=resource q x.length ∧ ∀ z∈B,z.length=P.refutationLength.eval x.length) :
    ∀ B∈history ψ g x H,B.length≤resource q x.length ∧
      ∀ z∈B,z.length=Q.refutationLength.eval x.length := by
  intro B hB
  obtain ⟨t,ht,hget⟩ := List.mem_iff_getElem.mp hB
  have htH : t<H.length := by simpa only [history_length] using ht
  have hAt := CausalPresentationTranslation.history_getD ψ g x H t htH
  rw [List.getD_eq_getElem _ _ ht,hget] at hAt
  rw [hAt]
  have hBmem : H.getD t []∈H := by
    rw [List.getD_eq_getElem _ _ htH]
    exact List.getElem_mem _
  have hBt := hH _ hBmem
  by_cases hround : t<resource r x.length
  · have hHp : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H.take t) :=
      ⟨by simp [Nat.min_eq_left (by omega : t≤H.length)],
        fun D hD => hH D (List.mem_of_mem_take hD)⟩
    have hKp := CausalPresentationTranslation.history_shape P Q r q ψ hlen g hg x t
      (H.take t) (by omega) hHp
    obtain ⟨b,hb⟩ := hg.1
    have hC := (hb x t _ hround hKp).1
    refine ⟨?_,CausalPresentationTranslation.zip_width ψ x _ _ (hlen x) _ _ hBt.2⟩
    simp only [CausalPresentationTranslation.batch,history_length,hHp.1,List.length_zipWith,hC,hBt.1,Nat.min_self]
    rfl
  · have hk : (history ψ g x (H.take t)).length=t := by
      rw [history_length,List.length_take,Nat.min_eq_left (by omega)]
    have hempty := hg.2 x t (history ψ g x (H.take t)) (by omega)
    simp [CausalPresentationTranslation.batch,hk,hempty]

theorem iterate_encode (ψ : Word → Word → Word → Word) (F : Word → Word) (g : Student)
    (hF : ∀ x t H,F (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H))
    (x : Word) (H : List (List Word)) (j : ℕ) (hj : j≤H.length) :
    (CausalTranslationData.step F (CausalTranslationData.mappedCode ψ))^[j]
      (CausalTranslationData.encode x 0 [] H)=
        CausalTranslationData.encode x j (history ψ g x (H.take j)) H := by
  induction j with
  | zero => simp [history]
  | succ j ih =>
    have hj' : j≤H.length := by omega
    have hjlt : j<H.length := by omega
    rw [Function.iterate_succ_apply',ih hj',CausalTranslationData.step_encode ψ F g hF,
      CausalPresentationTranslation.take_succ H j hjlt,CausalPresentationTranslation.history_append]
    congr 2
    unfold CausalPresentationTranslation.batch
    have hk : (history ψ g x (H.take j)).length=j := by
      rw [history_length,List.length_take,Nat.min_eq_left hj']
    rw [hk]

theorem encode_length (x : Word) (u : ℕ) (K H : List (List Word)) :
    (CausalTranslationData.encode x u K H).length=
      2*x.length+2*u+2*(tup (K.map tup)).length+2*(tup (H.map tup)).length+8 := by
  unfold CausalTranslationData.encode
  rw [AdviceEncoding.tup_cons_length,AdviceEncoding.tup_cons_length,
    AdviceEncoding.tup_cons_length,AdviceEncoding.tup_cons_length]
  simp only [List.length_replicate,tup,List.flatMap_nil,List.length_nil]
  omega

end StudentTeacher976.Adaptivity.CausalTranslationRuntime
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalTranslationRuntime
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field)
open CausalPresentationTranslation (history history_length)

theorem orbit_bounds {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hq : PolyTimeLength q) (ψ : Word → Word → Word → Word)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (g : Student) (hg : StudentShape Q r q g) (F : Word → Word)
    (hF : ∀ x t H,F (tup [x,List.replicate (t+1) true,tup (H.map tup)])=tup (g x t H)) :
    ∃ B : Polynomial ℕ,∀ s : Word,∀ j≤(CausalTranslationClamp.prep q P.refutationLength s).1,
      ((CausalTranslationData.step F (CausalTranslationData.mappedCode ψ))^[j]
        (CausalTranslationClamp.prep q P.refutationLength s).2).length≤B.eval s.length := by
  obtain ⟨E,hE⟩ := (CausalTranslationClamp.prep_poly q hq P.refutationLength).polyBounded_length.exists_polynomial
  obtain ⟨D,hD⟩ := (resource_function_pure q hq).polyBounded_length.exists_polynomial
  simp only [encUnary_apply,List.length_replicate,encBits_apply] at hD
  refine ⟨10*E+8*E*(D.comp E)*(Q.refutationLength.comp E+1)+8,?_⟩
  intro s j hj
  let x := field s 0
  let H := CausalTranslationClamp.normalized q P.refutationLength s
  let A := E.eval s.length
  let N := D.eval A
  let W := Q.refutationLength.eval A
  have hprep : CausalTranslationClamp.prep q P.refutationLength s=
      (H.length,CausalTranslationData.encode x 0 [] H) := rfl
  have hinit : (CausalTranslationData.encode x 0 [] H).length≤A := by
    have hh := hE s
    rw [hprep] at hh
    simp only [encPair_apply,List.length_append,length_frame,encUnary_apply,List.length_replicate,encBits_apply] at hh
    dsimp only [A]
    omega
  have hcount : H.length≤A := by
    have hh := hE s
    rw [hprep] at hh
    simp only [encPair_apply,List.length_append,length_frame,encUnary_apply,List.length_replicate,encBits_apply] at hh
    dsimp only [A]
    omega
  have hx : x.length≤A := by
    apply (SerializationBounds.word_le_tup
      [x,[],tup ([] : List Word),tup (H.map tup)] x (by simp)).trans
    exact hinit
  have hHcode : (tup (H.map tup)).length≤A := by
    apply (SerializationBounds.word_le_tup
      [x,[],tup ([] : List Word),tup (H.map tup)] (tup (H.map tup)) (by simp)).trans
    exact hinit
  have hjH : j≤H.length := by simpa only [hprep] using hj
  have hjA := hjH.trans hcount
  have hN : resource q x.length≤N := (hD x).trans (NativeBatch.polyEvalMono D hx)
  have hW : Q.refutationLength.eval x.length≤W := NativeBatch.polyEvalMono Q.refutationLength hx
  have hlegal : ∀ B∈H,B.length=resource q x.length ∧
      ∀ z∈B,z.length=P.refutationLength.eval x.length :=
    (CausalTranslationClamp.histories_shape (resource q x.length)
      (P.refutationLength.eval x.length) (CausalTranslationClamp.parsed s)).2
  have hpast := history_bounds P Q r q ψ hlen g hg x (H.take j)
    (fun B hB => hlegal B (List.mem_of_mem_take hB))
  have hk : (history ψ g x (H.take j)).length=j := by
    rw [history_length,List.length_take,Nat.min_eq_left hjH]
  have hbatch : ∀ B∈history ψ g x (H.take j),(tup B).length≤2*N*(W+1) := by
    intro B hB
    have hb := hpast B hB
    apply (AdviceEncoding.tup_bound B W (fun z hz => (hb.2 z hz).le.trans hW)).trans
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (hb.1.trans hN))
  have hK := AdviceEncoding.tup_bound ((history ψ g x (H.take j)).map tup) (2*N*(W+1)) (by
    intro w hw
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hw
    exact hbatch B hB)
  simp only [List.length_map,hk] at hK
  have hK' : (tup ((history ψ g x (H.take j)).map tup)).length≤2*A*(2*N*(W+1)+1) :=
    hK.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hjA))
  rw [hprep]
  rw [iterate_encode ψ F g hF x H j hjH,encode_length]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_comp]
  change 2*x.length+2*j+2*(tup ((history ψ g x (H.take j)).map tup)).length+
    2*(tup (H.map tup)).length+8≤10*A+8*A*N*(W+1)+8
  nlinarith

end StudentTeacher976.Adaptivity.CausalTranslationRuntime
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.CausalHistoryPointwiseConnection
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def mapHistory {i : ℕ} {R : SearchRelation} (P : RefutablePresentation i R) (q : ℕ → ℕ)
    (ψ : Word → Word → Word → Word) (g : Student) (x : Word) (_t : ℕ) (H : List (List Word)) : List (List Word) :=
  CausalPresentationTranslation.history ψ g x
    (CausalTranslationClamp.histories (resource q x.length) (P.refutationLength.eval x.length) H)

theorem encoded {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hq : PolyTimeLength q) (ψ : Word → Word → Word → Word)
    (hψ : InFP i (CausalTranslationData.code ψ))
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (g : Student) (hg : UniformStudent i g) (hshape : StudentShape Q r q g) :
    ∃ A : Word → Word,InFP i A ∧ ∀ x t H,
      A (tup [x,List.replicate (t+1) true,tup (H.map tup)])=
        tup ((mapHistory P q ψ g x t H).map tup) := by
  obtain ⟨F,hF,hFspec⟩ := hg
  let T := CausalTranslationData.mappedCode ψ
  have hT : InFP i T := CausalTranslationData.mappedCode_inFP i ψ hψ
  let S := CausalTranslationData.step F T
  have hS : InFP i S := CausalTranslationData.step_inFP i F T hF hT
  let prep := CausalTranslationClamp.prep q P.refutationLength
  obtain ⟨B,hB⟩ := CausalTranslationRuntime.orbit_bounds P Q r q hq ψ hlen g hshape F hFspec
  have hiter := NativeIteration.inFP_iterate i S hS prep
    (CausalTranslationClamp.prep_poly q hq P.refutationLength) B hB
  let I := fun s => S^[(prep s).1] (prep s).2
  refine ⟨fun s => field (I s) 2,OracleComputations.inFP_compose i I (fun s => field s 2)
    hiter (pure_inFP i _ (field_poly 2)),?_⟩
  intro x t H
  let H' := CausalTranslationClamp.histories (resource q x.length) (P.refutationLength.eval x.length) H
  have hprep : prep (tup [x,List.replicate (t+1) true,tup (H.map tup)])=
      (H'.length,CausalTranslationData.encode x 0 [] H') := by
    unfold prep CausalTranslationClamp.prep
    rw [CausalTranslationClamp.normalized_encoded]
    simp [field,TupleCodec.decode_tup,H']
  have hI : I (tup [x,List.replicate (t+1) true,tup (H.map tup)])=
      CausalTranslationData.encode x H'.length (CausalPresentationTranslation.history ψ g x H') H' := by
    unfold I
    rw [hprep]
    change (CausalTranslationData.step F (CausalTranslationData.mappedCode ψ))^[H'.length]
      (CausalTranslationData.encode x 0 [] H')=_
    rw [CausalTranslationRuntime.iterate_encode ψ F g hFspec x H' H'.length le_rfl,List.take_length]
  change field (I (tup [x,List.replicate (t+1) true,tup (H.map tup)])) 2=_
  rw [hI]
  simp only [field,CausalTranslationData.encode,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
  rfl

def canonicalTriple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
theorem canonicalTriple_poly : ComputableTidilyInPolyTime canonicalTriple encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have h2 := field_poly 2
  unfold canonicalTriple
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem transfer {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hq : PolyTimeLength q) (ψ : Word → Word → Word → Word)
    (heff : ∃ F : Word → Word,InFP i F ∧ ∀ x y z,F (tup [x,y,z])=ψ x y z)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (htest : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      Q.test x y (ψ x y z) → P.test x y z)
    (g : Student) (hg : UniformStudent i g) (hshape : StudentShape Q r q g)
    (hwin : StudentWins Q r q g) :
    ∃ f : Student,UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f := by
  obtain ⟨F,hF,hFs⟩ := heff
  have hraw := OracleComputations.inFP_compose i canonicalTriple F (pure_inFP i _ canonicalTriple_poly) hF
  have hcode : (fun s => F (canonicalTriple s))=CausalTranslationData.code ψ := by
    funext s
    exact hFs (field s 0) (field s 1) (field s 2)
  rw [hcode] at hraw
  let E := mapHistory P q ψ g
  obtain ⟨A,hA,hAs⟩ := encoded P Q r q hq ψ hraw hlen g hg hshape
  refine uniform_causal_history_presentation_transfer P Q r q E ⟨A,hA,hAs⟩ ?_ ?_ g hg hshape ?_ hwin
  · intro x t H ht hH
    dsimp only [E,mapHistory]
    rw [CausalTranslationClamp.histories_eq _ _ _ H hH]
    exact CausalPresentationTranslation.history_shape P Q r q ψ hlen g hshape x t H ht hH
  · intro x H hH t ht
    have hHp : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H.take t) :=
      ⟨by simp [hH.1,Nat.min_eq_left (by omega : t ≤ resource r x.length)],
        fun B hB => hH.2 B (List.mem_of_mem_take hB)⟩
    dsimp only [E,mapHistory]
    rw [CausalTranslationClamp.histories_eq _ _ _ H hH,
      CausalTranslationClamp.histories_eq _ _ _ (H.take t) hHp]
    exact CausalPresentationTranslation.history_take ψ g x H t (by rw [hH.1]; omega)
  · intro x H hH t ht j hj haccept
    have htH : t < H.length := by rw [hH.1]; exact ht
    have hHp : HistoryShape t (resource q x.length) (P.refutationLength.eval x.length) (H.take t) :=
      ⟨by simp [hH.1,Nat.min_eq_left (by omega : t ≤ resource r x.length)],
        fun B hB => hH.2 B (List.mem_of_mem_take hB)⟩
    dsimp only [E,mapHistory] at haccept ⊢
    rw [CausalTranslationClamp.histories_eq _ _ _ H hH,
      CausalTranslationClamp.histories_eq _ _ _ (H.take t) hHp] at haccept
    rw [CausalTranslationClamp.histories_eq _ _ _ (H.take t) hHp]
    have hKp := CausalPresentationTranslation.history_shape P Q r q ψ hlen g hshape x t (H.take t) (by omega) hHp
    obtain ⟨b,hb⟩ := hshape.1
    have hC := (hb x t _ ht hKp).1
    have hBmem : H.getD t [] ∈ H := by
      rw [List.getD_eq_getElem _ _ htH]
      exact List.getElem_mem _
    have hB := hH.2 _ hBmem
    rw [CausalPresentationTranslation.history_getD ψ g x H t htH] at haccept
    have he : (CausalPresentationTranslation.batch ψ g x
        (CausalPresentationTranslation.history ψ g x (H.take t)) (H.getD t [])).getD j []=
        ψ x ((g x t (CausalPresentationTranslation.history ψ g x (H.take t))).getD j []) ((H.getD t []).getD j []) := by
      unfold CausalPresentationTranslation.batch
      rw [CausalPresentationTranslation.history_length,hHp.1]
      exact CausalPresentationTranslation.zip_getD ψ x _ _ j (by rw [hC]; exact hj) (by rw [hB.1]; exact hj)
    rw [he] at haccept
    refine ⟨j,hj,htest x _ _ ?_ haccept⟩
    have hjB : j < (H.getD t []).length := by rw [hB.1]; exact hj
    exact hB.2 _ (by
      rw [List.getD_eq_getElem (H.getD t []) [] hjB]
      exact List.getElem_mem _)
end StudentTeacher976.Adaptivity.CausalHistoryPointwiseConnection
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {R : SearchRelation} (P Q : RefutablePresentation i R)
    (r q : ℕ → ℕ) (hq : PolyTimeLength q) (ψ : Word → Word → Word → Word)
    (heff : ∃ F : Word → Word,InFP i F ∧ ∀ x y z,F (tup [x,y,z])=ψ x y z)
    (hlen : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      (ψ x y z).length=Q.refutationLength.eval x.length)
    (htest : ∀ x y z : Word,z.length=P.refutationLength.eval x.length →
      Q.test x y (ψ x y z) → P.test x y z)
    (g : Student) (hg : UniformStudent i g) (hshape : StudentShape Q r q g)
    (hwin : StudentWins Q r q g) :
    ∃ f : Student,UniformStudent i f ∧ StudentShape P r q f ∧ StudentWins P r q f := CausalHistoryPointwiseConnection.transfer P Q r q hq ψ heff hlen htest g hg hshape hwin
end
