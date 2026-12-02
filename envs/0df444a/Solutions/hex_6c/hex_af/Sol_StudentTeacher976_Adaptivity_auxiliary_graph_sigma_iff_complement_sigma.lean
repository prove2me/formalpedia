-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.auxiliary_graph_sigma_iff_complement_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T08:54:41.525138+00:00
-- url     : https://prove2.me/submissions/c22c91e3-75d9-458c-85c8-030e1fefc049

import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Theorems.hex_e4.hex_42.Thm_StudentTeacher976_Adaptivity_uniformly_invertible_exact_input_size_conversion
import Theorems.hex_79.hex_6b.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_pairing
import Definitions.hex_e8.hex_8b.Def_StudentTeacher976_Adaptivity_Game
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition
import Theorems.hex_75.hex_39.Thm_StudentTeacher976_Adaptivity_uniform_oracle_input_retention
import Theorems.hex_e2.hex_49.Thm_StudentTeacher976_Adaptivity_delta_decision_iff_uniform_boolean_function
import Theorems.hex_8c.hex_38.Thm_StudentTeacher976_Adaptivity_uniform_oracle_batch_map
import Theorems.hex_74.hex_14.Thm_StudentTeacher976_Adaptivity_exact_positive_certificates_imply_sigma_graph
import Theorems.hex_8a.hex_20.Thm_StudentTeacher976_Adaptivity_witness_presentation_characterization
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation
import Theorems.hex_d0.hex_be.Thm_StudentTeacher976_Adaptivity_raw_block_decoder_complete_specification
import Theorems.hex_df.hex_6b.Thm_StudentTeacher976_Adaptivity_sigma_monotone_uniform_query_aggregation
import Theorems.hex_e2.hex_18.Thm_StudentTeacher976_Adaptivity_sigma_oracle_tagged_join
import Theorems.hex_0d.hex_6e.Thm_StudentTeacher976_Adaptivity_delta_boolean_closure
import Theorems.hex_fd.hex_c9.Thm_StudentTeacher976_Adaptivity_clocked_oracle_language_in_next_level

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleProducts
open QAdvFew.PoQOracle
theorem pair_inFP (i : ℕ) (F G : Word→Word) (hF : InFP i F) (hG : InFP i G) : InFP i (fun x => tup [F x,G x]) := uniform_oracle_function_pairing i F G hF hG
end StudentTeacher976.Adaptivity.OracleProducts
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationData
open QAdvFew.PoQOracle
 theorem chunk_flatMap {α : Type} (X : List α) (fallback : α) (f : α → Word) (d j : ℕ) (hj : j < X.length)
     (hlen : ∀ a ∈ X, (f a).length = d) :
     ((X.flatMap f).drop (j*d)).take d = f (X.getD j fallback) := by
   induction X generalizing j with
   | nil => simp at hj
   | cons a X ih =>
     have ha := hlen a List.mem_cons_self
     cases j with
     | zero => simpa [ha] using (show ((f a ++ X.flatMap f).take (f a).length) = f a by simp)
     | succ j =>
       have hh := ih j (by simpa using hj) (fun b hb => hlen b (List.mem_cons_of_mem a hb))
       have he : (f a).drop (j*d+d) = [] := List.drop_eq_nil_iff.mpr (by omega)
       simpa [List.flatMap_cons,Nat.succ_mul,List.drop_append,ha,Nat.add_sub_cancel,he] using hh


end StudentTeacher976.Adaptivity.NormalizationData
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
namespace StudentTeacher976.Adaptivity.AuxiliaryData
open QAdvFew.PoQOracle Turing.MultiTapeTM
private theorem readComponent_encoded (u v : Word) :
    readComponent (u.flatMap (fun b => [true, b]) ++ [false, false] ++ v) = some (u, v) := by
  induction u with
  | nil => simp [readComponent]
  | cons b u ih =>
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ih ⊢
    simpa [readComponent] using congrArg (fun o => o.map (fun p : Word × Word => (b :: p.1, p.2))) ih

private theorem readComponent_sound (s u v : Word) (h : readComponent s = some (u, v)) :
    s = u.flatMap (fun b => [true, b]) ++ [false, false] ++ v := by
  induction s using readComponent.induct generalizing u v with
  | case1 rest =>
    simp only [readComponent, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | case2 b rest ih =>
    simp only [readComponent, Option.map_eq_some_iff] at h
    obtain ⟨⟨u', v'⟩, huv, heq⟩ := h
    cases heq
    simp [ih _ _ huv]
  | case3 s => simp_all [readComponent]

private theorem decodeTupleFuel_sound (fuel : ℕ) (s : Word) (Y : List Word)
    (h : decodeTupleFuel fuel s = some Y) : tup Y = s := by
  induction fuel generalizing s Y with
  | zero =>
    cases s with
    | nil =>
      have : Y = [] := by simpa [decodeTupleFuel] using h.symm
      subst Y
      rfl
    | cons b s => simp [decodeTupleFuel] at h
  | succ fuel ih =>
    cases s with
    | nil =>
      have : Y = [] := by simpa [decodeTupleFuel] using h.symm
      subst Y
      rfl
    | cons b s =>
      simp only [decodeTupleFuel, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨⟨u, v⟩, huv, Y', hY', rfl⟩ := h
      have hs := readComponent_sound (b :: s) u v huv
      simp only [tup, List.flatMap_cons]
      rw [← ih v Y' hY'] at hs
      simpa [tup, List.append_assoc] using hs.symm

private theorem decodeTupleFuel_encoded (Y : List Word) (fuel : ℕ) (hf : Y.length ≤ fuel) :
    decodeTupleFuel fuel (tup Y) = some Y := by
  induction Y generalizing fuel with
  | nil => simp [tup, decodeTupleFuel]
  | cons u Y ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hnon : tup (u :: Y) ≠ [] := by
        simp [tup, List.flatMap_cons]
      have heq : tup (u :: Y) = u.flatMap (fun b => [true, b]) ++ [false, false] ++ tup Y := by
        simp [tup, List.append_assoc]
      rw [heq]
      cases hword : u.flatMap (fun b => [true, b]) ++ [false, false] ++ tup Y with
      | nil => exact (hnon (heq.trans hword)).elim
      | cons b s =>
        rw [decodeTupleFuel, ← hword, readComponent_encoded]
        simp [ih fuel (by simpa using hf)]

private theorem tup_length (Y : List Word) : (tup Y).length = 2 * (Y.map List.length).sum + 2 * Y.length := by
  induction Y with
  | nil => simp [tup]
  | cons u Y ih =>
    have hbits : (u.flatMap fun b => [true, b]).length = 2 * u.length := by
      induction u with
      | nil => simp
      | cons b u ih => simp [ih]; omega
    simp only [tup, List.flatMap_cons, List.length_append, hbits, List.length_cons,
      List.length_nil, List.map_cons, List.sum_cons]
    change 2 * u.length + (1 + (1 + 0)) + (tup Y).length = _
    rw [ih]
    ring

 theorem decodeTuple_encoded (Y : List Word) : decodeTuple (tup Y) = some Y :=
  decodeTupleFuel_encoded Y _ (by rw [tup_length]; omega)

 theorem decodeTuple_sound (s : Word) (Y : List Word) (h : decodeTuple s = some Y) : tup Y = s :=
  decodeTupleFuel_sound s.length s Y h


 theorem decode_validated (w : Word) : StudentTeacher976.Adaptivity.decodeTuple w =
     if tup (TupleCodec.decodeTuple w) = w then some (TupleCodec.decodeTuple w) else none := by
   cases h : StudentTeacher976.Adaptivity.decodeTuple w with
   | none =>
     have hn : tup (TupleCodec.decodeTuple w) ≠ w := by
       intro he
       have hc := decodeTuple_encoded (TupleCodec.decodeTuple w)
       rw [he, h] at hc
       cases hc
     simp [hn]
   | some Y =>
     have he := decodeTuple_sound w Y h
     have hy : TupleCodec.decodeTuple w = Y := by rw [← he, TupleCodec.decode_tup]
     simp only [hy]
     rw [if_pos he]

 theorem decode_poly : ComputableTidilyInPolyTime StudentTeacher976.Adaptivity.decodeTuple
     encBits (encOption (encList encBits)) := by
   have hd := TupleCodec.decoder_poly.tidy
   have he := TupleCodec.encode_poly.comp hd
   change ComputableTidilyInPolyTime (fun w : Word => StudentTeacher976.Adaptivity.decodeTuple w) encBits (encOption (encList encBits))
   simp_rw [decode_validated]
   apply ComputableTidilyInPolyTime.ite_decide
   · exact he.decide_eq' ComputableTidilyInPolyTime.id'
   · exact (ComputableTidilyInPolyTime.optionSome (encList encBits)).comp hd
   · exact ComputableTidilyInPolyTime.const none

 theorem leading_true_length (w : Word) : (w.takeWhile id).length = w.idxOf false := by
   induction w with
   | nil => rfl
   | cons b w ih => cases b <;> simp [ih]

 theorem first_false_poly : ComputableTidilyInPolyTime (fun w : Word => w.idxOf false) encBits encUnary := by
   have hw := (bits_encList_polyTime encBool).1.tidy
   exact (ComputableTidilyInPolyTime.idxOf encBool).comp (hw.prod (ComputableTidilyInPolyTime.const false))

 theorem rawIndex_poly : ComputableTidilyInPolyTime (fun p : Word × Word => rawIndex p.1 p.2)
     (encPair encBits encBits) encUnary := by
   unfold rawIndex
   simp_rw [leading_true_length]
   apply first_false_poly.comp (g := fun p : Word × Word => p.2.take p.1.length)
   fun_prop

 theorem rawWitness_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L) :
     ComputableTidilyInPolyTime (fun p : Word × Word × Word => rawWitness W p.1 p.2.1 p.2.2)
       (encPair encBits (encPair encBits encBits)) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval W.length
   unfold rawWitness
   fun_prop

 theorem decodeBlocks_poly : ComputableTidilyInPolyTime (fun p : ℕ × ℕ × Word => decodeBlocks p.1 p.2.1 p.2.2)
     (encPair encUnary (encPair encUnary encBits)) (encList encBits) := by
   unfold decodeBlocks
   apply ComputableTidilyInPolyTime.mapWithInput (encA := encUnary)
   · apply ComputableTidilyInPolyTime.range.comp
     fun_prop
   · fun_prop

 theorem blockInput_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (blockInput r) encBits (encOption (encList encBits)) := by
   have hk := resource_function_pure r hr
   have hn := ComputableTidilyInPolyTime.length_bits
   have hdiv := UnaryDivision.div_poly.comp (hn.prod hk)
   have hmod := UnaryDivision.mod_poly.comp (hn.prod hk)
   have hb := decodeBlocks_poly.comp (hdiv.prod (hk.prod ComputableTidilyInPolyTime.id'))
   unfold blockInput
   dsimp only
   apply ComputableTidilyInPolyTime.ite_decide
   · apply ComputableTidilyInPolyTime.decide_and
     · fun_prop
     · apply ComputableTidilyInPolyTime.decide_and
       · fun_prop
       · exact hmod.decide_eq' (ComputableTidilyInPolyTime.const 0)
   · exact (ComputableTidilyInPolyTime.optionSome (encList encBits)).comp hb
   · exact ComputableTidilyInPolyTime.const none

end StudentTeacher976.Adaptivity.AuxiliaryData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryTestData
open QAdvFew.PoQOracle Turing.MultiTapeTM

 def parts (s : Word) : Word × Word × Word :=
   let l := TupleCodec.decodeTuple s
   (l.headD [], l.tail.headD [], l.tail.tail.headD [])
 theorem parts_tup (x y z : Word) : parts (tup [x,y,z]) = (x,y,z) := by simp [parts, TupleCodec.decode_tup]
 theorem parts_poly : ComputableTidilyInPolyTime parts encBits (encPair encBits (encPair encBits encBits)) := by
   have hd := TupleCodec.decoder_poly.tidy
   unfold parts
   fun_prop

 def blocks (r : ℕ → ℕ) (s : Word) : List Word := (blockInput r (parts s).1).getD []
 def candidates (s : Word) : List Word := (decodeTuple (parts s).2.1).getD []
 def index (s : Word) : ℕ := rawIndex (parts s).1 (parts s).2.2
 def coordinate (r : ℕ → ℕ) (s : Word) : Word := (blocks r s).getD (index s) []
 def challenge {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (s : Word) : Word :=
   rawWitness W (parts s).1 (coordinate r s) (parts s).2.2
 def proposed (s : Word) : Word := (candidates s).getD (index s) []

 theorem blocks_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (blocks r) encBits (encList encBits) := by
   have hb := (AuxiliaryData.blockInput_poly r hr).comp parts_poly.fst'
   unfold blocks
   fun_prop
 theorem candidates_poly : ComputableTidilyInPolyTime candidates encBits (encList encBits) := by
   have hd := AuxiliaryData.decode_poly.comp parts_poly.snd'.fst'
   unfold candidates
   fun_prop
 theorem index_poly : ComputableTidilyInPolyTime index encBits encUnary := by
   exact AuxiliaryData.rawIndex_poly.comp (parts_poly.fst'.prod parts_poly.snd'.snd')
 theorem coordinate_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (coordinate r) encBits encBits :=
   (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp ((blocks_poly r hr).prod index_poly)
 theorem challenge_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (challenge W r) encBits encBits :=
   (AuxiliaryData.rawWitness_poly W).comp (parts_poly.fst'.prod ((coordinate_poly r hr).prod parts_poly.snd'.snd'))
 theorem proposed_poly : ComputableTidilyInPolyTime proposed encBits encBits :=
   (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp (candidates_poly.prod index_poly)

 def prep {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (s : Word) : List Word :=
   [tup [coordinate r s, challenge W r s],tup [coordinate r s, proposed s]]
 theorem prep_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (prep W r) encBits (encList encBits) := by
   have ha := coordinate_poly r hr
   have hb := challenge_poly W r hr
   have hc := proposed_poly
   have h1 := TupleCodec.encode_poly.comp (ha.cons' (hb.cons' (ComputableTidilyInPolyTime.const [])))
   have h2 := TupleCodec.encode_poly.comp (ha.cons' (hc.cons' (ComputableTidilyInPolyTime.const [])))
   exact h1.cons' (h2.cons' (ComputableTidilyInPolyTime.const []))

 def shape {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (s : Word) : Bool :=
   decide ((candidates s).length = (blocks r s).length) &&
     (List.range (blocks r s).length).all (fun j => decide
       (((candidates s).getD j []).length = W.length.eval ((blocks r s).getD j []).length))
 theorem shape_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (hr : PolyTimeLength r) :
     ComputableTidilyInPolyTime (shape W r) encBits encBool := by
   have hb := blocks_poly r hr
   have hc := candidates_poly
   have he := ComputableTidilyInPolyTime.unary_eval W.length
   have hj : ComputableTidilyInPolyTime (fun p : Word × ℕ =>
       decide (((candidates p.1).getD p.2 []).length = W.length.eval ((blocks r p.1).getD p.2 []).length))
       (encPair encBits encUnary) encBool := by
     have hc' := (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
       ((hc.comp (ComputableTidilyInPolyTime.fst encBits encUnary)).prod (ComputableTidilyInPolyTime.snd encBits encUnary))
     have hb' := (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
       ((hb.comp (ComputableTidilyInPolyTime.fst encBits encUnary)).prod (ComputableTidilyInPolyTime.snd encBits encUnary))
     exact (ComputableTidilyInPolyTime.length_bits.comp hc').decide_eq'
       (he.comp (ComputableTidilyInPolyTime.length_bits.comp hb'))
   have hall := ComputableTidilyInPolyTime.allWithInput
     (test := fun s j => decide (((candidates s).getD j []).length = W.length.eval ((blocks r s).getD j []).length))
     (ComputableTidilyInPolyTime.range.comp (ComputableTidilyInPolyTime.length_list encBits |>.comp hb)) hj
   unfold shape
   exact ComputableTidilyInPolyTime.bool_and'
     (((ComputableTidilyInPolyTime.length_list encBits).comp hc).decide_eq'
       ((ComputableTidilyInPolyTime.length_list encBits).comp hb)) hall


end StudentTeacher976.Adaptivity.AuxiliaryTestData
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NativeBatch
 theorem polyEvalMono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
   simp only [Polynomial.eval_eq_sum, Polynomial.sum]
   apply Finset.sum_le_sum
   intro i hi
   exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h i)

end StudentTeacher976.Adaptivity.NativeBatch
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
namespace StudentTeacher976.Adaptivity.CertifiedGame
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
 theorem triple_mem (T : Word → Word → Word → Prop) (x y z : Word) :
     (∃ a b c, tup [x,y,z]=tup [a,b,c] ∧ T a b c) ↔ T x y z := by
   constructor
   · rintro ⟨a,b,c,he,h⟩
     have hd := congrArg TupleCodec.decodeTuple he
     simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
     obtain ⟨rfl,rfl,rfl⟩ := hd
     exact h
   · exact fun h => ⟨x,y,z,rfl,h⟩

 def triple (s : Word) : Word := tup [field s 0,field s 1,field s 2]
 theorem triple_poly : ComputableTidilyInPolyTime triple encBits encBits := by
   have h0 := field_poly 0
   have h1 := field_poly 1
   have h2 := field_poly 2
   unfold triple
   apply TupleCodec.encode_poly.comp
   fun_prop

end StudentTeacher976.Adaptivity.CertifiedGame
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.VerifiableSearch
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
 def argument (s : Word) : Word := tup [field s 0,field s 1]
 theorem argument_poly : ComputableTidilyInPolyTime argument encBits encBits := by
   have h0 := field_poly 0
   have h1 := field_poly 1
   unfold argument
   apply TupleCodec.encode_poly.comp
   fun_prop

end StudentTeacher976.Adaptivity.VerifiableSearch
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle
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
namespace StudentTeacher976.Adaptivity.OracleComputations
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem inFP_compose (i : ℕ) (f g : Word→Word) (hf : InFP i f) (hg : InFP i g) :
     InFP i (fun x => g (f x)) := uniform_oracle_function_composition i f g hf hg
 theorem inFP_retain (i : ℕ) (f : Word→Word) (hf : InFP i f) : InFP i (fun x => tup [x,f x]) :=
   uniform_oracle_input_retention i f hf
 theorem inFP_post (i : ℕ) (f g : Word→Word) (hf : InFP i f)
     (hg : ComputableTidilyInPolyTime g encBits encBits) : InFP i (fun x => g (f x)) :=
   uniform_oracle_function_composition i f g hf (pure_inFP i g hg)
end StudentTeacher976.Adaptivity.OracleComputations
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle
 theorem delta_iff_uniform_boolean (i : ℕ) (L : Language) : L∈Delta i ↔
     ∃ F : Word→Word,InFP i F ∧ ∀ x,x∈L ↔ (F x).headD false=true :=
   delta_decision_iff_uniform_boolean_function i L
end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryValidity
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AuxiliaryTestData (parts parts_poly blocks blocks_poly candidates candidates_poly)

 noncomputable def bound {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) : Polynomial ℕ := Polynomial.X*N.length
 def certificate {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (x a v : Word) (j : ℕ) : Word :=
   ((v.drop (j*N.length.eval x.length)).take (N.length.eval x.length)).take (N.length.eval a.length)
 def test {i : ℕ} {L : Language} (W : WitnessPresentation i L) (N : WitnessPresentation i Lᶜ)
     (r : ℕ → ℕ) (x y v : Word) : Prop :=
   match blockInput r x with
   | none => y=[]
   | some X => match decodeTuple y with
     | none => False
     | some Y =>
       Y.length=X.length ∧ (∀ j<X.length,(Y.getD j []).length=W.length.eval (X.getD j []).length) ∧
       ∀ j<X.length,ValidWitness W (X.getD j []) (Y.getD j []) ∨
         ValidWitness N (X.getD j []) (certificate N x (X.getD j []) v j)
 def checks {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (r : ℕ → ℕ)
     (F G : Word × Word → Bool) (s : Word) : Bool :=
   (List.range (blocks r s).length).all fun j =>
     F ((blocks r s).getD j [],(candidates s).getD j []) ||
       G ((blocks r s).getD j [],certificate N (parts s).1 ((blocks r s).getD j []) (parts s).2.2 j)
 def cpu {i : ℕ} {L : Language} (W : WitnessPresentation i L) (N : WitnessPresentation i Lᶜ)
     (r : ℕ → ℕ) (F G : Word × Word → Bool) (s : Word) : Word :=
   [decide (CertifiedGame.triple s=s) &&
     (if (blockInput r (parts s).1).isSome then
       (decodeTuple (parts s).2.1).isSome && (AuxiliaryTestData.shape W r s && checks N r F G s)
      else decide ((parts s).2.1=[]))]

 theorem certificate_poly {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) :
     ComputableTidilyInPolyTime (fun p : Word × Word × Word × ℕ => certificate N p.1 p.2.1 p.2.2.1 p.2.2.2)
       (encPair encBits (encPair encBits (encPair encBits encUnary))) encBits := by
   have hp := ComputableTidilyInPolyTime.unary_eval N.length
   unfold certificate
   fun_prop
 theorem checks_poly {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (r : ℕ → ℕ) (hr : PolyTimeLength r)
     (F G : Word × Word → Bool) (hF : ComputableTidilyInPolyTime F (encPair encBits encBits) encBool)
     (hG : ComputableTidilyInPolyTime G (encPair encBits encBits) encBool) :
     ComputableTidilyInPolyTime (checks N r F G) encBits encBool := by
   have hb := blocks_poly r hr
   have hc := candidates_poly
   have hp := parts_poly
   have hget := ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []
   have hcert := certificate_poly N
   have hj : ComputableTidilyInPolyTime (fun p : Word × ℕ =>
       F ((blocks r p.1).getD p.2 [],(candidates p.1).getD p.2 []) ||
         G ((blocks r p.1).getD p.2 [],certificate N (parts p.1).1 ((blocks r p.1).getD p.2 []) (parts p.1).2.2 p.2))
       (encPair encBits encUnary) encBool := by
     apply ComputableTidilyInPolyTime.bool_or.comp (g := fun p : Word × ℕ =>
       (F ((blocks r p.1).getD p.2 [],(candidates p.1).getD p.2 []),
        G ((blocks r p.1).getD p.2 [],certificate N (parts p.1).1 ((blocks r p.1).getD p.2 []) (parts p.1).2.2 p.2)))
     apply ComputableTidilyInPolyTime.prod
     · apply hF.comp
       fun_prop
     · apply hG.comp
       fun_prop
   exact ComputableTidilyInPolyTime.allWithInput
     (ComputableTidilyInPolyTime.range.comp ((ComputableTidilyInPolyTime.length_list encBits).comp hb)) hj
 theorem cpu_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L) (N : WitnessPresentation i Lᶜ)
     (r : ℕ → ℕ) (hr : PolyTimeLength r) (F G : Word × Word → Bool)
     (hF : ComputableTidilyInPolyTime F (encPair encBits encBits) encBool)
     (hG : ComputableTidilyInPolyTime G (encPair encBits encBits) encBool) :
     ComputableTidilyInPolyTime (cpu W N r F G) encBits encBits := by
   have hp := parts_poly
   have hb := (AuxiliaryData.blockInput_poly r hr).comp hp.fst'
   have hd := AuxiliaryData.decode_poly.comp hp.snd'.fst'
   have hs := AuxiliaryTestData.shape_poly W r hr
   have hc := checks_poly N r hr F G hF hG
   have ht := CertifiedGame.triple_poly.decide_eq' ComputableTidilyInPolyTime.id'
   unfold cpu
   apply ComputableTidilyInPolyTime.bitsCons
   · apply ComputableTidilyInPolyTime.bool_and' ht
     apply hb.optionIsSome.cond
     · exact hd.optionIsSome.bool_and' (hs.bool_and' hc)
     · exact hp.snd'.fst'.decide_eq' (ComputableTidilyInPolyTime.const [])
   · exact ComputableTidilyInPolyTime.const []

 theorem cpu_encoded {i : ℕ} {L : Language} (W : WitnessPresentation i L) (N : WitnessPresentation i Lᶜ)
     (r : ℕ → ℕ) (F G : Word × Word → Bool)
     (hF : ∀ x y,F (x,y)=true ↔ ValidWitness W x y)
     (hG : ∀ x y,G (x,y)=true ↔ ValidWitness N x y) (x y v : Word) :
     (cpu W N r F G (tup [x,y,v])).headD false=true ↔ test W N r x y v := by
   simp only [cpu,List.headD_cons,CertifiedGame.triple,AdviceTeacherData.field,TupleCodec.decode_tup,
     List.getD_cons_zero,List.getD_cons_succ,decide_true,Bool.true_and,AuxiliaryTestData.parts_tup]
   cases hx : blockInput r x with
   | none => simp [hx,test]
   | some X =>
     cases hy : decodeTuple y with
     | none => simp [hx,hy,test]
     | some Y =>
       simp only [hx,hy,Option.isSome_some,if_true,Bool.true_and,Bool.and_eq_true_iff]
       simp only [AuxiliaryTestData.shape,checks,blocks,candidates,AuxiliaryTestData.parts_tup,hx,hy,
         Option.getD_some,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true,List.mem_range,
         Bool.or_eq_true_iff,hF,hG,test]
       tauto


end StudentTeacher976.Adaptivity.AuxiliaryValidity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryValidity
open QAdvFew.PoQOracle

 def payload {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (x z : Word) : Word :=
   z ++ List.replicate (N.length.eval x.length-z.length) false
 noncomputable def pack {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (x : Word) (Z : List Word) : Word :=
   Z.flatMap (payload N x) ++ List.replicate ((bound N).eval x.length-(Z.flatMap (payload N x)).length) false
 theorem payload_length {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (x z : Word)
     (hz : z.length≤N.length.eval x.length) : (payload N x z).length=N.length.eval x.length := by
   simp only [payload,List.length_append,List.length_replicate]
   omega
 theorem flat_payload_length {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (x : Word) (Z : List Word)
     (hZ : ∀ z∈Z,z.length≤N.length.eval x.length) :
     (Z.flatMap (payload N x)).length=Z.length*N.length.eval x.length := by
   induction Z with
   | nil => simp
   | cons z Z ih =>
     have hz := payload_length N x z (hZ z List.mem_cons_self)
     have ht := ih (fun a ha => hZ a (List.mem_cons_of_mem z ha))
     simp only [List.flatMap_cons,List.length_append,hz,ht,List.length_cons]
     rw [Nat.add_mul]
     omega
 theorem pack_length {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (x : Word) (Z : List Word)
     (hlen : Z.length≤x.length) (hZ : ∀ z∈Z,z.length≤N.length.eval x.length) :
     (pack N x Z).length=(bound N).eval x.length := by
   have he := flat_payload_length N x Z hZ
   have hle : (Z.flatMap (payload N x)).length≤(bound N).eval x.length := by
     rw [he]
     simpa only [bound,Polynomial.eval_mul,Polynomial.eval_X] using Nat.mul_le_mul_right (N.length.eval x.length) hlen
   simp only [pack,List.length_append,List.length_replicate]
   omega
 theorem certificate_pack {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (x a : Word) (Z : List Word) (j : ℕ)
     (hj : j<Z.length) (hZ : ∀ z∈Z,z.length≤N.length.eval x.length)
     (hz : (Z.getD j []).length=N.length.eval a.length) :
     certificate N x a (pack N x Z) j=Z.getD j [] := by
   let d := N.length.eval x.length
   have hflat := flat_payload_length N x Z hZ
   have hremain : d≤((Z.flatMap (payload N x)).drop (j*d)).length := by
     rw [List.length_drop,hflat]
     change d ≤ Z.length*d-j*d
     have hmul := Nat.mul_le_mul_right d (show j+1≤Z.length by omega)
     change (j+1)*d≤Z.length*d at hmul
     rw [Nat.add_mul,Nat.one_mul] at hmul
     omega
   have hchunk : (((pack N x Z).drop (j*d)).take d)=payload N x (Z.getD j []) := by
     unfold pack
     rw [List.drop_append,List.take_append_of_le_length hremain]
     exact NormalizationData.chunk_flatMap Z [] (payload N x) d j hj (fun z hz => payload_length N x z (hZ z hz))
   unfold certificate
   rw [hchunk]
   unfold payload
   rw [← hz,List.take_left]

 theorem block_shape (r : ℕ → ℕ) (x : Word) (X : List Word) (h : blockInput r x=some X) :
     TupleShape (x.length/resource r x.length) (resource r x.length) X ∧
       0<resource r x.length ∧ resource r x.length≤x.length := by
   unfold blockInput at h
   dsimp only at h
   split at h
   · rename_i hp
     simp only [Option.some.injEq] at h
     subst X
     obtain ⟨hm,hk,hmod⟩ := hp
     have hmul : x.length/resource r x.length*resource r x.length=x.length :=
       Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
     refine ⟨⟨by simp [decodeBlocks],?_⟩,hk,Nat.le_of_dvd hm (Nat.dvd_of_mod_eq_zero hmod)⟩
     intro a ha
     obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
     have hjlt := List.mem_range.mp hj
     have hbound := Nat.mul_le_mul_left (x.length/resource r x.length) (Nat.succ_le_of_lt hjlt)
     rw [hmul,Nat.mul_succ,Nat.mul_comm (x.length/resource r x.length) j] at hbound
     simp only [List.length_take,List.length_drop]
     rw [Nat.min_eq_left]
     omega
   · simp at h

end StudentTeacher976.Adaptivity.AuxiliaryValidity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryValidity
open QAdvFew.PoQOracle

 theorem represents {i : ℕ} {L : Language} (W : WitnessPresentation i L) (N : WitnessPresentation i Lᶜ)
     (r : ℕ → ℕ) (x y : Word) :
     auxiliaryRelation W r x y ↔ ∃ v,v.length=(bound N).eval x.length ∧ test W N r x y v := by
   classical
   unfold auxiliaryRelation
   cases hx : blockInput r x with
   | none =>
     simp only [hx]
     constructor
     · intro hy
       exact ⟨List.replicate ((bound N).eval x.length) false,by simp,by simpa [test,hx] using hy⟩
     · rintro ⟨v,hv,h⟩
       simpa [test,hx] using h
   | some X =>
     simp only [hx]
     obtain ⟨hX,hk,hkle⟩ := block_shape r x X hx
     have hcoords : ∀ a∈X,a.length≤x.length := by
       intro a ha
       rw [hX.2 a ha]
       exact Nat.div_le_self _ _
     constructor
     · rintro ⟨Y,rfl,hY⟩
       let select : Word → Word := fun a =>
         if h : a∈L then List.replicate (N.length.eval a.length) false
         else ((N.represents a).mp h).choose
       have hselect (a : Word) : (select a).length=N.length.eval a.length ∧
           (a∉L → ValidWitness N a (select a)) := by
         unfold select
         split
         · rename_i ha
           exact ⟨by simp,fun h => (h ha).elim⟩
         · rename_i ha
           exact ⟨((N.represents a).mp ha).choose_spec.1,fun _ => ((N.represents a).mp ha).choose_spec⟩
       let Z := X.map select
       have hZlen : Z.length≤x.length := by simpa only [Z,List.length_map,hX.1] using hkle
       have hZbound : ∀ z∈Z,z.length≤N.length.eval x.length := by
         intro z hz
         obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
         rw [(hselect a).1]
         exact NativeBatch.polyEvalMono N.length (hcoords a ha)
       refine ⟨pack N x Z,pack_length N x Z hZlen hZbound,?_⟩
       simp only [test,hx,AuxiliaryData.decodeTuple_encoded]
       refine ⟨hY.1,hY.2.1,?_⟩
       intro j hj
       have hja : X.getD j []∈X := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
       have hzj : Z.getD j []=select (X.getD j []) := by
         rw [List.getD_eq_getElem _ _ (by simpa only [Z,List.length_map] using hj),
           List.getD_eq_getElem X [] hj]
         simp [Z]
       have hc : certificate N x (X.getD j []) (pack N x Z) j=select (X.getD j []) := by
         rw [certificate_pack N x (X.getD j []) Z j (by simpa only [Z,List.length_map] using hj) hZbound
           (by rw [hzj]; exact (hselect _).1),hzj]
       by_cases ha : X.getD j []∈L
       · exact Or.inl (hY.2.2 j hj ((W.represents _).mp ha))
       · exact Or.inr (by rw [hc]; exact (hselect _).2 ha)
     · rintro ⟨v,hv,h⟩
       simp only [test,hx] at h
       cases hy : decodeTuple y with
       | none => simp [hy] at h
       | some Y =>
         simp only [hy] at h
         refine ⟨Y,(AuxiliaryData.decodeTuple_sound y Y hy).symm,h.1,h.2.1,?_⟩
         intro j hj hw
         rcases h.2.2 j hj with hyes | hno
         · exact hyes
         · have hL : X.getD j []∈L := (W.represents _).mpr hw
           have hNotL : X.getD j []∈Lᶜ := (N.represents _).mpr ⟨_,hno⟩
           exact (hNotL hL).elim

end StudentTeacher976.Adaptivity.AuxiliaryValidity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.OracleWordMap
open QAdvFew.PoQOracle Turing.MultiTapeTM
 theorem uniform (i : ℕ) (F : Word→Word) (hF : InFP i F) :
     InFP i (fun s => tup ((TupleCodec.decodeTuple s).map F)) := by
   obtain ⟨G,hG,hGs⟩ := uniform_oracle_batch_map i F hF
   let A := fun s => tup (TupleCodec.decodeTuple s)
   have hA : InFP i A := pure_inFP i _ (TupleCodec.encode_poly.comp TupleCodec.decoder_poly.tidy)
   have h := OracleComputations.inFP_compose i A G hA hG
   have he : (fun s => G (A s))=(fun s => tup ((TupleCodec.decodeTuple s).map F)) := by
     funext s
     exact hGs (TupleCodec.decodeTuple s)
   rwa [he] at h
end StudentTeacher976.Adaptivity.OracleWordMap
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AuxiliaryValidityOracle
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open AuxiliaryTestData (parts parts_poly blocks blocks_poly candidates candidates_poly)

def witnessPost (p : Polynomial ℕ) (s : Word) : Word :=
  [decide ((field (field s 0) 1).length=p.eval (field (field s 0) 0).length) && (field s 1).headD false]
theorem witnessPost_poly (p : Polynomial ℕ) : ComputableTidilyInPolyTime (witnessPost p) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := ComputableTidilyInPolyTime.unary_eval p
  unfold witnessPost
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem witness_uniform (i : ℕ) (L : Language) (W : WitnessPresentation i L) :
    ∃ F : Word → Word,InFP i F ∧ ∀ x y,(F (tup [x,y])).headD false=true ↔ ValidWitness W x y := by
  obtain ⟨G,hG,hGspec⟩ := (delta_iff_uniform_boolean i _).mp W.efficient
  let H := fun s => G (VerifiableSearch.argument s)
  have hH := OracleComputations.inFP_compose i VerifiableSearch.argument G
    (pure_inFP i _ VerifiableSearch.argument_poly) hG
  let F := fun s => witnessPost W.length (tup [s,H s])
  refine ⟨F,OracleComputations.inFP_post i _ _ (OracleComputations.inFP_retain i H hH)
    (witnessPost_poly W.length),?_⟩
  intro x y
  have hh := (hGspec (tup [x,y])).symm.trans (pair_mem_relation W.test x y)
  simpa [F,witnessPost,H,VerifiableSearch.argument,field,TupleCodec.decode_tup,ValidWitness] using
    and_congr (Iff.rfl : y.length=W.length.eval x.length ↔ y.length=W.length.eval x.length) hh

def positiveArgs (r : ℕ → ℕ) (s : Word) : List Word :=
  (List.range (blocks r s).length).map (fun j => tup [(blocks r s).getD j [],(candidates s).getD j []])
def negativeArgs {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (r : ℕ → ℕ) (s : Word) : List Word :=
  (List.range (blocks r s).length).map (fun j => tup [(blocks r s).getD j [],
    AuxiliaryValidity.certificate N (parts s).1 ((blocks r s).getD j []) (parts s).2.2 j])
def checks (r : ℕ → ℕ) (s l d : Word) : Bool :=
  (List.range (blocks r s).length).all (fun j => (field l j).headD false || (field d j).headD false)
def post {i : ℕ} {L : Language} (W : WitnessPresentation i L) (r : ℕ → ℕ) (s : Word) : Word :=
  let input := field s 0
  let bits := field s 1
  [decide (CertifiedGame.triple input=input) &&
    (if (blockInput r (parts input).1).isSome then
      (decodeTuple (parts input).2.1).isSome && (AuxiliaryTestData.shape W r input &&
        checks r input (field bits 0) (field bits 1))
     else decide ((parts input).2.1=[]))]

theorem positiveArgs_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ComputableTidilyInPolyTime (positiveArgs r) encBits (encList encBits) := by
  have hb := blocks_poly r hr
  have hc := candidates_poly
  unfold positiveArgs
  apply ComputableTidilyInPolyTime.mapWithInput
    (ComputableTidilyInPolyTime.range.comp ((ComputableTidilyInPolyTime.length_list encBits).comp hb))
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem negativeArgs_poly {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ)
    (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ComputableTidilyInPolyTime (negativeArgs N r) encBits (encList encBits) := by
  have hb := blocks_poly r hr
  have hp := parts_poly
  have hv := AuxiliaryValidity.certificate_poly N
  unfold negativeArgs
  apply ComputableTidilyInPolyTime.mapWithInput
    (ComputableTidilyInPolyTime.range.comp ((ComputableTidilyInPolyTime.length_list encBits).comp hb))
  apply TupleCodec.encode_poly.comp
  fun_prop
theorem checks_poly (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    ComputableTidilyInPolyTime (fun p : Word × Word × Word => checks r p.1 p.2.1 p.2.2)
      (encPair encBits (encPair encBits encBits)) encBool := by
  have hb := blocks_poly r hr
  have hd := TupleCodec.decoder_poly.tidy
  have hbit := ComputableTidilyInPolyTime.headD (encA := encBool) (encL := encBits) false
  unfold checks field
  apply ComputableTidilyInPolyTime.allWithInput
    (ComputableTidilyInPolyTime.range.comp ((ComputableTidilyInPolyTime.length_list encBits).comp
      (hb.comp (ComputableTidilyInPolyTime.fst encBits (encPair encBits encBits)))))
  apply ComputableTidilyInPolyTime.bool_or.comp (g := fun p : (Word × Word × Word) × ℕ =>
    (((TupleCodec.decodeTuple p.1.2.1).getD p.2 []).headD false,
      ((TupleCodec.decodeTuple p.1.2.2).getD p.2 []).headD false))
  apply ComputableTidilyInPolyTime.prod
  · apply hbit.comp (g := fun p : (Word × Word × Word) × ℕ => (TupleCodec.decodeTuple p.1.2.1).getD p.2 [])
    apply (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
      (g := fun p : (Word × Word × Word) × ℕ => (TupleCodec.decodeTuple p.1.2.1,p.2))
    fun_prop
  · apply hbit.comp (g := fun p : (Word × Word × Word) × ℕ => (TupleCodec.decodeTuple p.1.2.2).getD p.2 [])
    apply (ComputableTidilyInPolyTime.listGetD (encA := encBits) (encL := encList encBits) []).comp
      (g := fun p : (Word × Word × Word) × ℕ => (TupleCodec.decodeTuple p.1.2.2,p.2))
    fun_prop
theorem post_poly {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (r : ℕ → ℕ) (hr : PolyTimeLength r) : ComputableTidilyInPolyTime (post W r) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hp := parts_poly.comp h0
  have hb := (AuxiliaryData.blockInput_poly r hr).comp hp.fst'
  have hd := AuxiliaryData.decode_poly.comp hp.snd'.fst'
  have hs := (AuxiliaryTestData.shape_poly W r hr).comp h0
  have hc := (checks_poly r hr).comp (g := fun s : Word => (field s 0,field (field s 1) 0,field (field s 1) 1)) (by fun_prop)
  have ht := (CertifiedGame.triple_poly.comp h0).decide_eq' h0
  unfold post
  apply ComputableTidilyInPolyTime.bitsCons
  · apply ComputableTidilyInPolyTime.bool_and' ht
    apply hb.optionIsSome.cond
    · exact hd.optionIsSome.bool_and' (hs.bool_and' hc)
    · exact hp.snd'.fst'.decide_eq' (ComputableTidilyInPolyTime.const [])
  · exact ComputableTidilyInPolyTime.const []

theorem positive_get (r : ℕ → ℕ) (F : Word → Word) (s : Word) (j : ℕ) (hj : j<(blocks r s).length) :
    field (tup ((positiveArgs r s).map F)) j=F (tup [(blocks r s).getD j [],(candidates s).getD j []]) := by
  simp only [field,TupleCodec.decode_tup]
  rw [List.getD_eq_getElem _ _ (by simp [positiveArgs]; exact hj)]
  simp [positiveArgs]
theorem negative_get {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ)
    (r : ℕ → ℕ) (G : Word → Word) (s : Word) (j : ℕ) (hj : j<(blocks r s).length) :
    field (tup ((negativeArgs N r s).map G)) j=G (tup [(blocks r s).getD j [],
      AuxiliaryValidity.certificate N (parts s).1 ((blocks r s).getD j []) (parts s).2.2 j]) := by
  simp only [field,TupleCodec.decode_tup]
  rw [List.getD_eq_getElem _ _ (by simp [negativeArgs]; exact hj)]
  simp [negativeArgs]
theorem checks_eq {i : ℕ} {L : Language} (N : WitnessPresentation i Lᶜ) (r : ℕ → ℕ)
    (F G : Word → Word) (s : Word) :
    checks r s (tup ((positiveArgs r s).map F)) (tup ((negativeArgs N r s).map G))=
      AuxiliaryValidity.checks N r (fun p => (F (tup [p.1,p.2])).headD false)
        (fun p => (G (tup [p.1,p.2])).headD false) s := by
  apply Bool.eq_iff_iff.mpr
  simp only [checks,AuxiliaryValidity.checks,List.all_eq_true,List.mem_range]
  apply forall_congr'
  intro j
  by_cases hj : j<(blocks r s).length
  · simp only [hj,forall_const,positive_get r F s j hj,negative_get N r G s j hj]
  · simp [hj]
theorem post_eq_cpu {i : ℕ} {L : Language} (W : WitnessPresentation i L) (N : WitnessPresentation i Lᶜ)
    (r : ℕ → ℕ) (F G : Word → Word) (s : Word) :
    post W r (tup [s,tup [tup ((positiveArgs r s).map F),tup ((negativeArgs N r s).map G)]])=
      AuxiliaryValidity.cpu W N r (fun p => (F (tup [p.1,p.2])).headD false)
        (fun p => (G (tup [p.1,p.2])).headD false) s := by
  simp only [post,field,TupleCodec.decode_tup,List.getD_cons_zero,List.getD_cons_succ]
  rw [checks_eq N r F G s]
  rfl

theorem efficient {i : ℕ} {L : Language} (W : WitnessPresentation i L) (N : WitnessPresentation i Lᶜ)
    (r : ℕ → ℕ) (hr : PolyTimeLength r) :
    {s | ∃ x y v,s=tup [x,y,v] ∧ AuxiliaryValidity.test W N r x y v}∈Delta i := by
  obtain ⟨F,hF,hFspec⟩ := witness_uniform i L W
  obtain ⟨G,hG,hGspec⟩ := witness_uniform i Lᶜ N
  let left := fun s => tup ((positiveArgs r s).map F)
  let right := fun s => tup ((negativeArgs N r s).map G)
  have hl : InFP i left := by
    have hm := OracleWordMap.uniform i F hF
    have hc := OracleComputations.inFP_compose i _ _
      (pure_inFP i _ (TupleCodec.encode_poly.comp (positiveArgs_poly r hr))) hm
    simpa [TupleCodec.decode_tup] using hc
  have hd : InFP i right := by
    have hm := OracleWordMap.uniform i G hG
    have hc := OracleComputations.inFP_compose i _ _
      (pure_inFP i _ (TupleCodec.encode_poly.comp (negativeArgs_poly N r hr))) hm
    simpa [TupleCodec.decode_tup] using hc
  let pair := fun s => tup [left s,right s]
  have hp := OracleProducts.pair_inFP i left right hl hd
  let H := fun s => post W r (tup [s,pair s])
  have hH := OracleComputations.inFP_post i _ (post W r)
    (OracleComputations.inFP_retain i pair hp) (post_poly W r hr)
  have heq (s : Word) : H s=AuxiliaryValidity.cpu W N r
      (fun p => (F (tup [p.1,p.2])).headD false) (fun p => (G (tup [p.1,p.2])).headD false) s :=
    post_eq_cpu W N r F G s
  apply (delta_iff_uniform_boolean i _).mpr
  refine ⟨H,hH,?_⟩
  intro s
  constructor
  · rintro ⟨x,y,v,rfl,h⟩
    rw [heq]
    exact (AuxiliaryValidity.cpu_encoded W N r _ _ hFspec hGspec x y v).mpr h
  · intro h
    rw [heq] at h
    have ht : CertifiedGame.triple s=s := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hh : (AuxiliaryValidity.cpu W N r (fun p => (F (tup [p.1,p.2])).headD false)
        (fun p => (G (tup [p.1,p.2])).headD false) (tup [field s 0,field s 1,field s 2])).headD false=true := by
      change (AuxiliaryValidity.cpu W N r _ _ (CertifiedGame.triple s)).headD false=true
      rwa [ht]
    exact ⟨_,_,_,ht.symm,(AuxiliaryValidity.cpu_encoded W N r _ _ hFspec hGspec _ _ _).mp hh⟩

end StudentTeacher976.Adaptivity.AuxiliaryValidityOracle
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.WitnessTupleDiagonal
open QAdvFew.PoQOracle

theorem repeated_tuple {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (x y : Word) (k : ℕ) (hk : 0<k) :
    TupleRelation W (List.replicate k x) (List.replicate k y) ↔
      y.length=W.length.eval x.length ∧ (x∈L → ValidWitness W x y) := by
  constructor
  · intro h
    have hzero : 0<(List.replicate k x).length := by simpa using hk
    have hlen := h.2.1 0 hzero
    rw [List.getD_replicate y hk,List.getD_replicate x hk] at hlen
    refine ⟨hlen,?_⟩
    intro hx
    have hv := h.2.2 0 hzero
    rw [List.getD_replicate y hk,List.getD_replicate x hk] at hv
    exact hv ((W.represents x).mp hx)
  · rintro ⟨hlen,hvalid⟩
    refine ⟨by simp,?_,?_⟩
    · intro j hj
      have hjk : j<k := by simpa using hj
      rw [List.getD_replicate y hjk,List.getD_replicate x hjk]
      exact hlen
    · intro j hj hw
      have hjk : j<k := by simpa using hj
      rw [List.getD_replicate x hjk] at hw
      rw [List.getD_replicate y hjk,List.getD_replicate x hjk]
      exact hvalid ((W.represents x).mpr hw)

theorem raw_repeated_tuple {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (x y : Word) (hx : 0<x.length)
    (k : ℕ) (hk : 0<k) (hfixed : k=resource r (x.length*k)) :
    auxiliaryRelation W r (List.replicate k x).flatten (tup (List.replicate k y)) ↔
      y.length=W.length.eval x.length ∧ (x∈L → ValidWitness W x y) := by
  have hshape : TupleShape x.length k (List.replicate k x) := by
    refine ⟨by simp,?_⟩
    intro a ha
    have he : a=x := (List.mem_replicate.mp ha).2
    rw [he]
  have hblock := ((raw_block_decoder_complete_specification r).1 _ _ hx hk hfixed _ hshape).2
  rw [auxiliaryRelation,hblock]
  have he : (∃ Y,tup (List.replicate k y)=tup Y ∧ TupleRelation W (List.replicate k x) Y) ↔
      TupleRelation W (List.replicate k x) (List.replicate k y) := by
    constructor
    · rintro ⟨Y,hy,hY⟩
      have hd := congrArg TupleCodec.decodeTuple hy
      simp only [TupleCodec.decode_tup] at hd
      rwa [←hd] at hY
    · exact fun h => ⟨_,rfl,h⟩
  exact he.trans (repeated_tuple W x y k hk)

theorem negative_input_detection {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (x y : Word) (hx : 0<x.length)
    (k : ℕ) (hk : 0<k) (hfixed : k=resource r (x.length*k))
    (hy : y.length=W.length.eval x.length) :
    x∉L ↔ auxiliaryRelation W r (List.replicate k x).flatten (tup (List.replicate k y)) ∧
      ¬ ValidWitness W x y := by
  rw [raw_repeated_tuple W r x y hx k hk hfixed]
  constructor
  · intro hn
    refine ⟨⟨hy,fun h => (hn h).elim⟩,?_⟩
    intro hv
    exact hn ((W.represents x).mpr ⟨y,hv⟩)
  · rintro ⟨⟨_,himp⟩,hbad⟩ hxL
    exact hbad (himp hxL)
end StudentTeacher976.Adaptivity.WitnessTupleDiagonal
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.WitnessTupleGraphDiagnostic
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)

def defaultWord (c : Polynomial ℕ) (x : Word) : Word := List.replicate (c.eval x.length) false
def diagonalCode (c : Polynomial ℕ) (p : ℕ→ℕ) (x : Word) : Word :=
  tup [(List.replicate (p x.length) x).flatten,tup (List.replicate (p x.length) (defaultWord c x))]
def queryBatch (c : Polynomial ℕ) (p : ℕ→ℕ) (x : Word) : List Word :=
  [false::diagonalCode c p x,true::tup [x,defaultWord c x]]
def flag (e : Bool) (s : Word) : Word :=
  [if (field s 0).isEmpty then e else (field s 1).headD false && (field s 1).tail.headD false]

theorem default_poly (c : Polynomial ℕ) : ComputableTidilyInPolyTime (defaultWord c) encBits encBits := by
  unfold defaultWord
  apply (bits_encList_polyTime encBool).2.tidy.comp
  apply ComputableTidilyInPolyTime.replicate
  · exact (ComputableTidilyInPolyTime.unary_eval c).comp ComputableTidilyInPolyTime.length_bits
  · exact ComputableTidilyInPolyTime.const false

theorem diagonal_poly (c : Polynomial ℕ) (p : ℕ→ℕ) (hp : PolyTimeLength p) :
    ComputableTidilyInPolyTime (diagonalCode c p) encBits encBits := by
  have hn := length_function_pure p hp
  have hxs : ComputableTidilyInPolyTime (fun x : Word => List.replicate (p x.length) x)
      encBits (encList encBits) :=
    ComputableTidilyInPolyTime.replicate hn ComputableTidilyInPolyTime.id'
  have hys : ComputableTidilyInPolyTime (fun x : Word => List.replicate (p x.length) (defaultWord c x))
      encBits (encList encBits) := ComputableTidilyInPolyTime.replicate hn (default_poly c)
  have hx := ComputableTidilyInPolyTime.bitsFlatten hxs
  have hy := TupleCodec.encode_poly.comp hys
  unfold diagonalCode
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem batch_poly (c : Polynomial ℕ) (p : ℕ→ℕ) (hp : PolyTimeLength p) :
    ComputableTidilyInPolyTime (fun x => tup (queryBatch c p x)) encBits encBits := by
  have hd := diagonal_poly c p hp
  have hw := default_poly c
  have he : ComputableTidilyInPolyTime (fun x : Word => tup [x,defaultWord c x]) encBits encBits := by
    apply TupleCodec.encode_poly.comp
    fun_prop
  have h0 := ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.const false) hd
  have h1 := ComputableTidilyInPolyTime.bitsCons (ComputableTidilyInPolyTime.const true) he
  unfold queryBatch
  apply TupleCodec.encode_poly.comp
  fun_prop

theorem flag_poly (e : Bool) : ComputableTidilyInPolyTime (flag e) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  unfold flag
  apply ComputableTidilyInPolyTime.bitsCons
  · fun_prop
  · exact ComputableTidilyInPolyTime.const []

theorem flag_encoded (e b₀ b₁ : Bool) (x : Word) :
    (flag e (tup [x,[b₀,b₁]])).headD false=true ↔
      if x=[] then e=true else b₀=true ∧ b₁=true := by
  cases x <;> simp [flag,field,TupleCodec.decode_tup]

theorem head_mono {a b : Word}
    (h : List.Forall₂ (fun u v : Bool => u=true → v=true) a b) :
    a.headD false=true → b.headD false=true := by
  cases h with
  | nil => simp
  | cons hab ht => exact hab

theorem flag_mono (e : Bool) (x a b : Word)
    (h : List.Forall₂ (fun u v : Bool => u=true → v=true) a b) :
    (flag e (tup [x,a])).headD false=true → (flag e (tup [x,b])).headD false=true := by
  have ht : List.Forall₂ (fun u v : Bool => u=true → v=true) a.tail b.tail := by
    cases h with
    | nil => exact .nil
    | cons hab ht => exact ht
  have hh := head_mono h
  have htail := head_mono ht
  cases x <;> simp only [flag,field,TupleCodec.decode_tup,List.getD_cons_zero,
    List.getD_cons_succ,List.headD_cons,List.isEmpty_nil,List.isEmpty_cons,
    Bool.false_eq_true,↓reduceIte,Bool.and_eq_true_iff]
  · exact id
  · exact fun ha => ⟨hh ha.1,htail ha.2⟩

theorem delta_next (i : ℕ) (S : Language) (hS : S∈Delta i) : S∈Sigma (i+1) := by
  obtain ⟨O,M,p,hO,hhalt,hM⟩ := hS
  have he : S={x : Word | M.result O x (p.eval x.length)=some true} := by
    ext x
    exact hM x
  rw [he]
  exact clocked_oracle_language_in_next_level i O hO M p

theorem pair_mem (T : Word→Word→Prop) (x y : Word) :
    (∃ a b,tup [x,y]=tup [a,b] ∧ T a b) ↔ T x y := by
  constructor
  · rintro ⟨a,b,he,h⟩
    have hd := congrArg TupleCodec.decodeTuple he
    simp only [TupleCodec.decode_tup,List.cons.injEq,and_true] at hd
    obtain ⟨rfl,rfl⟩ := hd
    exact h
  · exact fun h => ⟨x,y,rfl,h⟩

theorem complement_of_positive_graph {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (r p : ℕ→ℕ) (hp : PolyTimeLength p)
    (hpos : ∀ n,0<n → 0<p n)
    (hfixed : ∀ n,0<n → p n=resource r (n*p n))
    (hgraph : ({s : Word | ∃ x y,s=tup [x,y] ∧ auxiliaryRelation W r x y} : Language)∈Sigma (i+1)) :
    Lᶜ∈Sigma (i+1) := by
  classical
  let G : Language := {s | ∃ x y,s=tup [x,y] ∧ auxiliaryRelation W r x y}
  let V : Language := {s | ∃ x y,s=tup [x,y] ∧ W.test x y}
  have hnV : Vᶜ∈Sigma (i+1) := delta_next i Vᶜ (delta_boolean_closure i V V W.efficient W.efficient).1
  let J : Language := {w | if w.headD false then w.tail∈Vᶜ else w.tail∈G}
  have hJ : J∈Sigma (i+1) := sigma_oracle_tagged_join (i+1) G Vᶜ hgraph hnV
  let e := decide ([]∉L)
  have hs := sigma_monotone_uniform_query_aggregation i J hJ (queryBatch W.length p)
    (pure_inFP i _ (batch_poly W.length p hp)) (flag e) (pure_inFP i _ (flag_poly e))
    (fun x a b _ _ hab => flag_mono e x a b hab)
  have hq0 (x : Word) : false::diagonalCode W.length p x∈J ↔
      auxiliaryRelation W r (List.replicate (p x.length) x).flatten
        (tup (List.replicate (p x.length) (defaultWord W.length x))) := by
    change diagonalCode W.length p x∈G ↔ _
    exact pair_mem (auxiliaryRelation W r) _ _
  have hq1 (x : Word) : true::tup [x,defaultWord W.length x]∈J ↔
      ¬ W.test x (defaultWord W.length x) := by
    change (¬tup [x,defaultWord W.length x]∈V) ↔ _
    exact not_congr (pair_mem W.test _ _)
  have hc (x : Word) (hx : x≠[]) :
      (false::diagonalCode W.length p x∈J ∧ true::tup [x,defaultWord W.length x]∈J) ↔ x∉L := by
    rw [hq0,hq1]
    have hlen : (defaultWord W.length x).length=W.length.eval x.length := by simp [defaultWord]
    have hnonempty : 0<x.length := List.length_pos_iff.mpr hx
    have h := WitnessTupleDiagonal.negative_input_detection W r x (defaultWord W.length x)
      hnonempty (p x.length) (hpos _ hnonempty) (hfixed _ hnonempty) hlen
    simpa only [ValidWitness,hlen,true_and] using h.symm
  have heq : {x : Word | ∃ bs : Word,
      List.Forall₂ (fun w b => b=true ↔ w∈J) (queryBatch W.length p x) bs ∧
      (flag e (tup [x,bs])).headD false=true}=Lᶜ := by
    ext x
    change (∃ bs : Word,List.Forall₂ (fun w b => b=true ↔ w∈J)
      [false::diagonalCode W.length p x,true::tup [x,defaultWord W.length x]] bs ∧
      (flag e (tup [x,bs])).headD false=true) ↔ x∉L
    constructor
    · rintro ⟨bs,hbs,hflag⟩
      cases hbs with
      | cons h0 ht =>
        cases ht with
        | cons h1 hn =>
          cases hn
          rw [flag_encoded] at hflag
          by_cases hx : x=[]
          · subst x
            simpa [e] using hflag
          · rw [if_neg hx] at hflag
            exact (hc x hx).mp ⟨h0.mp hflag.1,h1.mp hflag.2⟩
    · intro hxL
      let b0 := decide (false::diagonalCode W.length p x∈J)
      let b1 := decide (true::tup [x,defaultWord W.length x]∈J)
      refine ⟨[b0,b1],.cons (by simp [b0]) (.cons (by simp [b1]) .nil),?_⟩
      rw [flag_encoded]
      by_cases hx : x=[]
      · subst x
        simpa [e] using hxL
      · rw [if_neg hx]
        have h := (hc x hx).mpr hxL
        simpa only [b0,b1,decide_eq_true_eq] using h
  rwa [heq] at hs

theorem complement_of_positive_graph_admissible {i : ℕ} {L : Language}
    (W : WitnessPresentation i L) (r : ℕ→ℕ) (hr : AdmissibleRounds r)
    (hgraph : ({s : Word | ∃ x y,s=tup [x,y] ∧ auxiliaryRelation W r x y} : Language)∈Sigma (i+1)) :
    Lᶜ∈Sigma (i+1) := by
  obtain ⟨ε,hε,hbound⟩ := hr.2.2.2
  obtain ⟨d,p,m,u,hp,hm,hu,hb,hpm,hmm,huf,hinv,hfix,hunb⟩ :=
    uniformly_invertible_exact_input_size_conversion r hr.1 hr.2.1 ε hε hbound
  apply complement_of_positive_graph W r p hp
  · intro n hn
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hb n).1
  · intro n hn
    have hpn : 0<p n := Nat.lt_of_lt_of_le Nat.zero_lt_one (hb n).1
    have hnk : 1≤n*p n := Nat.mul_pos hn hpn
    calc
      p n=r (m n) := (hfix n hn).2.1
      _=r (n*p n) := congrArg r (hb n).2.2
      _=resource r (n*p n) := by simp only [resource,Nat.max_eq_right hnk]
  · exact hgraph


theorem positive_graph_iff_complement {i : ℕ} {L : Language}
    (W : WitnessPresentation i L) (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    (({s : Word | ∃ x y,s=tup [x,y] ∧ auxiliaryRelation W r x y} : Language)∈Sigma (i+1)) ↔
      Lᶜ∈Sigma (i+1) := by
  constructor
  · exact complement_of_positive_graph_admissible W r hr
  · intro hcomp
    obtain ⟨N⟩ := sigma_witness_presentation i Lᶜ hcomp
    exact exact_positive_certificates_imply_sigma_graph (auxiliaryRelation W r) (AuxiliaryValidity.bound N)
      (AuxiliaryValidity.test W N r) (AuxiliaryValidityOracle.efficient W N r hr.1)
      (AuxiliaryValidity.represents W N r)

end StudentTeacher976.Adaptivity.WitnessTupleGraphDiagnostic
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language}
    (W : WitnessPresentation i L) (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    (({s : Word | ∃ x y,s=tup [x,y] ∧ auxiliaryRelation W r x y} : Language)∈StudentTeacher976.Adaptivity.Sigma (i+1)) ↔
      Lᶜ∈StudentTeacher976.Adaptivity.Sigma (i+1) := WitnessTupleGraphDiagnostic.positive_graph_iff_complement W r hr
end
