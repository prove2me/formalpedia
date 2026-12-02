-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.uniform_auxiliary_candidate_pool_consolidation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T10:23:16.54166+00:00
-- url     : https://prove2.me/submissions/64dd2551-2da5-4c40-97a1-04a92a1aabf8

import Definitions.hex_d5.hex_d6.Def_StudentTeacher976_Adaptivity_Auxiliary
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_08.hex_ca.Thm_StudentTeacher976_Adaptivity_uniform_witness_batch_normalization_processor
import Theorems.hex_3d.hex_6d.Thm_StudentTeacher976_Adaptivity_uniform_raw_block_codec_at_exact_fixed_points
import Theorems.hex_0f.hex_18.Thm_StudentTeacher976_Adaptivity_uniform_oracle_function_composition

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
namespace StudentTeacher976.Adaptivity.NormalizationSemantic

 def pool (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) (j : ℕ) : List Word :=
   (H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Z => Z.getD j [])
 noncomputable def selected {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (pool : List Word) (fallback : Word) : Word := by
   classical
   exact (pool.find? fun w => decide (ValidWitness W a w)).getD fallback
 noncomputable def row {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) : List Word :=
   Y.mapIdx fun j y => selected W (X.getD j []) (pool f X t H j) y
 theorem normalize_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
     normalize W f X t H = (f X t H).map (row W f X t H) := rfl
 theorem selected_cases {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word) :
     selected W a l fallback = fallback ∨ ValidWitness W a (selected W a l fallback) := by
   classical
   unfold selected
   cases hh : l.find? (fun w => decide (ValidWitness W a w)) with
   | none => exact Or.inl rfl
   | some w =>
     right
     simpa only [Option.getD_some] using (show ValidWitness W a w by simpa using List.find?_some hh)
 theorem selected_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word)
     (h : ∃ w ∈ l, ValidWitness W a w) : ValidWitness W a (selected W a l fallback) := by
   classical
   have hs : (l.find? (fun w => decide (ValidWitness W a w))).isSome := by simpa [List.find?_isSome] using h
   obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
   unfold selected
   rw [hw]
   simpa using List.find?_some hw
 theorem row_length {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) :
     (row W f X t H Y).length = Y.length := by simp [row]
 theorem row_getD {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) (j : ℕ) (hj : j < Y.length) :
     (row W f X t H Y).getD j [] = selected W (X.getD j []) (pool f X t H j) (Y.getD j []) := by
   rw [List.getD_eq_getElem _ _ (by simpa only [row_length] using hj),List.getD_eq_getElem Y [] hj]
   simp [row]

end StudentTeacher976.Adaptivity.NormalizationSemantic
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
namespace StudentTeacher976.Adaptivity.AuxiliaryCandidateMerger
open QAdvFew.PoQOracle Turing.MultiTapeTM
open AdviceTeacherData (field field_poly)
open NormalizationSemantic

def zeroWord (c : Polynomial ℕ) (x : Word) : Word := List.replicate (c.eval x.length) false
def zeroRow (c : Polynomial ℕ) (X : List Word) : List Word := X.map (zeroWord c)
def blocks (D : Word→Option (List Word)) (s : Word) : List Word := (D (field s 0)).getD []
def rows (c : Polynomial ℕ) (D : Word→Option (List Word)) (s : Word) : List (List Word) :=
  zeroRow c (blocks D s) :: (TupleCodec.decodeTuple (field s 1)).map TupleCodec.decodeTuple

def prepare (c : Polynomial ℕ) (D : Word→Option (List Word)) (s : Word) : Word :=
  tup [tup (blocks D s),tup ((rows c D s).map tup),tup []]

theorem zeroWord_poly (c : Polynomial ℕ) :
    ComputableTidilyInPolyTime (zeroWord c) encBits encBits := by
  unfold zeroWord
  apply (bits_encList_polyTime encBool).2.tidy.comp
  exact ComputableTidilyInPolyTime.replicate
    ((ComputableTidilyInPolyTime.unary_eval c).comp ComputableTidilyInPolyTime.length_bits)
    (ComputableTidilyInPolyTime.const false)

theorem prepare_poly (c : Polynomial ℕ) (D : Word→Option (List Word))
    (hD : ComputableTidilyInPolyTime D encBits (encOption (encList encBits))) :
    ComputableTidilyInPolyTime (prepare c D) encBits encBits := by
  have h0 := field_poly 0
  have h1 := field_poly 1
  have hx : ComputableTidilyInPolyTime (blocks D) encBits (encList encBits) := by
    unfold blocks
    exact ComputableTidilyInPolyTime.optionGetDWithInput (hD.comp h0) (ComputableTidilyInPolyTime.const [])
  have hz : ComputableTidilyInPolyTime (fun s => zeroRow c (blocks D s)) encBits (encList encBits) :=
    (zeroWord_poly c).map.comp hx
  have hother := TupleCodec.decoder_poly.tidy.map.comp (TupleCodec.decoder_poly.tidy.comp h1)
  have hr : ComputableTidilyInPolyTime (rows c D) encBits (encList (encList encBits)) := hz.cons' hother
  have hrows := TupleCodec.encode_poly.comp (TupleCodec.encode_poly.map.comp hr)
  have hblocks := TupleCodec.encode_poly.comp hx
  unfold prepare
  exact TupleCodec.encode_poly.comp (hblocks.cons' (hrows.cons' ((ComputableTidilyInPolyTime.const (tup [])).cons'
    (ComputableTidilyInPolyTime.const []))))

theorem row_relation {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (C : List (List Word)) (hgood : ∃ Y∈C,TupleRelation W X Y) :
    TupleRelation W X
      (row W (fun _ _ _ => zeroRow W.length X :: C) X 0 [] (zeroRow W.length X)) := by
  let f : TupleStudent := fun _ _ _ => zeroRow W.length X :: C
  let Z := row W f X 0 [] (zeroRow W.length X)
  have hlen : Z.length=X.length := by simp [Z,row_length,zeroRow]
  have hdefault (j : ℕ) (hj : j<X.length) :
      (zeroRow W.length X).getD j []=zeroWord W.length (X.getD j []) := by
    rw [List.getD_eq_getElem _ _ (by simpa [zeroRow] using hj)]
    simp only [zeroRow,List.getElem_map,List.getD_eq_getElem _ _ hj]
  have hget (j : ℕ) (hj : j<X.length) : Z.getD j []=
      selected W (X.getD j []) (pool f X 0 [] j) ((zeroRow W.length X).getD j []) :=
    row_getD W f X 0 [] _ j (by simpa [zeroRow] using hj)
  refine ⟨hlen,?_,?_⟩
  · intro j hj
    change (Z.getD j []).length=_
    rw [hget j hj]
    rcases selected_cases W (X.getD j []) (pool f X 0 [] j) ((zeroRow W.length X).getD j []) with he | hv
    · rw [he,hdefault j hj]
      simp [zeroWord]
    · exact hv.1
  · intro j hj hw
    change ValidWitness W (X.getD j []) (Z.getD j [])
    rw [hget j hj]
    apply selected_valid
    obtain ⟨Y,hY,hYR⟩ := hgood
    refine ⟨Y.getD j [],?_,hYR.2.2 j hj hw⟩
    change Y.getD j []∈([] : List Word) ++ ((zeroRow W.length X :: C).map fun Y => Y.getD j [])
    exact List.mem_append_right _ (List.mem_map.mpr ⟨Y,List.mem_cons_of_mem _ hY,rfl⟩)

theorem merger (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : PolyTimeLength r) :
    ∃ M : Word→Word,InFP i M ∧ ∀ (x : Word) (B : List Word),
      (∃ y∈B,auxiliaryRelation W r x y) → auxiliaryRelation W r x (M (tup [x,tup B])) := by
  obtain ⟨E,D,hE,hD,hEs,hDs,hforward,hbackward⟩ := uniform_raw_block_codec_at_exact_fixed_points r hr
  obtain ⟨N,hN,hNs⟩ := uniform_witness_batch_normalization_processor i L W
  let M := fun s => field (N (prepare W.length D s)) 0
  have hM : InFP i M := uniform_oracle_function_composition i _ (fun s => field s 0)
    (uniform_oracle_function_composition i (prepare W.length D) N (pure_inFP i _ (prepare_poly W.length D hD)) hN)
    (pure_inFP i _ (field_poly 0))
  have hcalc (X : List Word) (C : List (List Word)) :
      field (N (tup [tup X,tup ((zeroRow W.length X :: C).map tup),tup []])) 0=
      tup (row W (fun _ _ _ => zeroRow W.length X :: C) X 0 [] (zeroRow W.length X)) := by
    have hn := hNs X (zeroRow W.length X :: C) []
    simp only [List.map_nil] at hn
    rw [hn]
    simp only [normalize_eq,List.map_cons,field,TupleCodec.decode_tup,List.getD_cons_zero]
  refine ⟨M,hM,?_⟩
  intro x B hgood
  have hprep : prepare W.length D (tup [x,tup B])=
      tup [tup ((blockInput r x).getD []),
        tup ((zeroRow W.length ((blockInput r x).getD []) :: B.map TupleCodec.decodeTuple).map tup),tup []] := by
    simp [prepare,rows,blocks,field,TupleCodec.decode_tup,hDs]
  change auxiliaryRelation W r x (field (N (prepare W.length D (tup [x,tup B]))) 0)
  rw [hprep,hcalc]
  cases hx : blockInput r x with
  | none =>
    have hz : row W (fun _ _ _ => zeroRow W.length [] :: B.map TupleCodec.decodeTuple) [] 0 []
        (zeroRow W.length [])=[] := by
      apply List.length_eq_zero_iff.mp
      simp [row_length,zeroRow]
    simp only [auxiliaryRelation,hx,Option.getD_none]
    rw [hz]
    rfl
  | some X =>
    simp only [auxiliaryRelation,hx,Option.getD_some]
    obtain ⟨y,hy,hRy⟩ := hgood
    simp only [auxiliaryRelation,hx] at hRy
    obtain ⟨Y,hY,hYR⟩ := hRy
    refine ⟨_,rfl,row_relation W X (B.map TupleCodec.decodeTuple) ?_⟩
    refine ⟨Y,List.mem_map.mpr ⟨y,hy,?_⟩,hYR⟩
    rw [hY,TupleCodec.decode_tup]
end StudentTeacher976.Adaptivity.AuxiliaryCandidateMerger
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r : ℕ→ℕ) (hr : PolyTimeLength r) :
    ∃ M : Word→Word,InFP i M ∧ ∀ (x : Word) (B : List Word),
      (∃ y∈B,auxiliaryRelation W r x y) → auxiliaryRelation W r x (M (tup [x,tup B])) := AuxiliaryCandidateMerger.merger i L W r hr
end
