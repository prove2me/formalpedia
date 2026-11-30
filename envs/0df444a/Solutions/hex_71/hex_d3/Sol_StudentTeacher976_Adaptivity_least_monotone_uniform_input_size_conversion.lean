-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.least_monotone_uniform_input_size_conversion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T06:00:06.801114+00:00
-- url     : https://prove2.me/submissions/91cf40ae-92d0-4af8-b68f-cdd775b08b58

import Theorems.hex_44.hex_16.Thm_StudentTeacher976_Adaptivity_polynomial_conversion_fixed_points
import Theorems.hex_fe.hex_66.Thm_StudentTeacher976_Adaptivity_base_oracle_elimination
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f5.hex_e9.Def_QAdvFew_PoQOracle_tup
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_63.hex_4e.Thm_StudentTeacher976_Adaptivity_bounded_monotone_conversion_crossing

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
namespace StudentTeacher976.Adaptivity.UniformFixedPoints
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem numerical_poly (g : ℕ → ℕ) (hg : PolyTimeLength g) :
    ComputableTidilyInPolyTime g encUnary encUnary := by
  have hword : ComputableTidilyInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits := by
    convert ComputableTidilyInPolyTime.encode encUnary using 1
    funext n
    exact (encUnary_apply n).symm
  have h := (length_function_pure g hg).comp hword
  simpa only [Function.comp_def,List.length_replicate] using h

def choose (g : ℕ → ℕ) (d n : ℕ) : ℕ :=
  (scanFixedPoint g n ((n+1)^d)).getD 1

theorem choose_poly (g : ℕ → ℕ) (hg : PolyTimeLength g) (d : ℕ) :
    ComputableTidilyInPolyTime (choose g d) encUnary encUnary := by
  have hgp := numerical_poly g hg
  have hl : ComputableTidilyInPolyTime (fun n : ℕ => List.range ((n+1)^d+1)) encUnary (encList encUnary) := by
    fun_prop
  have ht : ComputableTidilyInPolyTime (fun p : ℕ × ℕ => decide (0 < p.2 ∧ p.2=g (p.1*p.2)))
      (encPair encUnary encUnary) encBool := by
    fun_prop
  have hf := ComputableTidilyInPolyTime.findWithInput
    (test := fun n k => decide (0 < k ∧ k=g (n*k))) hl ht
  unfold choose scanFixedPoint
  convert (ComputableTidilyInPolyTime.optionElimWithInput hf (ComputableTidilyInPolyTime.const 1)
    (body := fun (_ : ℕ) k => k) (ComputableTidilyInPolyTime.snd encUnary encUnary)) using 1
  funext n
  cases ((List.range ((n+1)^d+1)).find? (fun k => decide (0 < k ∧ k=g (n*k)))) <;> rfl

theorem choose_length_poly (g : ℕ → ℕ) (hg : PolyTimeLength g) (d : ℕ) :
    PolyTimeLength (choose g d) := by
  have h := ((choose_poly g hg d).comp ComputableTidilyInPolyTime.length_bits).encoded
  apply pure_inFP 0
  simpa only [encUnary_apply,Function.comp_def] using h

theorem choose_bounds (g : ℕ → ℕ) (d n : ℕ) :
    1 ≤ choose g d n ∧ choose g d n ≤ (n+1)^d := by
  have hB : 1 ≤ (n+1)^d := by
    have hpos : 0 < (n+1)^d := by positivity
    omega
  unfold choose scanFixedPoint
  cases he : (List.range ((n+1)^d+1)).find? (fun k => decide (0 < k ∧ k=g (n*k))) with
  | none => simpa using hB
  | some k =>
    have hm := List.mem_of_find?_eq_some he
    have ht := List.find?_some he
    simp only [decide_eq_true_eq] at ht
    have hk := List.mem_range.mp hm
    simp only [Option.getD_some]
    omega

theorem choose_correct (g : ℕ → ℕ) (d n : ℕ)
    (hex : ∃ k : ℕ,0 < k ∧ k ≤ (n+1)^d ∧ k=g (n*k)) :
    choose g d n=g (n*choose g d n) := by
  obtain ⟨k,hk,hkb,hkeq⟩ := hex
  have hs : ((List.range ((n+1)^d+1)).find? (fun k => decide (0 < k ∧ k=g (n*k)))).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨k,List.mem_range.mpr (by omega),decide_eq_true_eq.mpr ⟨hk,hkeq⟩⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
  have ht := List.find?_some hv
  simp only [decide_eq_true_eq] at ht
  simpa only [choose,scanFixedPoint,hv,Option.getD_some] using ht.2

theorem uniform_fixed_points (g : ℕ → ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ,0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ)^(1-ε)) :
    ∃ (d : ℕ) (p : ℕ → ℕ),PolyTimeLength p ∧
      (∀ n,1 ≤ p n ∧ p n ≤ (n+1)^d) ∧ ∀ n,0 < n → p n=g (n*p n) := by
  obtain ⟨d,hd⟩ := polynomial_conversion_fixed_points g hg ε hε hbound
  exact ⟨d,choose g d,choose_length_poly g hpoly d,choose_bounds g d,
    fun n hn => choose_correct g d n (hd n hn)⟩


theorem product_length_poly (p : ℕ → ℕ) (hp : PolyTimeLength p) :
    PolyTimeLength (fun n => n*p n) := by
  have hpnum := numerical_poly p hp
  have hmul : ComputableTidilyInPolyTime (fun n : ℕ => n*p n) encUnary encUnary := by
    fun_prop
  have h := (hmul.comp ComputableTidilyInPolyTime.length_bits).encoded
  apply pure_inFP 0
  simpa only [encUnary_apply,Function.comp_def] using h

theorem uniform_input_size_conversion (g : ℕ → ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ m : ℕ,0 < m → 1 ≤ g m ∧ (g m : ℝ) ≤ (m : ℝ)^(1-ε)) :
    ∃ (d : ℕ) (p m : ℕ → ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀ n,1 ≤ p n ∧ p n ≤ (n+1)^d ∧ m n=n*p n) ∧
      ∀ n,0 < n → p n=g (m n) := by
  obtain ⟨d,p,hp,hbounds,hfix⟩ := uniform_fixed_points g hpoly hg ε hε hbound
  exact ⟨d,p,fun n => n*p n,hp,product_length_poly p hp,
    fun n => ⟨(hbounds n).1,(hbounds n).2,rfl⟩,hfix⟩

theorem signed_gap_zero (g : ℕ → ℕ) (d n : ℕ)
    (hex : ∃ k : ℕ,0 < k ∧ k ≤ (n+1)^d ∧ k=g (n*k)) :
    sizeGap g n (choose g d n)=0 := by
  unfold sizeGap
  rw [←choose_correct g d n hex]
  exact sub_self _

end StudentTeacher976.Adaptivity.UniformFixedPoints
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.MonotoneSizeConversion

private theorem choose_le_fixed (g : ℕ→ℕ) (d n k : ℕ)
    (hex : ∃j : ℕ,0<j ∧ j≤(n+1)^d ∧ j=g (n*j))
    (hk : 0<k) (hfix : k=g (n*k)) : UniformFixedPoints.choose g d n≤k := by
  obtain ⟨j,hj,hjb,hje⟩ := hex
  have hs : ((List.range ((n+1)^d+1)).find? (fun v=>decide (0<v ∧ v=g (n*v)))).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨j,List.mem_range.mpr (by omega),decide_eq_true_eq.mpr ⟨hj,hje⟩⟩
  obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hs
  have hle : v≤k := by
    by_contra hh
    have hkv : k<v := by omega
    have hmin := (List.find?_range_eq_some.mp hv).2.2 k hkv
    have ht : decide (0<k ∧ k=g (n*k))=true := decide_eq_true_eq.mpr ⟨hk,hfix⟩
    simp only [ht,Bool.not_true,Bool.false_eq_true] at hmin
  simpa only [UniformFixedPoints.choose,scanFixedPoint,hv,Option.getD_some] using hle

/-- The source's least fixed-point scan preserves order and eventual growth. -/
theorem conversion (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := by
  obtain ⟨d,hd⟩ := polynomial_conversion_fixed_points g hg ε hε hbound
  let p := UniformFixedPoints.choose g d
  have hb : ∀n,1≤p n ∧ p n≤(n+1)^d := UniformFixedPoints.choose_bounds g d
  have hf : ∀n : ℕ,0<n → p n=g (n*p n) :=
    fun n hn=>UniformFixedPoints.choose_correct g d n (hd n hn)
  have hm : Monotone p := by
    intro n s hns
    by_cases hn : n=0
    · subst n
      have h0 : p 0=1 := by
        have hh:=hb 0
        simp only [Nat.zero_add,one_pow] at hh
        exact hh.2.antisymm hh.1
      rw [h0]
      exact (hb s).1
    · have hn : 0<n := by omega
      have hs : 0<s := by omega
      have hend : g (n*p s)≤p s := by
        calc
          g (n*p s)≤g (s*p s) := hg (Nat.mul_le_mul_right (p s) hns)
          _=p s := (hf s hs).symm
      obtain ⟨j,hj,hjb,hje⟩ := bounded_monotone_conversion_crossing g hg n (p s)
        (hbound n hn).1 (by have := (hb s).1;omega) hend
      exact (choose_le_fixed g d n j (hd n hn) hj hje).trans hjb
  have hdom : ∀n : ℕ,0<n → g n≤p n := by
    intro n hn
    rw [hf n hn]
    apply hg
    simpa using Nat.mul_le_mul_left n (hb n).1
  refine ⟨d,p,fun n=>n*p n,UniformFixedPoints.choose_length_poly g hpoly d,
    UniformFixedPoints.product_length_poly p (UniformFixedPoints.choose_length_poly g hpoly d),
    fun n=>⟨(hb n).1,(hb n).2,rfl⟩,hm,?_,fun n hn=>⟨hdom n hn,hf n hn,
      fun k hk he=>choose_le_fixed g d n k (hd n hn) hk he⟩,?_⟩
  · intro n s hns
    exact (Nat.mul_le_mul_left n (hm hns.le)).trans_lt
      (Nat.mul_lt_mul_of_pos_right hns (by have :=(hb s).1;omega))
  · intro hgrow K
    obtain ⟨N,hN⟩ := hgrow K
    refine ⟨max 1 N,?_⟩
    intro n hn
    exact (hN n (le_trans (le_max_right _ _) hn)).trans (hdom n (by omega))
end StudentTeacher976.Adaptivity.MonotoneSizeConversion
end

section
open StudentTeacher976.Adaptivity
theorem solution (g : ℕ→ℕ) (hpoly : PolyTimeLength g) (hg : Monotone g)
    (ε : ℝ) (hε : 0<ε)
    (hbound : ∀s : ℕ,0<s → 1≤g s ∧ (g s : ℝ)≤(s : ℝ)^(1-ε)) :
    ∃(d : ℕ)(p m : ℕ→ℕ),PolyTimeLength p ∧ PolyTimeLength m ∧
      (∀n,1≤p n ∧ p n≤(n+1)^d ∧ m n=n*p n) ∧
      Monotone p ∧ StrictMono m ∧
      (∀n : ℕ,0<n → g n≤p n ∧ p n=g (m n) ∧
        ∀k : ℕ,0<k → k=g (n*k) → p n≤k) ∧
      ((∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤g n) →
        ∀K : ℕ,∃N : ℕ,∀n : ℕ,N≤n → K≤p n) := MonotoneSizeConversion.conversion g hpoly hg ε hε hbound
end
