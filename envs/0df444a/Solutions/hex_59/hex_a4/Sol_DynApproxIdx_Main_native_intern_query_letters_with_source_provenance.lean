-- Prove2me | solution 1 for DynApproxIdx.Main.native_intern_query_letters_with_source_provenance
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:34:10.197194+00:00
-- url     : https://prove2.me/submissions/cc1e8f1e-7f15-4ef2-ba12-2c5f50ecd94b

import Definitions.hex_a2.hex_94.Def_DynApproxIdx_Main_NativeInternQueryOrigin
import Theorems.hex_bd.hex_3d.Thm_DynApproxIdx_Main_native_intern_numeric_batch_with_source_provenance
import Theorems.hex_5f.hex_e8.Thm_DynApproxIdx_Main_native_read_raw_query_pattern
import Theorems.hex_ed.hex_6f.Thm_DynApproxIdx_Main_native_materialize_query_letter_descriptors
import Theorems.hex_8c.hex_50.Thm_DynApproxIdx_Main_native_preserve_signature_heap_frame
import Theorems.hex_11.hex_91.Thm_DynApproxIdx_Main_native_numeric_batch_intern

open DynApproxIdx.Main DynApproxIdx.Main.NativeInternQueryLetters DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items finalRadix)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt records)
open DynApproxIdx.Main.NativeNumericBatch (wordCharge stepCharge named fillRegs)
open DynApproxIdx.Main.SignatureArena (encode optionPlaced)
open DynApproxIdx.Main.OrderedNameTable (count)
set_option maxHeartbeats 1500000

private theorem stays {B : ℕ} (P : List ℕ) : B ≤ finalRadix B P := by
  induction P generalizing B with
  | nil => exact le_rfl
  | cons x P ih => exact (le_max_left B (x+1)).trans (ih (B:=max B (x+1)))

private theorem containsAll {B : ℕ} (P : List ℕ) (x : ℕ) (hx : x∈P) : x+1 ≤ finalRadix B P := by
  induction P generalizing B with
  | nil => cases hx
  | cons y P ih =>
    change x+1 ≤ finalRadix (max B (y+1)) P
    rcases List.mem_cons.mp hx with rfl|h
    · exact (le_max_right B (x+1)).trans (stays P)
    · exact ih h

private theorem lowReg (j : ℕ) (h : 128 ≤ j) : j∉fillRegs := by
  simp [fillRegs,SignatureArena.internRegs,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,
    SignatureArena.joinWorkRegs]
  omega

private theorem namedIndependent (xs : List ℕ) (t : OrderedNameTable.Table) (w z : ℕ→ℕ) :
    named w t (items xs)=named z t (items xs) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp only [items,List.map_cons,named,NativeNumericBatch.filled,NativeNumericFormation.descriptor]
    rw [show (List.map (fun x=>NumericParsePass.Item.make (.letter x)) xs)=items xs from rfl,ih]

theorem solution : NativeInternQueryOrigin.Spec := by
  constructor
  · intro R a q B top p P tail t s ready
    obtain ⟨floor,reserve,regions,addrFit⟩:=ready.region
    obtain ⟨length,raw,dest,bAt,topAt,rootAt⟩:=ready.slots
    obtain ⟨radixLow,digitFit,cube,alphabet⟩:=ready.radix
    let B':=finalRadix B P
    let xs:=items P
    have size : xs.length=P.length := by simp [xs,items]
    have widen : B ≤ B' := stays P
    have letters : ∀j∈P,j < R := fun j h=>Nat.lt_of_succ_lt (alphabet j h)
    obtain ⟨u,read,buffer,_,ui,uo,heapU⟩:=native_read_raw_query_pattern.1 R a P tail s
      (by omega) (by omega) raw length ready.supplied letters
    have regs (j : ℕ) (n1 : j≠61) (n2 : j≠62) (lo : j < a) : u.mem j=s.mem j := heapU j ⟨n1,n2,.inl lo⟩
    have layout : NativeQueryLetterDescriptors.Input R a q B P u :=
      ⟨⟨by omega,regions,addrFit⟩,⟨(regs _ (by decide) (by decide) (by omega)).trans length,
        (regs _ (by decide) (by decide) (by omega)).trans raw,(regs _ (by decide) (by decide) (by omega)).trans dest,
        (regs _ (by decide) (by decide) (by omega)).trans bAt⟩,⟨by omega,alphabet⟩,buffer⟩
    obtain ⟨c,v,cb,describe,newRadix,newStart,newEnd,descriptor,vi,vo,heapV⟩:=
      native_materialize_query_letter_descriptors.1 R a q B P u layout
    have frame (j : ℕ) (lo : 128 ≤ j) (limit : j < top) : v.mem j=s.mem j :=
      (heapV j (by simp [NativeQueryLetterDescriptors.scratch];omega) (.inl (by omega))).trans (regs j (by omega) (by omega) (by omega))
    have topV : v.mem 6=top := (heapV _ (by decide) (.inl (by omega))).trans ((regs _ (by decide) (by decide) (by omega)).trans topAt)
    have rootV : v.mem 50=p := (heapV _ (by decide) (.inl (by omega))).trans ((regs _ (by decide) (by decide) (by omega)).trans rootAt)
    have initial : optionPlaced B' R top v 50 t := by
      cases t with
      | none => exact rootV.trans ready.dictionary.1
      | some x =>
        have placed := (native_preserve_signature_heap_frame B R top 161 B' top p s v (encode x)
          ready.dictionary.1 widen le_rfl ready.dictionary.2 (fun j lo meet=>frame j (by omega) meet)).1
        change SignatureArena.placed B' R top v.mem (v.mem 50) (encode x)
        rwa [rootV]
    have eligible (z : NumericParsePass.Item) (h : z∈xs) : NativeNumericBatch.ready B' z := by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
      have inside : x+1 ≤ B' := containsAll P x hx
      change 0 < B' ∧ x < B' ∧ 0 < B'
      omega
    let w : ℕ→ℕ:=fun _=>1
    obtain ⟨b,words,d,bb,wb,intern,di,doo,allocPtr,finish,dictionary,valid,names,fromBatch,heapD⟩:=native_intern_numeric_batch_with_source_provenance.1
      R B' top q w t xs v cube digitFit (by omega) (by rw [size];omega) (by rw [size];omega)
      (by rw [size];exact ready.countFit) ready.model eligible newRadix topV newStart (by rw [size];exact newEnd) initial (descriptor w)
    have wb' : words ≤ wordCharge (count t+P.length)*P.length := by simpa only [size] using wb
    have keepRaw : wordsAt d.mem a P := by
      intro i hi
      have place : 128 ≤ a+i := by omega
      rw [heapD _ (lowReg _ place) (.inr (by omega)) (.inl (by omega)),
        heapV _ (by simp [NativeQueryLetterDescriptors.scratch];omega) (.inl (by omega))]
      exact buffer i hi
    have bBound : b ≤ stepCharge (count t+P.length)*P.length+1 := by simpa only [size] using bb
    have ticks : (4*P.length+2)+(c+b)≤work t P := by unfold work;rw [Nat.add_mul];omega
    have retainRadix : d.mem 1=finalRadix B P := (heapD _ (by decide)
      (.inl (by omega)) (.inl (by omega))).trans newRadix
    have retainFrame : d.mem 63=s.mem 63 := (heapD _ (by decide)
      (.inl (by omega)) (.inl (by omega))).trans ((heapV _ (by decide) (.inl (by omega))).trans
        (regs _ (by decide) (by decide) (by omega)))
    refine ⟨(4*P.length+2)+(c+b),words,d,ticks,wb',.seq read (.seq describe intern),allocPtr,by simpa only [size] using finish,
      retainRadix,retainFrame,dictionary,valid,keepRaw,fun y=>by rw [namedIndependent P t y w];exact names,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_,?_⟩
    · intro j reachable earlier
      have scopes : SignatureProvenance.optional v 50 t=SignatureProvenance.optional s 50 t := by
        cases t with
        | none=>rfl
        | some x =>
          change SignatureProvenance.roots v.mem (v.mem 50) (encode x)=
            SignatureProvenance.roots s.mem (s.mem 50) (encode x)
          rw [rootV,rootAt]
          exact (native_preserve_signature_heap_frame B R top 161 B' top p s v (encode x)
            ready.dictionary.1 widen le_rfl ready.dictionary.2 (fun j lo meet=>frame j (by omega) meet)).2
      exact scopes ▸ fromBatch j reachable earlier
    · intro j low safe srcSafe destSafe
      exact (heapD _ (lowReg _ low) safe (by simpa only [size] using destSafe)).trans
        ((heapV _ (by simp [NativeQueryLetterDescriptors.scratch];omega) destSafe).trans (heapU _ ⟨by omega,by omega,srcSafe⟩))
  · exact ⟨native_read_raw_query_pattern.2,native_materialize_query_letter_descriptors.2,native_numeric_batch_intern.2⟩
