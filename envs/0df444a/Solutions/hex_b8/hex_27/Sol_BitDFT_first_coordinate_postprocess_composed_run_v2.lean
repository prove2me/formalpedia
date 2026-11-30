-- Prove2me | solution 1 for BitDFT.first_coordinate_postprocess_composed_run_v2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T21:47:55.533306+00:00
-- url     : https://prove2.me/submissions/4b9ad53a-ea2b-4d4e-8590-4fc1de355399

import Definitions.hex_9f.hex_2c.Def_BitDFT_BeginAtStateV2
import Definitions.hex_d9.hex_ac.Def_BitDFT_FirstCoordinate
import Definitions.hex_09.hex_9b.Def_BitDFT_RecordSuffixCopy
import Definitions.hex_79.hex_8a.Def_BitDFT_SuffixCopyTwoTape
import Theorems.hex_77.hex_72.Thm_BitDFT_two_tape_suffix_copy_correct
import Theorems.hex_77.hex_86.Thm_BitDFT_record_terminator_sequence_step
import Theorems.hex_9d.hex_32.Thm_BitDFT_rewind_tape_correct
import Theorems.hex_0b.hex_b2.Thm_BitDFT_signed_block_final_slots
import Theorems.hex_48.hex_83.Thm_BitDFT_machine_sequence_bound
import Theorems.hex_ac.hex_f2.Thm_BitDFT_extraction_ready
import Theorems.hex_cf.hex_a8.Thm_BitDFT_signed_block_initial_match
import Theorems.hex_f0.hex_00.Thm_BitDFT_signed_block_placement_correct

namespace BitDFT.RecordSuffixCopy
open IntMul

end BitDFT.RecordSuffixCopy
open BitDFT.RecordSuffixCopy BitDFT.SuffixCopyTwoTape IntMul

theorem record_copy_solution (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    (routed M).step^[rest.length+1]
      (embed M cells heads rootCells rootHead
        (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))) =
      embed M cells heads rootCells rootHead
        (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
          (pre.length+rest.length+1)) := by
  rw [run_embed, BitDFT.two_tape_suffix_copy_correct]

private theorem host_ge_three (M : MultitapeTM) : 3 ≤ (host M).k := by
  change 3 ≤ 5 + (M.k + 3)
  omega

private theorem inverse_routing_one (M : MultitapeTM) :
    (routing M).symm (sourceTape M) =
      (⟨1, by have := host_ge_three M; omega⟩ : Fin (host M).k) := by
  apply (routing M).injective
  simpa using (routing_one M).symm

private theorem inverse_routing_zero (M : MultitapeTM) :
    (routing M).symm (host M).inTape =
      (⟨0, by have := host_ge_three M; omega⟩ : Fin (host M).k) := by
  apply (routing M).injective
  simpa [MultitapeTM.inTape] using (routing_zero M).symm

private theorem raw_index_zero (M : MultitapeTM) :
    Fin.cast (extension_count M).symm ((routing M).symm (host M).inTape) =
      (⟨0, by have hg := host_ge_three M; change 0 < 3 + ((host M).k - 3); omega⟩ :
        Fin ((relocated M).k + ((host M).k - 3))) := by
  apply Fin.ext
  simp only [Fin.val_cast]
  exact congrArg Fin.val (inverse_routing_zero M)

private theorem raw_index_one (M : MultitapeTM) :
    Fin.cast (extension_count M).symm ((routing M).symm (sourceTape M)) =
      (⟨1, by have hg := host_ge_three M; change 1 < 3 + ((host M).k - 3); omega⟩ :
        Fin ((relocated M).k + ((host M).k - 3))) := by
  apply Fin.ext
  simp only [Fin.val_cast, Equiv.apply_symm_apply]
  exact congrArg Fin.val (inverse_routing_one M)

private theorem inverse_routing_two (M : MultitapeTM) :
    (routing M).symm (host M).outTape =
      (⟨2, by have := host_ge_three M; omega⟩ : Fin (host M).k) := by
  apply (routing M).injective
  simpa using (routing_two M).symm

private theorem raw_index_two (M : MultitapeTM) :
    Fin.cast (extension_count M).symm ((routing M).symm (host M).outTape) =
      (⟨2, by have hg := host_ge_three M; change 2 < 3 + ((host M).k - 3); omega⟩ :
        Fin ((relocated M).k + ((host M).k - 3))) := by
  apply Fin.ext
  simp only [Fin.val_cast]
  exact congrArg Fin.val (inverse_routing_two M)

theorem source_frame (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).cells (sourceTape M) =
        (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
          ((pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym ++ [TapeCopy.Sym.sep]) p)) := by
  simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
  rw [raw_index_one]
  have hlt : 1 < (relocated M).k := by have := (relocated M).two_le_k; omega
  simp [BitDFT.TapeExtension.embed,BitDFT.WorkRelocation.embed,
    BitDFT.WorkRelocation.innerTape,BitDFT.AlphabetEmbedding.embed,
    alphabetMap,BitDFT.SuffixCopyTwoTape.frame,List.map_append,List.append_assoc,hlt]
  rfl

theorem output_frame (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).cells (host M).outTape =
        (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
          (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p)) := by
  simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
  rw [raw_index_two]
  have hlt : 2 < (relocated M).k := by change 2 < 3; omega
  simp [BitDFT.TapeExtension.embed,BitDFT.WorkRelocation.embed,
    BitDFT.WorkRelocation.innerTape,BitDFT.AlphabetEmbedding.embed,
    alphabetMap,BitDFT.SuffixCopyTwoTape.frame,hlt]
  rfl

theorem source_head (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).head
        (sourceTape M) = pre.length+1 := by
  simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
  rw [raw_index_one]
  have hlt : 1 < (relocated M).k := by have := (relocated M).two_le_k; omega
  simp [BitDFT.TapeExtension.embed,BitDFT.WorkRelocation.embed,
    BitDFT.WorkRelocation.innerTape,BitDFT.AlphabetEmbedding.embed,
    BitDFT.SuffixCopyTwoTape.frame,hlt]

theorem output_head (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).head
        (host M).outTape = out.length+1 := by
  simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
  rw [raw_index_two]
  have hlt : 2 < (relocated M).k := by change 2 < 3; omega
  simp [BitDFT.TapeExtension.embed,BitDFT.WorkRelocation.embed,
    BitDFT.WorkRelocation.innerTape,BitDFT.AlphabetEmbedding.embed,
    BitDFT.SuffixCopyTwoTape.frame,hlt]

theorem input_frame_cells (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).cells
        (host M).inTape = rootCells := by
  simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
  rw [raw_index_zero]
  have hlt : 0 < (relocated M).k := by have := (relocated M).two_le_k; omega
  simp [BitDFT.TapeExtension.embed,BitDFT.WorkRelocation.embed,hlt]

theorem input_frame_head (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).head
        (host M).inTape = rootHead := by
  simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
  rw [raw_index_zero]
  have hlt : 0 < (relocated M).k := by have := (relocated M).two_le_k; omega
  simp [BitDFT.TapeExtension.embed,BitDFT.WorkRelocation.embed,hlt]

theorem parked_tape (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) (i : Fin (host M).k)
    (hi0 : i ≠ (host M).inTape) (hi1 : i ≠ (host M).outTape)
    (his : i ≠ sourceTape M) :
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).cells i = cells i ∧
    (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).head i = heads i := by
  have hlarge : 3 ≤ ((routing M).symm i).val := by
    by_contra h
    have hlt : ((routing M).symm i).val < 3 := by omega
    interval_cases hval : ((routing M).symm i).val <;>
      first
      | have hidx : (routing M).symm i = ⟨0, by have := host_ge_three M; omega⟩ := by
          apply Fin.ext; simpa using hval
        have : i = (host M).inTape := by
          calc
            i = routing M ((routing M).symm i) := (Equiv.apply_symm_apply (routing M) i).symm
            _ = (host M).inTape := by rw [hidx]; exact routing_zero M
        exact (hi0 this).elim
      | have hidx : (routing M).symm i = ⟨1, by have := host_ge_three M; omega⟩ := by
          apply Fin.ext; simpa using hval
        have : i = sourceTape M := by
          calc
            i = routing M ((routing M).symm i) := (Equiv.apply_symm_apply (routing M) i).symm
            _ = sourceTape M := by rw [hidx]; exact routing_one M
        exact (his this).elim
      | have hidx : (routing M).symm i = ⟨2, by have := host_ge_three M; omega⟩ := by
          apply Fin.ext; simpa using hval
        have : i = (host M).outTape := by
          calc
            i = routing M ((routing M).symm i) := (Equiv.apply_symm_apply (routing M) i).symm
            _ = (host M).outTape := by rw [hidx]; exact routing_two M
        exact (hi1 this).elim
  constructor
  · simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
    simp [BitDFT.TapeExtension.embed,Fin.val_cast,hlarge]
  · simp only [embed,BitDFT.TapePermutation.embed,BitDFT.TapeCountTransport.embed]
    have hround : routing M (Fin.cast (extension_count M)
        (Fin.cast (extension_count M).symm ((routing M).symm i))) = i := by
      apply Fin.ext
      simp [Fin.val_cast,Equiv.apply_symm_apply]
    simp [BitDFT.TapeExtension.embed,Fin.val_cast,hlarge,hround]

private theorem suffix_tape_append (w : List TapeCopy.Sym) (a : TapeCopy.Sym) :
    Function.update (BitDFT.SuffixCopyTwoTape.machine.tapeOf w) (w.length+1) a =
      BitDFT.SuffixCopyTwoTape.machine.tapeOf (w++[a]) := by
  funext p
  cases p with
  | zero => simp [MultitapeTM.tapeOf]
  | succ p =>
    by_cases hp : p = w.length
    · subst p
      simp [MultitapeTM.tapeOf,List.getD_append_right]
    · rw [Function.update_of_ne (by omega : p+1 ≠ w.length+1)]
      simp only [MultitapeTM.tapeOf]
      by_cases hlt : p < w.length
      · rw [List.getD_append _ _ _ _ hlt]
      · have hge : w.length ≤ p := by omega
        rw [List.getD_eq_default _ _ hge,List.getD_append_right _ _ _ _ hge]
        exact (List.getD_eq_default _ _ (by simp; omega)).symm

private theorem encoded_tape_append (M : MultitapeTM) (w : List TapeCopy.Sym) :
    Function.update
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf w p))
      (w.length+1) (host M).sep =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf (w++[TapeCopy.Sym.sep]) p)) := by
  funext p
  rw [← suffix_tape_append w TapeCopy.Sym.sep]
  by_cases hp : p = w.length+1
  · subst p
    simp [encode]
  · simp [Function.update, hp]

private theorem tape_copy_blank_ne_start :
    BitDFT.SuffixCopyTwoTape.machine.blank ≠
      BitDFT.SuffixCopyTwoTape.machine.startSym := by
  have h := BitDFT.SuffixCopyTwoTape.machine.syms_distinct
  simp only [List.nodup_cons,List.mem_cons,List.mem_singleton,not_or] at h
  aesop

private theorem word_no_start (w : List TapeCopy.Sym)
    (hw : ∀ s ∈ w, s ≠ TapeCopy.Sym.start) (p : ℕ) :
    BitDFT.SuffixCopyTwoTape.machine.tapeOf w (p+1) ≠ TapeCopy.Sym.start := by
  rw [MultitapeTM.tapeOf]
  by_cases hp : p < w.length
  · rw [List.getD_eq_getElem _ _ hp]
    exact hw _ (List.getElem_mem hp)
  · rw [List.getD_eq_default _ _ (by omega)]
    exact tape_copy_blank_ne_start

private theorem encoded_copy_symbol_ne_start (M : MultitapeTM)
    (s : TapeCopy.Sym) (hs : s ≠ TapeCopy.Sym.start) :
    encode M s ≠ (host M).startSym := by
  intro he
  apply hs
  apply (alphabetMap M).encode.injective
  change encode M s = encode M TapeCopy.Sym.start
  rw [he]
  rfl

private theorem cfg_ext_early {N : MultitapeTM} (c d : N.Cfg)
    (hs : c.state = d.state) (hc : c.cells = d.cells) (hh : c.head = d.head) : c = d := by
  cases c; cases d; cases hs; cases hc; cases hh; rfl

private theorem copy_tape_embed (M : MultitapeTM) (w : List TapeCopy.Sym) :
    (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf w p)) =
      (host M).tapeOf (w.map (encode M)) := by
  funext p
  cases p with
  | zero => simp [MultitapeTM.tapeOf,encode]
  | succ p =>
    simp only [MultitapeTM.tapeOf,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases h : w[p]? <;> simp [h,encode]

private theorem copy_bits_embed (M : MultitapeTM) (bits : List Bool) :
    (bits.map BitDFT.SuffixCopyTwoTape.machine.bitSym).map (encode M) =
      bits.map (host M).bitSym := by
  rw [List.map_map]
  congr 1
  funext b
  cases b <;> rfl

theorem first_coordinate_record_layout (M : MultitapeTM)
    (c : (BitDFT.VectorReady.machine M).Cfg)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ)
    (sign : Bool) (x y : List Bool)
    (hx : IntMul.val y+1 ≤ x.length) :
    (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).cells (sourceTape M) =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        ((sign::x.take (IntMul.val y+1)).map
          BitDFT.SuffixCopyTwoTape.machine.bitSym) p)) ∧
    (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).head
      (sourceTape M) = ((sign::x.take (IntMul.val y+1)).map
        BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1 := by
  have hslots := BitDFT.signed_block_final_slots (BitDFT.VectorReady.machine M) M.k
    (BitDFT.FirstCoordinate.start M c).cells (BitDFT.FirstCoordinate.start M c).head
    rootCells rootHead [] [] sign x y
  rcases hslots with ⟨_,_,hrecord,hhead,_,_,_,_⟩
  constructor
  · change (BitDFT.SignedBlockPlacement.embed (BitDFT.VectorReady.machine M) M.k
      (BitDFT.FirstCoordinate.start M c).cells (BitDFT.FirstCoordinate.start M c).head
      (BitDFT.WorkRelocation.embed BitDFT.SignedBlock.machine rootCells rootHead
        (BitDFT.SignedBlock.final [] [] sign x y))).cells
      (BitDFT.SignedBlockPlacement.scratchTape M.k) = _
    rw [hrecord,copy_tape_embed,copy_bits_embed]
    rfl
  · change (BitDFT.SignedBlockPlacement.embed (BitDFT.VectorReady.machine M) M.k
      (BitDFT.FirstCoordinate.start M c).cells (BitDFT.FirstCoordinate.start M c).head
      (BitDFT.WorkRelocation.embed BitDFT.SignedBlock.machine rootCells rootHead
        (BitDFT.SignedBlock.final [] [] sign x y))).head
      (BitDFT.SignedBlockPlacement.scratchTape M.k) = _
    rw [hhead]
    simp [List.length_map]
    omega

theorem first_coordinate_terminator_preconditions (M : MultitapeTM)
    (c : (BitDFT.VectorReady.machine M).Cfg)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ)
    (sign : Bool) (x y : List Bool)
    (hx : IntMul.val y+1 ≤ x.length) :
    let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
    b.state = (host M).qHalt ∧
      b.cells (sourceTape M) (b.head (sourceTape M)) = (host M).blank := by
  dsimp only
  let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
  obtain ⟨hrecord,hhead⟩ := first_coordinate_record_layout M c rootCells rootHead
    sign x y hx
  constructor
  · simp [b,BitDFT.FirstCoordinate.final,host,BitDFT.RecordTerminator.storage,
      BitDFT.FirstCoordinate.machine,BitDFT.FirstCoordinate.control,
      BitDFT.MachineSequence.rightCfg,BitDFT.MachineSequence.sequence,
      BitDFT.SignedBlockPlacement.embed,BitDFT.TapePermutation.embed,
      BitDFT.TapeExtension.embed,BitDFT.AlphabetEmbedding.embed,
      BitDFT.WorkRelocation.embed,BitDFT.SignedBlock.final,
      BitDFT.SignedBlock.machine,BitDFT.SignedBlock.blockControl,
      BitDFT.SignedBlock.signControl,BitDFT.SignedBlock.blockFrame,
      BitDFT.CountedBlock.frame]
  · rw [hrecord,hhead]
    simp [encode,MultitapeTM.tapeOf]

theorem rewind_record_tape_to_start (M : MultitapeTM)
    (b : (host M).Cfg) (pre rest : List Bool)
    (hsource : b.cells (sourceTape M) =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (((pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym) ++ [TapeCopy.Sym.sep]) p)))
    (hhead : b.head (sourceTape M) = ((pre++rest).map
      BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1) :
    (BitDFT.RewindTape.machine (host M) (sourceTape M)).step^[
      (((pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+2)]
      ⟨false,b.cells,b.head⟩ =
      BitDFT.RewindTape.frame (host M) (sourceTape M) b true 1 := by
  have hinit : (⟨false,b.cells,b.head⟩ :
      (BitDFT.RewindTape.machine (host M) (sourceTape M)).Cfg) =
      BitDFT.RewindTape.frame (host M) (sourceTape M) b false
        (((pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1) := by
    apply cfg_ext_early
    · rfl
    · rfl
    · funext i
      by_cases hi : i = sourceTape M
      · subst i
        simp [BitDFT.RewindTape.frame,Function.update,hhead]
      · simp [BitDFT.RewindTape.frame,Function.update,hi]
  rw [hinit]
  apply BitDFT.rewind_tape_correct
  · rw [hsource]
    simp [MultitapeTM.tapeOf,encode]
  · intro p hp
    cases p with
    | zero => omega
    | succ p =>
      rw [hsource]
      have hw : ∀ s ∈
          (((pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym) ++ [TapeCopy.Sym.sep]),
          s ≠ TapeCopy.Sym.start := by
        intro s hs
        simp only [List.mem_append,List.mem_map,List.mem_singleton] at hs
        rcases hs with ⟨b,_,rfl⟩ | rfl
        · cases b <;> decide
        · decide
      exact encoded_copy_symbol_ne_start M _ (word_no_start _ hw p)

theorem first_coordinate_record_rewind (M : MultitapeTM)
    (c : (BitDFT.VectorReady.machine M).Cfg)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ)
    (sign : Bool) (x y : List Bool)
    (hx : IntMul.val y+1 ≤ x.length) :
    let record := (sign::x.take (IntMul.val y+1))
    let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
    let post : (host M).Cfg :=
      ⟨b.state,
        Function.update b.cells (sourceTape M)
          (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep),
        b.head⟩
    (BitDFT.RewindTape.machine (host M) (sourceTape M)).step^[
      ((record.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+2)]
      ⟨false,post.cells,post.head⟩ =
      BitDFT.RewindTape.frame (host M) (sourceTape M) post true 1 := by
  dsimp only
  let record := sign::x.take (IntMul.val y+1)
  let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
  let post : (host M).Cfg :=
    ⟨b.state,
      Function.update b.cells (sourceTape M)
        (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep),
      b.head⟩
  obtain ⟨hrecord,hhead⟩ := first_coordinate_record_layout M c rootCells rootHead sign x y hx
  have hsource : post.cells (sourceTape M) = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        ((record.map BitDFT.SuffixCopyTwoTape.machine.bitSym) ++ [TapeCopy.Sym.sep]) p) := by
    dsimp only [post]
    change (if sourceTape M = sourceTape M then
      Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep
      else b.cells (sourceTape M)) = _
    simp only [if_pos rfl]
    rw [hrecord,hhead]
    exact encoded_tape_append M (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym)
  have hhead' : post.head (sourceTape M) =
      (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1 := by
    change b.head (sourceTape M) = _
    simpa [record] using hhead
  simpa [record] using
    (rewind_record_tape_to_start M post [] record hsource hhead')

theorem rewound_record_workspace_match (M : MultitapeTM)
    (b : (host M).Cfg) (rest out : List Bool)
    (hsource : b.cells (sourceTape M) = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym ++ [TapeCopy.Sym.sep]) p))
    (hsourceHead : b.head (sourceTape M) = 1)
    (houtput : b.cells (host M).outTape = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (houtputHead : b.head (host M).outTape = out.length+1) :
    b.cells = (embed M b.cells b.head
      (fun p => b.cells (host M).inTape p) (b.head (host M).inTape)
      (BitDFT.SuffixCopyTwoTape.frame (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy
        rest out 1)).cells ∧
    b.head = (embed M b.cells b.head
      (fun p => b.cells (host M).inTape p) (b.head (host M).inTape)
      (BitDFT.SuffixCopyTwoTape.frame (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy
        rest out 1)).head := by
  let rootCells := fun p => b.cells (host M).inTape p
  let rootHead := b.head (host M).inTape
  constructor
  · funext i
    by_cases his : i = sourceTape M
    · subst i
      have hf := source_frame M b.cells b.head rootCells rootHead
        (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out
      have hf' := by simpa [rootCells,rootHead] using hf
      exact hsource.trans hf'.symm
    · by_cases hiout : i = (host M).outTape
      · subst i
        have hf := output_frame M b.cells b.head rootCells rootHead
          (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out
        have hf' := by simpa [rootCells,rootHead] using hf
        exact houtput.trans hf'.symm
      · by_cases hiin : i = (host M).inTape
        · subst i
          have hf := input_frame_cells M b.cells b.head rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out
          have hf' := by simpa [rootCells,rootHead] using hf
          exact hf'.symm
        · have hpark := (parked_tape M b.cells b.head rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out i hiin hiout his).1
          exact hpark.symm
  · funext i
    by_cases his : i = sourceTape M
    · subst i
      have hf := source_head M b.cells b.head rootCells rootHead
        (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out
      have hf' := by simpa [rootCells,rootHead] using hf
      exact hsourceHead.trans hf'.symm
    · by_cases hiout : i = (host M).outTape
      · subst i
        have hf := output_head M b.cells b.head rootCells rootHead
          (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out
        have hf' := by simpa [rootCells,rootHead] using hf
        exact houtputHead.trans hf'.symm
      · by_cases hiin : i = (host M).inTape
        · subst i
          have hf := input_frame_head M b.cells b.head rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out
          have hf' := by simpa [rootCells,rootHead] using hf
          exact hf'.symm
        · exact (parked_tape M b.cells b.head rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out i hiin hiout his).2.symm

theorem copy_from_rewound_record (M : MultitapeTM)
    (b : (host M).Cfg) (rest out : List Bool)
    (hsource : b.cells (sourceTape M) = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym ++ [TapeCopy.Sym.sep]) p))
    (hsourceHead : b.head (sourceTape M) = 1)
    (houtput : b.cells (host M).outTape = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (houtputHead : b.head (host M).outTape = out.length+1) :
    (routed M).step^[rest.length+1]
      ⟨(embed M b.cells b.head (fun p => b.cells (host M).inTape p)
          (b.head (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy rest out 1)).state,
        b.cells,b.head⟩ =
      embed M b.cells b.head (fun p => b.cells (host M).inTape p)
        (b.head (host M).inTape)
        (BitDFT.SuffixCopyTwoTape.frame
          (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt rest (out++rest)
          (rest.length+1)) := by
  have hm := rewound_record_workspace_match M b rest out hsource hsourceHead houtput houtputHead
  have hc : (⟨(embed M b.cells b.head (fun p => b.cells (host M).inTape p)
      (b.head (host M).inTape)
      (BitDFT.SuffixCopyTwoTape.frame
        (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy rest out 1)).state,
      b.cells,b.head⟩ : (routed M).Cfg) =
      embed M b.cells b.head (fun p => b.cells (host M).inTape p)
        (b.head (host M).inTape)
        (BitDFT.SuffixCopyTwoTape.frame
          (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy rest out 1) := by
    apply cfg_ext_early
    · rfl
    · exact hm.1
    · exact hm.2
  rw [hc]
  simpa using record_copy_solution M b.cells b.head
    (fun p => b.cells (host M).inTape p) (b.head (host M).inTape)
    (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) [] rest out


theorem workspace_match_after_separator (M : MultitapeTM)
    (b : (host M).Cfg) (pre rest out : List Bool)
    (hsource : b.cells (sourceTape M) =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        ((pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym) p)))
    (hsourceHead : b.head (sourceTape M) = ((pre++rest).map
      BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1)
    (houtput : b.cells (host M).outTape =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p)))
    (houtputHead : b.head (host M).outTape = out.length+1) :
    Function.update b.cells (sourceTape M)
      (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep) =
        (embed M b.cells b.head (fun p => b.cells (host M).inTape p) (b.head (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy
            (pre++rest) out (pre.length+1))).cells := by
  let w := (pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym
  have hupdate : Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf (w++[TapeCopy.Sym.sep]) p)) := by
    rw [hsourceHead,hsource]
    exact encoded_tape_append M w
  funext i
  by_cases his : i = sourceTape M
  · subst i
    funext p
    change (if sourceTape M = sourceTape M then
        Function.update (b.cells (sourceTape M)) (b.head (sourceTape M))
          (host M).sep else b.cells (sourceTape M)) p = _
    rw [hupdate, source_frame]
    simp [w, List.map_append, List.append_assoc]
  · by_cases hiout : i = (host M).outTape
    · subst i
      funext p
      simp [Function.update,his,houtput]
      rw [output_frame]
    · by_cases hiin : i = (host M).inTape
      · subst i
        funext p
        simp [Function.update,his]
        rw [input_frame_cells]
      · have hpark := (parked_tape M b.cells b.head
          (fun p => b.cells (host M).inTape p) (b.head (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.machine.initCfg [] [])
          pre rest out i hiin hiout his).1
        simpa [his,hiout,hiin,Function.update] using hpark.symm

private def asControlCfg (M : MultitapeTM) (c : (routed M).Cfg) : (control M).machine.Cfg :=
  ⟨c.state,c.cells,c.head⟩

private theorem control_step_simulation (M : MultitapeTM) (c : (routed M).Cfg) :
    (control M).machine.step (asControlCfg M c) = asControlCfg M ((routed M).step c) := by
  cases c
  rfl

private theorem control_run_simulation (M : MultitapeTM) (c : (routed M).Cfg) (t : ℕ) :
    (control M).machine.step^[t] (asControlCfg M c) =
      asControlCfg M ((routed M).step^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, control_step_simulation]
      simpa [Function.iterate_succ_apply] using ih ((routed M).step c)

private theorem cfg_ext {N : MultitapeTM} (c d : N.Cfg)
    (hs : c.state = d.state) (hc : c.cells = d.cells) (hh : c.head = d.head) : c = d := by
  cases c; cases d; cases hs; cases hc; cases hh; rfl

private theorem outer_handoff_step {N : MultitapeTM}
    (P Q : BitDFT.MachineSequence.Controller N)
    (c : P.machine.Cfg) (h : c.state = P.exit) :
    (BitDFT.MachineSequence.sequence P Q).machine.step
      (BitDFT.MachineSequence.leftCfg P Q c) =
      BitDFT.MachineSequence.rightCfg P Q (BitDFT.MachineSequence.handoff P Q c) := by
  apply cfg_ext
  · simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,
      BitDFT.MachineSequence.leftCfg,BitDFT.MachineSequence.rightCfg,
      BitDFT.MachineSequence.handoff,h]
  · funext i
    simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,
      BitDFT.MachineSequence.leftCfg,BitDFT.MachineSequence.rightCfg,
      BitDFT.MachineSequence.handoff,h]
  · funext i
    simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,
      BitDFT.MachineSequence.leftCfg,BitDFT.MachineSequence.rightCfg,
      BitDFT.MachineSequence.handoff,h]

private theorem outer_left_step {N : MultitapeTM}
    (P Q : BitDFT.MachineSequence.Controller N)
    (c : P.machine.Cfg) (h : c.state ≠ P.exit) :
    (BitDFT.MachineSequence.sequence P Q).machine.step
      (BitDFT.MachineSequence.leftCfg P Q c) =
      BitDFT.MachineSequence.leftCfg P Q (P.machine.step c) := by
  apply cfg_ext
  · simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,
      BitDFT.MachineSequence.leftCfg,h]
  · funext i
    simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,
      BitDFT.MachineSequence.leftCfg,h]
  · funext i
    simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,
      BitDFT.MachineSequence.leftCfg,h]

private theorem outer_left_run {N : MultitapeTM}
    (P Q : BitDFT.MachineSequence.Controller N) (c : P.machine.Cfg) (t : ℕ)
    (h : ∀ j < t, (P.machine.step^[j] c).state ≠ P.exit) :
    (BitDFT.MachineSequence.sequence P Q).machine.step^[t]
      (BitDFT.MachineSequence.leftCfg P Q c) =
      BitDFT.MachineSequence.leftCfg P Q (P.machine.step^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply]
      rw [outer_left_step P Q c (h 0 (by omega))]
      have hs : ∀ j < t, (P.machine.step^[j] (P.machine.step c)).state ≠ P.exit := by
        intro j hj
        have hj' := h (j+1) (by omega)
        simpa [Function.iterate_succ_apply] using hj'
      rw [ih (P.machine.step c) hs]
      simp [Function.iterate_succ_apply]

private theorem outer_right_step {N : MultitapeTM}
    (P Q : BitDFT.MachineSequence.Controller N) (c : Q.machine.Cfg) :
    (BitDFT.MachineSequence.sequence P Q).machine.step
      (BitDFT.MachineSequence.rightCfg P Q c) =
      BitDFT.MachineSequence.rightCfg P Q (Q.machine.step c) := by
  apply cfg_ext
  · simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,BitDFT.MachineSequence.rightCfg]
  · funext i
    simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,BitDFT.MachineSequence.rightCfg]
  · funext i
    simp [MultitapeTM.step,BitDFT.MachineSequence.sequence,BitDFT.MachineSequence.rightCfg]

private theorem outer_right_run {N : MultitapeTM}
    (P Q : BitDFT.MachineSequence.Controller N) (c : Q.machine.Cfg) (t : ℕ) :
    (BitDFT.MachineSequence.sequence P Q).machine.step^[t]
      (BitDFT.MachineSequence.rightCfg P Q c) =
      BitDFT.MachineSequence.rightCfg P Q (Q.machine.step^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply,outer_right_step]
      simpa [Function.iterate_succ_apply] using ih (Q.machine.step c)


/-- Rewind a terminated record and then copy it, using the generic one-step
    controller handoff. The existential clock allows the rewind controller to
    have reached its frozen exit before its stated upper bound. -/
theorem rewind_then_copy_output_frame (M : MultitapeTM)
    (b : (host M).Cfg) (rest out : List Bool)
    (hsource : b.cells (sourceTape M) = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym ++ [TapeCopy.Sym.sep]) p))
    (hsourceHead : b.head (sourceTape M) =
      (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1)
    (houtput : b.cells (host M).outTape = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (houtputHead : b.head (host M).outTape = out.length+1) :
    let P := BitDFT.RewindTape.control (host M) (sourceTape M)
    let Q := control M
    ∃ t ≤ (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length + 2 + 1 +
        (rest.length+1),
      let final := (BitDFT.MachineSequence.sequence P Q).machine.step^[t]
        (BitDFT.MachineSequence.leftCfg P Q ⟨false,b.cells,b.head⟩)
      final.state = (BitDFT.MachineSequence.sequence P Q).exit ∧
        final.cells = (embed M b.cells (Function.update b.head (sourceTape M) 1)
          (fun p => b.cells (host M).inTape p)
          (Function.update b.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            rest (out++rest) (rest.length+1))).cells ∧
        final.head = (embed M b.cells (Function.update b.head (sourceTape M) 1)
          (fun p => b.cells (host M).inTape p)
          (Function.update b.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            rest (out++rest) (rest.length+1))).head := by
  dsimp only
  let P := BitDFT.RewindTape.control (host M) (sourceTape M)
  let Q := control M
  let c : P.machine.Cfg := ⟨false,b.cells,b.head⟩
  let b' : (host M).Cfg := ⟨b.state,b.cells,Function.update b.head (sourceTape M) 1⟩
  let u := rest.length+1
  let start : (routed M).Cfg :=
    ⟨(embed M b'.cells b'.head (fun p => b'.cells (host M).inTape p)
      (b'.head (host M).inTape)
      (BitDFT.SuffixCopyTwoTape.frame
        (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy rest out 1)).state,
      b'.cells,b'.head⟩
  let target := embed M b'.cells b'.head
    (fun p => b'.cells (host M).inTape p) (b'.head (host M).inTape)
    (BitDFT.SuffixCopyTwoTape.frame
      (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt rest (out++rest)
      (rest.length+1))
  have hrewind : P.machine.step^[(rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+2] c =
      BitDFT.RewindTape.frame (host M) (sourceTape M) b true 1 := by
    simpa [P,c,BitDFT.RewindTape.machine] using
      (rewind_record_tape_to_start M b [] rest hsource hsourceHead)
  have hhalt : (P.machine.step^[(rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+2] c).state = P.exit := by
    rw [hrewind]
    rfl
  have hm := rewound_record_workspace_match M b' rest out hsource (by
      dsimp [b']
      simp [Function.update, sourceTape]) houtput houtputHead
  have hcopy := copy_from_rewound_record M b' rest out hsource (by
      dsimp [b']
      simp [Function.update, sourceTape]) houtput houtputHead
  have hhandoff : BitDFT.MachineSequence.handoff P Q
      (P.machine.step^[(rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+2] c) =
      (asControlCfg M start) := by
    rw [hrewind]
    rfl
  have hcopyRun : (routed M).step^[u] start = target := by
    simpa [start,target,u,b'] using hcopy
  have hcopyControl : Q.machine.step^[u] (asControlCfg M start) =
      asControlCfg M target := by
    rw [control_run_simulation]
    exact congrArg (asControlCfg M) hcopyRun
  obtain ⟨v,hv,hseq⟩ := BitDFT.machine_sequence_bound P Q c
      ((rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+2) u hhalt
  refine ⟨v, ?_, ?_⟩
  · dsimp [u] at hv ⊢
    omega
  · rw [hseq, hhandoff]
    rw [hcopyControl]
    constructor
    · rfl
    · constructor <;> rfl

/-- Execute the separator-writing controller before the rewind-and-copy stage,
    charging both machine handoffs in the composed clock. -/
theorem record_terminator_rewind_copy_frame (M : MultitapeTM)
    (b : (host M).Cfg) (rest out : List Bool)
    (hstate : b.state = (host M).qHalt)
    (hblank : b.cells (sourceTape M) (b.head (sourceTape M)) = (host M).blank)
    (hsource : b.cells (sourceTape M) = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (hsourceHead : b.head (sourceTape M) =
      (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1)
    (houtput : b.cells (host M).outTape = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (houtputHead : b.head (host M).outTape = out.length+1) :
    let P := BitDFT.MachineSequence.sequence
      (BitDFT.MachineSequence.native (host M)) (BitDFT.RecordTerminator.control M)
    let R := BitDFT.RewindTape.control (host M) (sourceTape M)
    let C := control M
    let Q := BitDFT.MachineSequence.sequence R C
    let post : (host M).Cfg := ⟨b.state,
      Function.update b.cells (sourceTape M)
        (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep),b.head⟩
    ∃ t ≤ (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length + rest.length + 7,
      let final := (BitDFT.MachineSequence.sequence P Q).machine.step^[t]
        (BitDFT.MachineSequence.leftCfg P Q
          (BitDFT.MachineSequence.leftCfg
            (BitDFT.MachineSequence.native (host M))
            (BitDFT.RecordTerminator.control M) b))
      final.state = (BitDFT.MachineSequence.sequence P Q).exit ∧
      final.cells = (embed M post.cells
          (Function.update post.head (sourceTape M) 1)
          (fun p => post.cells (host M).inTape p)
          (Function.update post.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            rest (out++rest) (rest.length+1))).cells ∧
        final.head = (embed M post.cells
          (Function.update post.head (sourceTape M) 1)
          (fun p => post.cells (host M).inTape p)
          (Function.update post.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            rest (out++rest) (rest.length+1))).head := by
  dsimp only
  let P := BitDFT.MachineSequence.sequence
    (BitDFT.MachineSequence.native (host M)) (BitDFT.RecordTerminator.control M)
  let R := BitDFT.RewindTape.control (host M) (sourceTape M)
  let C := control M
  let Q := BitDFT.MachineSequence.sequence R C
  let post : (host M).Cfg := ⟨b.state,
    Function.update b.cells (sourceTape M)
      (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep),b.head⟩
  let qStart : Q.machine.Cfg := BitDFT.MachineSequence.leftCfg R C ⟨false,post.cells,post.head⟩
  have hsourcePost : post.cells (sourceTape M) = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym ++ [TapeCopy.Sym.sep]) p) := by
    dsimp [post]
    change (if sourceTape M = sourceTape M then
      Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep
      else b.cells (sourceTape M)) = _
    simp only [if_pos rfl]
    rw [hsourceHead,hsource]
    exact encoded_tape_append M (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym)
  have hsourceHeadPost : post.head (sourceTape M) =
      (rest.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1 := by
    exact hsourceHead
  have hsourceOut : sourceTape M ≠ (host M).outTape := by
    intro h
    have hv := congrArg Fin.val h
    have hk : 1 < 5+(M.k+3) := by have := M.two_le_k; omega
    simp [sourceTape,BitDFT.RecordTerminator.target,
      BitDFT.SignedBlockPlacement.scratchTape,MultitapeTM.outTape,
      Nat.mod_eq_of_lt hk] at hv
  have houtputPost : post.cells (host M).outTape = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p) := by
    dsimp [post]
    simp only [Function.update]
    rw [dif_neg hsourceOut.symm]
    exact houtput
  have houtputHeadPost : post.head (host M).outTape = out.length+1 := houtputHead
  obtain ⟨u,hu,hcopy⟩ := rewind_then_copy_output_frame M post rest out
    hsourcePost hsourceHeadPost houtputPost houtputHeadPost
  let cP : P.machine.Cfg := BitDFT.MachineSequence.leftCfg
      (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M) b
  have hPConfig : P.machine.step^[2] cP =
      ⟨Sum.inr true,post.cells,post.head⟩ := by
    have hseq := BitDFT.record_terminator_sequence_step M b hstate hblank
    simpa [cP,P,post,host,sourceTape,BitDFT.RecordTerminator.target,
      BitDFT.RecordTerminator.storage,BitDFT.RecordTerminator.machine,
      BitDFT.MachineSequence.rightCfg,BitDFT.MachineSequence.sequence] using hseq
  have hexit : P.exit = Sum.inr true := by
    simp [P,BitDFT.MachineSequence.sequence,BitDFT.RecordTerminator.control]
  have hPExit : (P.machine.step^[2] cP).state = P.exit := by
    rw [hPConfig]
    exact hexit.symm
  have hOuterHandoff : BitDFT.MachineSequence.handoff P Q
      (P.machine.step^[2] cP) = qStart := by
    rw [hPConfig]
    simp [qStart,Q,BitDFT.MachineSequence.handoff,
      BitDFT.MachineSequence.sequence,BitDFT.MachineSequence.leftCfg,
      R,BitDFT.RewindTape.control,hexit]
  obtain ⟨v,hv,hOuter⟩ := BitDFT.machine_sequence_bound P Q cP 2 u hPExit
  refine ⟨v, ?_, ?_⟩
  · dsimp at hu hv ⊢
    omega
  · rw [hOuter,hOuterHandoff]
    rcases hcopy with ⟨hs,hc,hh⟩
    change Sum.inr ((Q.machine.step^[u] qStart).state) =
        (BitDFT.MachineSequence.sequence P Q).exit ∧
      (Q.machine.step^[u] qStart).cells = _ ∧
      (Q.machine.step^[u] qStart).head = _
    refine ⟨?_, ?_, ?_⟩
    · change Sum.inr ((Q.machine.step^[u] qStart).state) = Sum.inr Q.exit
      exact congrArg Sum.inr hs
    · exact hc
    · exact hh


theorem first_coordinate_actual_terminator_rewind_copy_frame (M : MultitapeTM)
    (c : (BitDFT.VectorReady.machine M).Cfg)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ)
    (sign : Bool) (x y : List Bool) (hx : IntMul.val y+1 ≤ x.length)
    (out : List Bool)
    (houtput : (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).cells
      (host M).outTape = fun p =>
        encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
          (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (houtputHead : (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).head
      (host M).outTape = out.length+1) :
    let record := sign::x.take (IntMul.val y+1)
    let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
    let P := BitDFT.MachineSequence.sequence
      (BitDFT.MachineSequence.native (host M)) (BitDFT.RecordTerminator.control M)
    let R := BitDFT.RewindTape.control (host M) (sourceTape M)
    let C := control M
    let Q := BitDFT.MachineSequence.sequence R C
    let post : (host M).Cfg := ⟨b.state,
      Function.update b.cells (sourceTape M)
        (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep),b.head⟩
    ∃ t ≤ (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length + record.length + 7,
      let final := (BitDFT.MachineSequence.sequence P Q).machine.step^[t]
        (BitDFT.MachineSequence.leftCfg P Q
          (BitDFT.MachineSequence.leftCfg
            (BitDFT.MachineSequence.native (host M))
            (BitDFT.RecordTerminator.control M) b))
      final.state = (BitDFT.MachineSequence.sequence P Q).exit ∧
      final.cells = (embed M post.cells
          (Function.update post.head (sourceTape M) 1)
          (fun p => post.cells (host M).inTape p)
          (Function.update post.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            record (out++record) (record.length+1))).cells ∧
        final.head = (embed M post.cells
          (Function.update post.head (sourceTape M) 1)
          (fun p => post.cells (host M).inTape p)
          (Function.update post.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            record (out++record) (record.length+1))).head := by
  dsimp only
  let record := sign::x.take (IntMul.val y+1)
  let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
  obtain ⟨hstate,hblank⟩ := first_coordinate_terminator_preconditions M c
    rootCells rootHead sign x y hx
  obtain ⟨hsource,hsourceHead⟩ := first_coordinate_record_layout M c rootCells
    rootHead sign x y hx
  simpa [record,b] using
    (record_terminator_rewind_copy_frame M b record out hstate hblank
      hsource hsourceHead houtput houtputHead)


/-- The first-coordinate scratch layout produced by signed extraction can be
    terminated and passed directly through the rewind-and-copy sequence. -/
theorem first_coordinate_rewind_copy_frame (M : MultitapeTM)
    (c : (BitDFT.VectorReady.machine M).Cfg)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ)
    (sign : Bool) (x y : List Bool) (hx : IntMul.val y+1 ≤ x.length)
    (out : List Bool)
    (houtput : (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).cells
      (host M).outTape = fun p =>
        encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
          (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (houtputHead : (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).head
      (host M).outTape = out.length+1) :
    let record := sign::x.take (IntMul.val y+1)
    let P := BitDFT.RewindTape.control (host M) (sourceTape M)
    let Q := control M
    let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
    let post : (host M).Cfg := ⟨b.state,
      Function.update b.cells (sourceTape M)
        (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep), b.head⟩
    ∃ t ≤ (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length + 2 + 1 +
        (record.length+1),
      let final := (BitDFT.MachineSequence.sequence P Q).machine.step^[t]
        (BitDFT.MachineSequence.leftCfg P Q ⟨false,post.cells,post.head⟩)
      final.state = Sum.inr Q.exit ∧
        final.cells = (embed M post.cells (Function.update post.head (sourceTape M) 1)
          (fun p => post.cells (host M).inTape p)
          (Function.update post.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            record (out++record) (record.length+1))).cells ∧
        final.head = (embed M post.cells (Function.update post.head (sourceTape M) 1)
          (fun p => post.cells (host M).inTape p)
          (Function.update post.head (sourceTape M) 1 (host M).inTape)
          (BitDFT.SuffixCopyTwoTape.frame
            (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
            record (out++record) (record.length+1))).head := by
  dsimp only
  let record := sign::x.take (IntMul.val y+1)
  let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
  let post : (host M).Cfg := ⟨b.state,
    Function.update b.cells (sourceTape M)
      (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep), b.head⟩
  obtain ⟨hrecord,hrecordHead⟩ := first_coordinate_record_layout M c rootCells rootHead
    sign x y hx
  have hsource : post.cells (sourceTape M) = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym ++ [TapeCopy.Sym.sep]) p) := by
    dsimp only [post]
    change (if sourceTape M = sourceTape M then
      Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep
      else b.cells (sourceTape M)) = _
    simp only [if_pos rfl]
    rw [hrecord,hrecordHead]
    exact encoded_tape_append M (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym)
  have hsourceHead : post.head (sourceTape M) =
      (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1 := by
    change b.head (sourceTape M) = _
    simpa [record] using hrecordHead
  have hsourceOut : sourceTape M ≠ (host M).outTape := by
    intro h
    have hv := congrArg Fin.val h
    have hk : 1 < 5+(M.k+3) := by have := M.two_le_k; omega
    simp [sourceTape,BitDFT.RecordTerminator.target,
      BitDFT.SignedBlockPlacement.scratchTape,MultitapeTM.outTape,
      Nat.mod_eq_of_lt hk] at hv
  have houtput' : post.cells (host M).outTape = fun p =>
      encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p) := by
    dsimp [post]
    simp only [Function.update]
    rw [dif_neg hsourceOut.symm]
    simpa [b] using houtput
  have houtputHead' : post.head (host M).outTape = out.length+1 := houtputHead
  have hrun := rewind_then_copy_output_frame M post record out hsource hsourceHead
    houtput' houtputHead'
  simpa [record,post,b,BitDFT.MachineSequence.sequence] using hrun


theorem after_separator_handoff (M : MultitapeTM)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool) :
    let P := BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M)
    let Q := control M
    let initial := embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))
    (BitDFT.MachineSequence.sequence P Q).machine.step^[rest.length+2]
      (BitDFT.MachineSequence.leftCfg P Q ⟨P.exit,initial.cells,initial.head⟩) =
      BitDFT.MachineSequence.rightCfg P Q
        ⟨(embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).state,
          (embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).cells,
          (embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).head⟩ := by
  dsimp only
  let initial := embed M cells heads rootCells rootHead
    (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))
  let parent : (BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M)).machine.Cfg :=
    ⟨(BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M)).exit,initial.cells,initial.head⟩
  have hh : BitDFT.MachineSequence.handoff
      (BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
        (BitDFT.RecordTerminator.control M)) (control M) parent = asControlCfg M initial := by
    apply cfg_ext
    · rfl
    · rfl
    · rfl
  rw [Function.iterate_succ_apply,outer_handoff_step _ _ parent rfl,hh,
    outer_right_run,control_run_simulation,record_copy_solution]
  rfl

theorem after_record_separator (M : MultitapeTM)
    (b : (host M).Cfg)
    (hstate : b.state = (host M).qHalt)
    (hblank : b.cells (sourceTape M) (b.head (sourceTape M)) = (host M).blank)
    (cells : Fin (host M).k → ℕ → (host M).Sym)
    (heads : Fin (host M).k → ℕ)
    (rootCells : ℕ → (encoded M).Sym) (rootHead : ℕ)
    (base : BitDFT.SuffixCopyTwoTape.machine.Cfg)
    (pre rest out : List Bool)
    (hworkspace : Function.update b.cells (sourceTape M)
      (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep) =
        (embed M cells heads rootCells rootHead
          (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).cells)
    (hheads : b.head = (embed M cells heads rootCells rootHead
      (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))).head) :
    let P := BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M)
    let Q := control M
    (BitDFT.MachineSequence.sequence P Q).machine.step^[rest.length+4]
      (BitDFT.MachineSequence.leftCfg P Q
        (BitDFT.MachineSequence.leftCfg (BitDFT.MachineSequence.native (host M))
          (BitDFT.RecordTerminator.control M) b)) =
      BitDFT.MachineSequence.rightCfg P Q
        ⟨(embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).state,
          (embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).cells,
          (embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).head⟩ := by
  dsimp only
  let P0 := BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
    (BitDFT.RecordTerminator.control M)
  let Q := control M
  let outer := BitDFT.MachineSequence.sequence P0 Q
  let innerStart := BitDFT.MachineSequence.leftCfg (BitDFT.MachineSequence.native (host M))
    (BitDFT.RecordTerminator.control M) b
  let initial := embed M cells heads rootCells rootHead
    (BitDFT.SuffixCopyTwoTape.frame base .copy (pre++rest) out (pre.length+1))
  let post : P0.machine.Cfg := ⟨.inr true,
    Function.update b.cells (sourceTape M)
      (Function.update (b.cells (sourceTape M)) (b.head (sourceTape M)) (host M).sep), b.head⟩
  have h0 : innerStart.state ≠ P0.exit := by
    simp [innerStart,P0,BitDFT.MachineSequence.leftCfg,BitDFT.MachineSequence.sequence]
  have hnative :
      Sum.inr (Sum.inr BitDFT.SignedBlock.blockControl.exit) =
        (BitDFT.MachineSequence.native (BitDFT.RecordTerminator.storage M)).exit := rfl
  have h1 : (P0.machine.step innerStart).state ≠ P0.exit := by
    simp [innerStart,P0,BitDFT.MachineSequence.leftCfg,BitDFT.MachineSequence.sequence,
      MultitapeTM.step,BitDFT.RecordTerminator.control,host,
      BitDFT.MachineSequence.native,hstate,hnative]
  have outer_first := outer_left_step P0 Q innerStart h0
  have outer_second := outer_left_step P0 Q (P0.machine.step innerStart) h1
  have hinner := BitDFT.record_terminator_sequence_step M b hstate hblank
  have htwo : outer.machine.step^[2]
      (BitDFT.MachineSequence.leftCfg P0 Q innerStart) =
        BitDFT.MachineSequence.leftCfg P0 Q post := by
    calc
      outer.machine.step^[2] (BitDFT.MachineSequence.leftCfg P0 Q innerStart) =
          outer.machine.step (outer.machine.step
            (BitDFT.MachineSequence.leftCfg P0 Q innerStart)) := by
              norm_num [Function.iterate_succ_apply']
      _ = outer.machine.step
            (BitDFT.MachineSequence.leftCfg P0 Q (P0.machine.step innerStart)) := by
              rw [outer_first]
      _ = BitDFT.MachineSequence.leftCfg P0 Q
            (P0.machine.step (P0.machine.step innerStart)) := by
              rw [outer_second]
      _ = BitDFT.MachineSequence.leftCfg P0 Q post := by
              have hinner' : P0.machine.step^[2] innerStart = post := by
                change P0.machine.step (P0.machine.step innerStart) = post
                simpa [P0,post,host,sourceTape,innerStart,BitDFT.RecordTerminator.machine,
                  BitDFT.RecordTerminator.storage,BitDFT.RecordTerminator.control,
                  BitDFT.MachineSequence.rightCfg] using hinner
              have hinner'' : P0.machine.step (P0.machine.step innerStart) = post := by
                simpa [Function.iterate_succ_apply'] using hinner'
              exact congrArg (BitDFT.MachineSequence.leftCfg P0 Q) hinner''
  have hpost : post = ⟨P0.exit,initial.cells,initial.head⟩ := by
    apply cfg_ext
    · rfl
    · exact hworkspace
    · exact hheads
  calc
    outer.machine.step^[rest.length+4]
        (BitDFT.MachineSequence.leftCfg P0 Q innerStart) =
      outer.machine.step^[rest.length+2]
        (outer.machine.step^[2] (BitDFT.MachineSequence.leftCfg P0 Q innerStart)) := by
          rw [show rest.length+4 = (rest.length+2)+2 by omega,Function.iterate_add_apply]
    _ = outer.machine.step^[rest.length+2] (BitDFT.MachineSequence.leftCfg P0 Q post) := by rw [htwo]
    _ = outer.machine.step^[rest.length+2]
        (BitDFT.MachineSequence.leftCfg P0 Q ⟨P0.exit,initial.cells,initial.head⟩) := by rw [hpost]
    _ = BitDFT.MachineSequence.rightCfg P0 Q
        ⟨(embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).state,
          (embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).cells,
          (embed M cells heads rootCells rootHead
            (BitDFT.SuffixCopyTwoTape.frame base .halt (pre++rest) (out++rest)
              (pre.length+rest.length+1))).head⟩ := by
          simpa [asControlCfg] using
            after_separator_handoff M cells heads rootCells rootHead base pre rest out

theorem after_record_separator_from_tapes (M : MultitapeTM)
    (b : (host M).Cfg)
    (hstate : b.state = (host M).qHalt)
    (hblank : b.cells (sourceTape M) (b.head (sourceTape M)) = (host M).blank)
    (pre rest out : List Bool)
    (hsource : b.cells (sourceTape M) =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        ((pre++rest).map BitDFT.SuffixCopyTwoTape.machine.bitSym) p)))
    (hsourceHead : b.head (sourceTape M) = ((pre++rest).map
      BitDFT.SuffixCopyTwoTape.machine.bitSym).length+1)
    (houtput : b.cells (host M).outTape =
      (fun p => encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
        (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p)))
    (houtputHead : b.head (host M).outTape = out.length+1)
    (hheads : b.head = (embed M b.cells b.head
      (fun p => b.cells (host M).inTape p) (b.head (host M).inTape)
      (BitDFT.SuffixCopyTwoTape.frame
        (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .copy
        (pre++rest) out (pre.length+1))).head) :
    let P := BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M)
    let Q := control M
    (BitDFT.MachineSequence.sequence P Q).machine.step^[rest.length+4]
      (BitDFT.MachineSequence.leftCfg P Q
        (BitDFT.MachineSequence.leftCfg (BitDFT.MachineSequence.native (host M))
          (BitDFT.RecordTerminator.control M) b)) =
      BitDFT.MachineSequence.rightCfg P Q
        ⟨(embed M b.cells b.head (fun p => b.cells (host M).inTape p)
            (b.head (host M).inTape)
            (BitDFT.SuffixCopyTwoTape.frame
              (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
              (pre++rest) (out++rest) (pre.length+rest.length+1))).state,
          (embed M b.cells b.head (fun p => b.cells (host M).inTape p)
            (b.head (host M).inTape)
            (BitDFT.SuffixCopyTwoTape.frame
              (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
              (pre++rest) (out++rest) (pre.length+rest.length+1))).cells,
          (embed M b.cells b.head (fun p => b.cells (host M).inTape p)
            (b.head (host M).inTape)
            (BitDFT.SuffixCopyTwoTape.frame
              (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) .halt
              (pre++rest) (out++rest) (pre.length+rest.length+1))).head⟩ := by
  apply after_record_separator M b hstate hblank b.cells b.head
    (fun p => b.cells (host M).inTape p) (b.head (host M).inTape)
    (BitDFT.SuffixCopyTwoTape.machine.initCfg [] []) pre rest out
  · exact workspace_match_after_separator M b pre rest out hsource hsourceHead houtput houtputHead
  · exact hheads


namespace BitDFT.FirstCoordinate
open IntMul MachineSequence

theorem old_slot (M : MultitapeTM) (c : (VectorReady.machine M).Cfg)
    (j : Fin (VectorReady.machine M).k) :
    let i : Fin (5+(M.k+3)) := ⟨j.val,by have hj : j.val < 4+(M.k+3) := j.isLt; omega⟩
    (start M c).cells i = c.cells j ∧ (start M c).head i = c.head j := by
  have hj : j.val < 4+(M.k+3) := j.isLt
  have hn : j.val ≠ M.k+7 := by omega
  simp [start,handoff,ExtractionReady.final,rightCfg,RewindTape.frame,
    ExtractionReady.prepared,TapeCountTransport.embed,TapeExtension.embed,j.isLt,
    ExtractionReady.scratch,SignedBlockPlacement.scratchTape,Fin.ext_iff,hn]

theorem fresh_slot (M : MultitapeTM) (c : (VectorReady.machine M).Cfg) :
    (start M c).cells (SignedBlockPlacement.scratchTape M.k) = (VectorReady.machine M).tapeOf [] ∧
    (start M c).head (SignedBlockPlacement.scratchTape M.k) = 1 := by
  have hn : ¬ M.k+7 < (VectorReady.machine M).k := by change ¬ M.k+7 < 4+(M.k+3); omega
  simp [start,handoff,ExtractionReady.final,rightCfg,RewindTape.frame,
    ExtractionReady.prepared,TapeCountTransport.embed,TapeExtension.embed,
    ExtractionReady.scratch,SignedBlockPlacement.scratchTape,hn]

end BitDFT.FirstCoordinate

def native_cfg {M : MultitapeTM} (c : M.Cfg) :
    (BitDFT.MachineSequence.native M).machine.Cfg := ⟨c.state,c.cells,c.head⟩

theorem native_init_cfg {M : MultitapeTM} (input extra : List Bool) :
    native_cfg (M.initCfg input extra) =
      (BitDFT.MachineSequence.native M).machine.initCfg input extra := by
  rfl

theorem native_step_cfg {M : MultitapeTM} (c : M.Cfg) :
    (BitDFT.MachineSequence.native M).machine.step (native_cfg c) = native_cfg (M.step c) := by
  rfl

theorem native_run_cfg {M : MultitapeTM} (c : M.Cfg) (t : ℕ) :
    (BitDFT.MachineSequence.native M).machine.step^[t] (native_cfg c) =
      native_cfg (M.step^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    calc
      _ = (BitDFT.MachineSequence.native M).machine.step
          ((BitDFT.MachineSequence.native M).machine.step^[t] (native_cfg c)) :=
            Function.iterate_succ_apply' _ _ _
      _ = native_cfg (M.step (M.step^[t] c)) := by rw [ih,native_step_cfg]
      _ = native_cfg (M.step^[t+1] c) := by rw [Function.iterate_succ_apply']


theorem begin_at_state_step {M : MultitapeTM}
    (P Q : BitDFT.MachineSequence.Controller M)
    (q : P.K)
    (c : (BitDFT.MachineSequence.sequence P Q).machine.Cfg) :
    (begin_at_state P Q q).machine.step (to_begin_at_state_cfg P Q q c) =
      to_begin_at_state_cfg P Q q ((BitDFT.MachineSequence.sequence P Q).machine.step c) := by
  rfl

theorem begin_at_state_run {M : MultitapeTM}
    (P Q : BitDFT.MachineSequence.Controller M)
    (q : P.K)
    (c : (BitDFT.MachineSequence.sequence P Q).machine.Cfg) (u : ℕ) :
    (begin_at_state P Q q).machine.step^[u] (to_begin_at_state_cfg P Q q c) =
      to_begin_at_state_cfg P Q q
        ((BitDFT.MachineSequence.sequence P Q).machine.step^[u] c) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Function.iterate_succ_apply', ih, begin_at_state_step,
      Function.iterate_succ_apply']
open BitDFT.FirstCoordinate BitDFT IntMul

private theorem setup_match (M : MultitapeTM) (c : (VectorReady.machine M).Cfg)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ) (sign : Bool) (x y : List Bool)
    (hroot : c.cells ⟨0,by change 0 < 4+(M.k+3); omega⟩ = fun p => PreprocessorAlphabet.encode (VectorReady.machine M) (rootCells p))
    (hrootHead : c.head ⟨0,by change 0 < 4+(M.k+3); omega⟩ = rootHead)
    (hv : c.cells ⟨1,by change 1 < 4+(M.k+3); omega⟩ = (VectorReady.machine M).tapeOf ((sign::x).map (VectorReady.machine M).bitSym))
    (hvHead : c.head ⟨1,by change 1 < 4+(M.k+3); omega⟩ = 1)
    (hc : c.cells (DescriptorPlacement.counterTape M.k) = (VectorReady.machine M).tapeOf ((VectorReady.machine M).sep :: (y.map (VectorReady.machine M).bitSym ++ [(VectorReady.machine M).sep])))
    (hcHead : c.head (DescriptorPlacement.counterTape M.k) = y.length+1)
    (ht : c.cells (DescriptorPlacement.templateTape M.k) = (VectorReady.machine M).tapeOf ((VectorReady.machine M).sep :: (y.map (VectorReady.machine M).bitSym ++ [(VectorReady.machine M).sep])))
    (htHead : c.head (DescriptorPlacement.templateTape M.k) = y.length+1) :
    SignedBlockPlacement.embed (VectorReady.machine M) M.k (start M c).cells (start M c).head
      (WorkRelocation.embed SignedBlock.machine rootCells rootHead (SignedBlock.initial [] [] sign x y)) = start M c := by
  have h0 := old_slot M c ⟨0,by change 0 < 4+(M.k+3); omega⟩
  have h1 := old_slot M c ⟨1,by change 1 < 4+(M.k+3); omega⟩
  have h2 := old_slot M c (DescriptorPlacement.counterTape M.k)
  have h3 := old_slot M c (DescriptorPlacement.templateTape M.k)
  have h4 := fresh_slot M c
  apply BitDFT.signed_block_initial_match (VectorReady.machine M) M.k (start M c)
    rootCells rootHead [] [] sign x y rfl
  · exact h0.1.trans hroot
  · exact h0.2.trans hrootHead
  · exact h1.1.trans hv
  · exact h1.2.trans hvHead
  · exact h4.1
  · exact h4.2
  · exact h2.1.trans hc
  · exact h2.2.trans hcHead
  · exact h3.1.trans ht
  · exact h3.2.trans htHead

namespace BitDFT.FirstCoordinate
open MachineSequence
theorem first_coordinate_execution_local (M : MultitapeTM) (c : (VectorReady.machine M).Cfg)
    (input extra : List Bool) (T : ℕ)
    (hrun : (VectorReady.machine M).step^[T] ((VectorReady.machine M).initCfg input extra) = c)
    (hhalt : c.state = (VectorReady.machine M).qHalt)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ) (sign : Bool) (x y : List Bool)
    (hroot : c.cells ⟨0,by change 0 < 4+(M.k+3); omega⟩ = fun p => PreprocessorAlphabet.encode (VectorReady.machine M) (rootCells p))
    (hrootHead : c.head ⟨0,by change 0 < 4+(M.k+3); omega⟩ = rootHead)
    (hv : c.cells ⟨1,by change 1 < 4+(M.k+3); omega⟩ = (VectorReady.machine M).tapeOf ((sign::x).map (VectorReady.machine M).bitSym))
    (hvHead : c.head ⟨1,by change 1 < 4+(M.k+3); omega⟩ = 1)
    (hc : c.cells (DescriptorPlacement.counterTape M.k) = (VectorReady.machine M).tapeOf ((VectorReady.machine M).sep :: (y.map (VectorReady.machine M).bitSym ++ [(VectorReady.machine M).sep])))
    (hcHead : c.head (DescriptorPlacement.counterTape M.k) = y.length+1)
    (ht : c.cells (DescriptorPlacement.templateTape M.k) = (VectorReady.machine M).tapeOf ((VectorReady.machine M).sep :: (y.map (VectorReady.machine M).bitSym ++ [(VectorReady.machine M).sep])))
    (htHead : c.head (DescriptorPlacement.templateTape M.k) = y.length+1)
    (hx : val y+1 ≤ x.length) :
    ∃ t : ℕ, t ≤ T+6*(val y+1)+4*y.length+7 ∧
      (machine M).step^[t] ((machine M).initCfg input extra) = final M c rootCells rootHead sign x y := by
  have halt : ((VectorReady.machine M).step^[T] ((VectorReady.machine M).initCfg input extra)).state =
      (VectorReady.machine M).qHalt := by rw [hrun]; exact hhalt
  obtain ⟨s,hs,hprep⟩ := BitDFT.extraction_ready M input extra T halt
  rw [hrun] at hprep
  have hm := setup_match M c rootCells rootHead sign x y hroot hrootHead hv hvHead hc hcHead ht htHead
  obtain ⟨u,hu,hextract,_⟩ := BitDFT.signed_block_placement_correct (VectorReady.machine M) M.k
    (start M c).cells (start M c).head rootCells rootHead [] [] sign x y hx
  rw [hm] at hextract
  have hh : ((storage M).step^[s] ((storage M).initCfg input extra)).state =
      (native (storage M)).exit := by rw [hprep]; rfl
  obtain ⟨t,ht,he⟩ := BitDFT.machine_sequence_bound (native (storage M)) (control M)
    ((storage M).initCfg input extra) s u hh
  change (machine M).step^[t] ((machine M).initCfg input extra) =
    rightCfg (native (storage M)) (control M)
      ((control M).machine.step^[u] (handoff (native (storage M)) (control M)
        ((storage M).step^[s] ((storage M).initCfg input extra)))) at he
  rw [hprep] at he
  change (machine M).step^[t] ((machine M).initCfg input extra) =
    rightCfg (native (storage M)) (control M) ((extractor M).step^[u] (start M c)) at he
  rw [hextract] at he
  exact ⟨t,by omega,he⟩
end BitDFT.FirstCoordinate

theorem solution (M : MultitapeTM)
    (c : (BitDFT.VectorReady.machine M).Cfg)
    (input extra : List Bool) (T : ℕ)
    (hrun : (BitDFT.VectorReady.machine M).step^[T]
      ((BitDFT.VectorReady.machine M).initCfg input extra) = c)
    (hhalt : c.state = (BitDFT.VectorReady.machine M).qHalt)
    (rootCells : ℕ → TapeCopy.Sym) (rootHead : ℕ)
    (sign : Bool) (x y : List Bool)
    (hroot : c.cells ⟨0,by change 0 < 4+(M.k+3); omega⟩ =
      fun p => PreprocessorAlphabet.encode (BitDFT.VectorReady.machine M) (rootCells p))
    (hrootHead : c.head ⟨0,by change 0 < 4+(M.k+3); omega⟩ = rootHead)
    (hv : c.cells ⟨1,by change 1 < 4+(M.k+3); omega⟩ =
      (BitDFT.VectorReady.machine M).tapeOf ((sign::x).map (BitDFT.VectorReady.machine M).bitSym))
    (hvHead : c.head ⟨1,by change 1 < 4+(M.k+3); omega⟩ = 1)
    (hc : c.cells (BitDFT.DescriptorPlacement.counterTape M.k) =
      (BitDFT.VectorReady.machine M).tapeOf
        ((BitDFT.VectorReady.machine M).sep :: (y.map (BitDFT.VectorReady.machine M).bitSym ++
          [(BitDFT.VectorReady.machine M).sep])))
    (hcHead : c.head (BitDFT.DescriptorPlacement.counterTape M.k) = y.length+1)
    (ht : c.cells (BitDFT.DescriptorPlacement.templateTape M.k) =
      (BitDFT.VectorReady.machine M).tapeOf
        ((BitDFT.VectorReady.machine M).sep :: (y.map (BitDFT.VectorReady.machine M).bitSym ++
          [(BitDFT.VectorReady.machine M).sep])))
    (htHead : c.head (BitDFT.DescriptorPlacement.templateTape M.k) = y.length+1)
    (hx : IntMul.val y+1 ≤ x.length) (out : List Bool)
    (houtput : (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).cells
      (host M).outTape = fun p =>
        encode M (BitDFT.SuffixCopyTwoTape.machine.tapeOf
          (out.map BitDFT.SuffixCopyTwoTape.machine.bitSym) p))
    (houtputHead : (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y).head
      (host M).outTape = out.length+1) :
    let record := sign::x.take (IntMul.val y+1)
    let First := BitDFT.MachineSequence.native (host M)
    let P := BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M)
    let Q := BitDFT.MachineSequence.sequence
      (BitDFT.RewindTape.control (host M) (sourceTape M)) (control M)
    let q : P.K := Sum.inl (host M).qHalt
    let Post := begin_at_state P Q q
    let Stage := BitDFT.MachineSequence.sequence P Q
    let stageStart := BitDFT.MachineSequence.leftCfg P Q
      (BitDFT.MachineSequence.leftCfg (BitDFT.MachineSequence.native (host M))
        (BitDFT.RecordTerminator.control M)
        (BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y))
    ∃ t1 ≤ T+6*(IntMul.val y+1)+4*y.length+7,
      ∃ u ≤ (record.map BitDFT.SuffixCopyTwoTape.machine.bitSym).length + record.length + 7,
      ∃ v ≤ t1+1+u,
        let composed := (BitDFT.MachineSequence.sequence First Post).machine.step^[v]
          (BitDFT.MachineSequence.leftCfg First Post
            ((host M).initCfg input extra))
        composed = BitDFT.MachineSequence.rightCfg First Post
          (to_begin_at_state_cfg P Q q (Stage.machine.step^[u] stageStart)) := by
  dsimp only
  let record := sign::x.take (IntMul.val y+1)
  let b := BitDFT.FirstCoordinate.final M c rootCells rootHead sign x y
  let First := BitDFT.MachineSequence.native (host M)
  let P := BitDFT.MachineSequence.sequence (BitDFT.MachineSequence.native (host M))
    (BitDFT.RecordTerminator.control M)
  let Q := BitDFT.MachineSequence.sequence
    (BitDFT.RewindTape.control (host M) (sourceTape M)) (control M)
  let q : P.K := Sum.inl (host M).qHalt
  let Post := begin_at_state P Q q
  let Stage := BitDFT.MachineSequence.sequence P Q
  let stageStart := BitDFT.MachineSequence.leftCfg P Q
    (BitDFT.MachineSequence.leftCfg (BitDFT.MachineSequence.native (host M))
      (BitDFT.RecordTerminator.control M) b)
  obtain ⟨t1,ht1,hfirst⟩ := BitDFT.FirstCoordinate.first_coordinate_execution_local
    M c input extra T hrun hhalt rootCells rootHead sign x y hroot hrootHead hv hvHead
    hc hcHead ht htHead hx
  obtain ⟨hstate,hblank⟩ := first_coordinate_terminator_preconditions M c
    rootCells rootHead sign x y hx
  obtain ⟨u,hu,hstage⟩ := first_coordinate_actual_terminator_rewind_copy_frame
    M c rootCells rootHead sign x y hx out houtput houtputHead
  have hfirst' : First.machine.step^[t1] (First.machine.initCfg input extra) =
      native_cfg b := by
    have hr := native_run_cfg ((host M).initCfg input extra) t1
    rw [native_init_cfg] at hr
    rw [hfirst] at hr
    exact hr
  have hhaltFirst : (First.machine.step^[t1]
      (First.machine.initCfg input extra)).state = First.exit := by
    rw [hfirst']
    simpa [First,native_cfg,host,BitDFT.RecordTerminator.storage,
      BitDFT.MachineSequence.native,b] using hstate
  have hstart : BitDFT.MachineSequence.handoff First Post
      (First.machine.step^[t1] (First.machine.initCfg input extra)) =
      to_begin_at_state_cfg P Q q stageStart := by
    rw [hfirst']
    apply cfg_ext
    · change Sum.inl q = Sum.inl (Sum.inl b.state)
      have hs : q = Sum.inl b.state := by
        dsimp [q]
        exact congrArg Sum.inl hstate.symm
      exact congrArg Sum.inl hs
    · rfl
    · rfl
  obtain ⟨v,hvbound,hseq⟩ := BitDFT.machine_sequence_bound First Post
    (First.machine.initCfg input extra) t1 u hhaltFirst
  refine ⟨t1,?_,u,?_,v,?_,?_⟩
  · exact ht1
  · exact hu
  · exact hvbound
  · have hseq' := hseq
    rw [hstart,begin_at_state_run P Q q stageStart u] at hseq'
    exact hseq'
