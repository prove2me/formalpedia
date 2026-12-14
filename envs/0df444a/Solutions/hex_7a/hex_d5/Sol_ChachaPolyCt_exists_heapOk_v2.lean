-- Prove2me | solution 1 for ChachaPolyCt.exists_heapOk_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-14T02:33:22.595732+00:00
-- url     : https://prove2.me/submissions/693ec6f6-72d5-4b08-907f-079ca1408021
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_05.hex_3e.Thm_ChachaPolyCt_heapReach_mallocOk_v2
import Theorems.hex_cd.hex_2c.Thm_ChachaPolyCt_heapReach_callocOk_v2
import Theorems.hex_ff.hex_ef.Thm_ChachaPolyCt_heapReach_realloc_nullOk_v2
import Theorems.hex_08.hex_35.Thm_ChachaPolyCt_heapReach_reallocOk_v2
import Theorems.hex_0b.hex_52.Thm_ChachaPolyCt_heapReach_free_nullOk_v2
import Theorems.hex_9f.hex_92.Thm_ChachaPolyCt_heapReach_freeOk_v2
import Definitions.hex_11.hex_1a.Def_ChachaPolyCt_Heap_v2
import Definitions.hex_bb.hex_23.Def_ChachaPolyCt_HeapReach_v2

open ChachaPolyCt Arm64

namespace Q805

theorem metaReadable_congr {m m' : Memory} {a : BitVec 64} (h : m'.vmMeta a = m.vmMeta a) :
    m'.metaReadable a = m.metaReadable a := by
  unfold Mem.metaReadable
  unfold Mem.vmMeta at h
  split at h <;> split at h <;> simp_all

theorem heapLive_frame {env : HeapEnv} {L : Live} {s s' : State} (h : HeapLive env L s)
    (hf : HeapFrame env L s s') : HeapLive env L s' := by
  refine ⟨h.1, fun e he => ⟨(h.2 e he).1, fun a ha => ?_⟩⟩
  obtain ⟨⟨hp, hm⟩, ho, hi⟩ := (h.2 e he).2 a ha
  obtain ⟨hpa, hva⟩ := hf.1 a
  exact ⟨⟨hpa ▸ hp, (metaReadable_congr hva).trans hm⟩, ho, hi⟩

theorem heapReach_live {prog : Program} {env L R b n t s}
    (h : HeapReach_v2 prog env L R b n t s) : HeapLive env L s := by
  induction h with
  | init => exact ⟨List.Pairwise.nil, by simp⟩
  | frame _ hf ih => exact heapLive_frame ih hf
  | mono _ _ _ _ ih => exact ih
  | _ => assumption

theorem exists_heapOk_dev : ∀ k, KernelOk k → ∃ HInv, HeapOk_v2 (kernelProgram k) HInv := by
  intro k hk
  exact ⟨HeapReach_v2 (kernelProgram k),
    { init := fun env s R b n t I T h1 h2 h3 h4 h5 => HeapReach_v2.init h1 h2 h3 h4 h5
      frame := fun env L R b n t s s' h hf => HeapReach_v2.frame h hf
      mono := fun env L R b n t b' n' t' s h h1 h2 h3 => HeapReach_v2.mono h h1 h2 h3
      live := fun env L R b n t s h => heapReach_live h
      malloc := heapReach_mallocOk_v2 k hk
      calloc := heapReach_callocOk_v2 k hk
      realloc_null := heapReach_realloc_nullOk_v2 k hk
      realloc := heapReach_reallocOk_v2 k hk
      free_null := heapReach_free_nullOk_v2 k hk
      free := heapReach_freeOk_v2 k hk }⟩

end Q805

open Q805 in
theorem solution : ∀ k, KernelOk k → ∃ HInv, HeapOk_v2 (kernelProgram k) HInv :=
  exists_heapOk_dev
