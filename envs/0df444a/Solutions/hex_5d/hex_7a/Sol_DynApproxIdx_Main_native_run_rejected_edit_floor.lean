-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_rejected_edit_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:17:18.28532+00:00
-- url     : https://prove2.me/submissions/b7325cd7-3140-487d-8463-2261e1e1e2a0

import Definitions.hex_63.hex_6c.Def_DynApproxIdx_Main_NativeRunRejectedEditFloor
import Theorems.hex_ce.hex_13.Thm_DynApproxIdx_Main_native_raw_base_edit_monotone
import Theorems.hex_c9.hex_ec.Thm_DynApproxIdx_Main_native_bind_and_refresh_fallback_edit_frame
import Theorems.hex_6a.hex_0c.Thm_DynApproxIdx_Main_native_transport_raw_base_edit_image
import Theorems.hex_4c.hex_3c.Thm_DynApproxIdx_Main_native_ordered_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.NativeRunRejectedEdit DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.FixedScaleController (header directory)
open DynApproxIdx.Main.NativeFallbackEditFrame (base rootCell bind refresh)
open DynApproxIdx.Main.NativeRawBasePublish (changed)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeRejectedHardQuery (flagCell)
open DynApproxIdx.Main.NativeLetterIngress (allocated)
open DynApproxIdx.Main.SignatureArena (spliceWords optCount)
open DynApproxIdx.Main.OrderedNameTable (orderOps)
open DynApproxIdx.Main.MeasuredSequence (Sound)
open DynApproxIdx.Main.NativeRawBaseEditMeaning (replacement)

private theorem editControlRead {m : ℕ→ℕ} {a b tmp root rb wb mid row : ℕ}
    (cfg : wordsAt m base [a,b,tmp,root,rb,wb,mid,row]) :
    wordsAt m (base+4) [rb,wb,mid,row] := by
  intro i hi
  change i < 4 at hi
  have eq:=cfg (4+i) (by change 4+i < 8;omega)
  rw [Nat.add_assoc]
  interval_cases i <;> exact eq

private theorem fixedAway {j wb rb mid row top endAt id : ℕ} (above : 160 < top)
    (x : top ≤ wb) (y : wb ≤ mid) (z : mid ≤ row) (r : row ≤ rb) (lo : 141 ≤ j) (hi : j < 149) (skip : j≠144) :
    ¬writes wb rb mid row top endAt id j := by
  simp [writes,changed,header,directory,rootCell,base]
  omega

theorem solution : NativeRunRejectedEditFloor.Spec := by
  constructor
  · intro R B top a b tmp wb mid row rb root i t L e old T s ready
    obtain ⟨floor,wFloor,mFloor,eFloor,rFloor,rFit⟩:=ready.shape
    have dFit : directory < R := by change 160 < R;omega
    have small : ∀n∈[rb,wb,mid,row],n < R := by intro n h;simp at h;omega
    obtain ⟨u,prep,ur,uw,um,ue,ui,uo,heapU⟩:=native_bind_and_refresh_fallback_edit_frame.1
      R rb wb mid row s dFit small (editControlRead ready.config)
    have rdy := ready.setup u ur uw um ue heapU
    obtain ⟨c,endAt,id,v,L',time,avail,mono,edit,image,more,len,vi,vo,heapV⟩:=native_raw_base_edit_monotone.1
      R B top wb mid row rb root i t L e old T u rdy
    have repSound : Sound orderOps (replacement e id) := by
      cases e with
      | insertion a =>
        intro t ht
        simp [replacement] at ht
        subst t
        constructor
      | deletion => simp [Sound,replacement]
    have repCount : optCount (replacement e id)=e.newLength := by cases e <;> rfl
    have words := (native_ordered_sequence_splice.2 old (replacement e id) i e.oldLength rdy.sound repSound).1
    change spliceWords old (replacement e id) i e.oldLength ≤ 1100*(spliceScale (optCount old) (optCount (replacement e id)))^2 at words
    rw [rdy.count,repCount] at words
    have partition : endAt ≤ wb := avail.trans ((Nat.add_le_add_left words _).trans ready.capacity)
    have endFit : endAt < R := by omega
    have sourceBound := (native_transport_raw_base_edit_image R B endAt wb rb i id t L' e old T v v
      (by omega) (by omega) endFit image (fun _ _=>rfl)).2
    have afterEdit (j : ℕ) (low : 128 ≤ j) (off : ¬writes wb rb mid row top endAt id j) : v.mem j=s.mem j := by
      have h := off
      simp only [writes,not_or,not_and,not_le,not_lt] at h
      have past (a b : ℕ) (g : a ≤ j → b ≤ j) : j < a ∨ b ≤ j := by omega
      exact (heapV j low h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
        (past _ _ h.2.2.2.2.2.1) (past _ _ h.2.2.2.2.2.2.1) (past _ _ h.2.2.2.2.2.2.2.1)).trans
        (heapU j (by simp [NativeFallbackEditFrame.editRegisters];omega))
    have config : ∀q : Fin 8, q.val≠3 → v.mem (base+q)=([a,b,tmp,0,rb,wb,mid,row] : List ℕ)[q.val]! := by
      intro q no
      have lt := q.isLt
      rw [afterEdit _ (by change 128 ≤ 141+q.val;omega)
        (fixedAway floor wFloor mFloor eFloor rFloor (by change 141 ≤ 141+q.val;omega)
          (by change 141+q.val < 149;omega) (by change 141+q.val≠144;omega)),ready.config q.val (by exact lt)]
      have eq : ([a,b,tmp,root,rb,wb,mid,row] : List ℕ)[q.val]?=([a,b,tmp,0,rb,wb,mid,row] : List ℕ)[q.val]? := by
        have h : q.val=0 ∨ q.val=1 ∨ q.val=2 ∨ q.val=4 ∨ q.val=5 ∨ q.val=6 ∨ q.val=7 := by omega
        rcases h with h|h|h|h|h|h|h <;> (rw [h];rfl)
      simp only [List.getElem!_eq_getElem?_getD,eq]
    obtain ⟨d,update,cfg,di,doo,heapD⟩:=native_bind_and_refresh_fallback_edit_frame.2.1 R
      a b tmp rb wb mid row (v.mem directory) v dFit sourceBound rfl config
    have equalRoot : d.mem directory=v.mem directory := heapD _ (by decide)
    have final := (native_transport_raw_base_edit_image R B endAt wb rb i id t L' e old T v d
      (by omega) (by omega) endFit image (fun j k=>heapD j (by
        rcases k with hi|fixed
        · change j≠144;omega
        · simp [header,directory] at fixed
          change j≠144
          omega))).1
    have rejected : d.mem flagCell=1 := by
      rw [heapD _ (by decide),afterEdit _ (by decide)]
      · exact ready.rejected
      · simp [writes,changed,header,directory,rootCell,base,flagCell]
        omega
    refine ⟨5+(c+1),endAt,id,d,L',by omega,avail,partition,mono,rejected,.seq prep (.seq edit update),final,
      equalRoot.symm ▸ cfg,more,len,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    intro j low keeps
    exact (heapD _ (fun h=>keeps (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))))).trans (afterEdit _ low keeps)
  · exact ⟨native_bind_and_refresh_fallback_edit_frame.2.2.1,native_raw_base_edit_monotone.2,
      native_bind_and_refresh_fallback_edit_frame.2.2.2⟩
