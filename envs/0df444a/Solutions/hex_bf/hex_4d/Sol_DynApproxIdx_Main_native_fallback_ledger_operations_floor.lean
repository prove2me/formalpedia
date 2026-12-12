-- Prove2me | solution 1 for DynApproxIdx.Main.native_fallback_ledger_operations_floor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T20:52:53.759136+00:00
-- url     : https://prove2.me/submissions/64a8e393-c869-4346-a6e3-93569ead83a6

import Definitions.hex_f1.hex_9c.Def_DynApproxIdx_Main_NativeFallbackLedgerOperationsFloor
import Theorems.hex_31.hex_94.Thm_DynApproxIdx_Main_native_fallback_ledger_query_floor
import Theorems.hex_9b.hex_fd.Thm_DynApproxIdx_Main_native_fallback_ledger_edit_floor
import Theorems.hex_7b.hex_fb.Thm_DynApproxIdx_Main_native_count_cells_by_frame

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.RangeTree.RAM DynApproxIdx.Main.NativeFallbackLedgerOperationsFloor
open DynApproxIdx.Main.NativeFallbackLedgerEditFloor (FallbackAtFloor)
open DynApproxIdx.Main.NativeFallbackLedger (counted)
open DynApproxIdx.Main.NativeDirectFixedScaleInvariant (editHistory isEdit)
open DynApproxIdx.Main.FixedScaleDispatch (startPc endPc overhead)
open DynApproxIdx.Main.FixedScaleController (header)
open DynApproxIdx.Main.NativeFallbackImage (Fallback Fits windows outside)
open DynApproxIdx.Main.NativeCellCountFrame (cellsIn)
open DynApproxIdx.Main.NativeLetterIngress (Edit)

theorem leRealOf {x : ℕ∞} {n : ℕ} {b : ℝ} (h : x ≤ (n : ℕ∞)) (hb : (n : ℝ) ≤ b) : LeReal x b := by
  have fin : x ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top n) h
  obtain ⟨m,rfl⟩:=ENat.ne_top_iff_exists.mp fin
  exact ⟨m,rfl,le_trans (by exact_mod_cast (ENat.natCast_le_natCast.mp h)) hb⟩

theorem windowCard (U inv M : ℕ) : (windows U inv M).card ≤ 2*M+8 := by
  unfold windows
  refine (Finset.card_union_le _ _).trans ?_
  have := Finset.card_union_le (Finset.Ico (NativeEnterRejectedMode.pattern U inv) (NativeEnterRejectedMode.pattern U inv+M))
    (Finset.Ico (NativeEnterRejectedMode.snapshot U inv) (NativeEnterRejectedMode.snapshot U inv+M))
  simp [NativeRawSearchSpace.workspace] at this ⊢
  omega

/-- All nonzero cells: at most the registers, the counter, the windows and the counted cells. -/
theorem usedBound {w : ℕ} (c : Config w) (U inv M : ℕ) :
    usedCells c ≤ cellsIn c.mem (counted U inv M)+((129+2*M+8 : ℕ) : ℕ∞) := by
  have split := (native_count_cells_by_frame.2.1 w c.mem (counted U inv M))
  unfold usedCells
  rw [split]
  have sub : {a | a∈(counted U inv M)ᶜ ∧ c.mem a ≠ 0} ⊆
      ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ) := by
    intro a ⟨h,_⟩
    simp only [counted,Set.mem_compl_iff,Set.mem_setOf_eq,not_and,not_not] at h
    by_cases lo : 128 ≤ a
    · by_cases h2 : a=header+2
      · simp [h2]
      · simp [h lo h2]
    · simp;omega
  have hc : cellsIn c.mem (counted U inv M)ᶜ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := calc
    cellsIn c.mem (counted U inv M)ᶜ ≤ ((insert (header+2) (Finset.range 128 ∪ windows U inv M) : Finset ℕ) : Set ℕ).encard :=
        Set.encard_le_encard sub
    _ = ((insert (header+2) (Finset.range 128 ∪ windows U inv M)).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ ((129+2*M+8 : ℕ) : ℕ∞) := by
        have := (Finset.card_union_le (Finset.range 128) (windows U inv M)).trans
          (Nat.add_le_add (le_of_eq (Finset.card_range 128)) (windowCard U inv M))
        have := Finset.card_insert_le (header+2) (Finset.range 128 ∪ windows U inv M)
        exact_mod_cast (by omega : (insert (header+2) (Finset.range 128 ∪ windows U inv M)).card ≤ 129+2*M+8)
  exact add_le_add_right hc _

theorem solution : NativeFallbackLedgerOperationsFloor.Spec := by
  intro levels power goodEdit goodQuery k σ w sc M X E N C floor image η good space budget i o v next T
    fits notGood inImage room ovh inv fb
  refine ⟨?_,?_,?_⟩
  · obtain ⟨U,inv',B,top,t,L,old,_,iN,_,_,_,_,_,cells,_,_,_⟩:=fb
    generalize (editHistory σ i).length=n at iN cells
    refine leRealOf (n:=X+n*E+(129+2*M+8)+overhead) ?_ ?_
    · have u := usedBound v U inv' M
      have c2 : cellsIn v.mem (counted U inv' M) ≤ (X : ℕ∞)+(n : ℕ∞)*(E : ℕ∞) := by exact_mod_cast cells
      calc usedCells v+(overhead : ℕ∞) ≤ (X : ℕ∞)+(n : ℕ∞)*(E : ℕ∞)+((129+2*M+8 : ℕ) : ℕ∞)+(overhead : ℕ∞) :=
            add_le_add_left (u.trans (add_le_add_left c2 _)) _
        _ = ((X+n*E+(129+2*M+8)+overhead : ℕ) : ℕ∞) := by push_cast;ring
    · refine le_trans ?_ room
      have := Nat.mul_le_mul_right E iN
      exact_mod_cast (by omega : X+n*E+(129+2*M+8)+overhead ≤ 129+X+N*E+2*M+8+C)
  · intro notQ u h
    cases o with
    | ins p a =>
      exact native_fallback_ledger_edit_floor levels power goodEdit goodQuery k σ w sc M X E N C floor image η good space _ i p
        (.insertion a) v u fits notGood inImage room inv fb h
    | del p =>
      exact native_fallback_ledger_edit_floor levels power goodEdit goodQuery k σ w sc M X E N C floor image η good space _ i p
        .deletion v u fits notGood inImage room inv fb h
    | qry κ P => exact absurd rfl (notQ κ P)
  · intro κ P ho direct u h
    subst ho
    exact native_fallback_ledger_query_floor levels power goodEdit goodQuery k σ w sc M X E N C floor image η good space _ i κ P
      v u fits direct notGood inImage room inv fb h
