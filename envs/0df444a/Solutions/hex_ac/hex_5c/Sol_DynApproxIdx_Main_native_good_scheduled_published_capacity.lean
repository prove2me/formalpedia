-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_scheduled_published_capacity
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T10:29:22.642951+00:00
-- url     : https://prove2.me/submissions/d461fcf5-68ee-4597-8c9f-c4f7bece2509

import Definitions.hex_c0.hex_5c.Def_DynApproxIdx_Main_NativeGoodScheduledPublishedCapacity
import Theorems.hex_a7.hex_dd.Thm_DynApproxIdx_Main_native_published_old_count
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size
import Theorems.hex_78.hex_26.Thm_DynApproxIdx_Main_native_scheduled_single_charge_bound

set_option maxHeartbeats 5000000

open DynApproxIdx.Main
open NativeGoodScheduledPublishedCapacity NativeExecuteEditLayer NativeExecutePatchPair
open NativePublishedOldCount NativeReadyWindowSize NativeScheduledSingleChargeBound
open NativeGoodFallbackPatchBankWindow FixedScaleController NativeRunBoundaries
open NativeEnterRejectedMode NativeAdvanceEditPatchHeader NativeEmitParentPatch
open NativeNumericBatch OrderedNameTable NumericParsePass

theorem solution :
    NativeGoodScheduledPublishedCapacity.Spec := by
  intro bits b s power σ B top root H rawOld rawNew fallbackU e x y w side t L c
    words start root' L' g d p hs hbase hp hraw hH hpower hscale htop hready hpub hNext
    hOldText hNewSize hedge hPlan
  have hcount : ∀ j, j < H → count (t j) ≤ count (t 0)+j*(rawOld+2*H+2) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hjlt : j < H := by omega
      have hprev := ih hjlt
      have holdj := hready j hjlt
      have hpubj := hpub j hjlt
      have hpack := native_published_old_count σ B top root (e j) (x j)
        (w j) (side j) (t j) (L j) (c j) holdj (words j) (start j)
        (root' j) (L' j) (g j) (d j) hpubj
      have hsize := native_ready_window_size σ B top root .old (e j) (x j)
        (w j) (side j) (t j) (L j) (c j) holdj
      have hedges := hedge j hjlt
      have hOldBound : (x j).size (e j) ≤ rawOld+2*H+2 := by
        have ht := hOldText j hjlt
        omega
      rw [hNext j (by omega)]
      calc
        count (pack (t j) ((x j).rows (e j) (side j))).2 ≤ count (t j)+(x j).size (e j) := hpack
        _ ≤ count (t 0)+j*(rawOld+2*H+2)+(rawOld+2*H+2) := Nat.add_le_add hprev hOldBound
        _ = count (t 0)+(j+1)*(rawOld+2*H+2) := by simp [Nat.succ_mul, Nat.add_assoc]
  intro j hj words'' start'' root'' L'' g'' d'' hPublished
  rcases hPlan j hj with ⟨he, hx, hy, hU, hphase, hbank⟩
  have hReady := hready j hj
  have hOldSize : (x j).size (e j) ≤ rawOld+2*j+2 := by
    have ht := hOldText j hj
    have hedges := hedge j hj
    have hsize := native_ready_window_size σ B top root .old (e j) (x j)
      (w j) (side j) (t j) (L j) (c j) hReady
    omega
  have hNodj : count (t j)+(x j).size (e j) ≤
      count (t 0)+H*(2*H+2)+rawOld+4*H+4 := by
    have hc := hcount j hj
    have hjle : j ≤ H := Nat.le_of_lt hj
    have hrawOld : rawOld ≤ 1 := by omega
    have hmulOld : j*rawOld ≤ H := by
      calc
        j*rawOld ≤ H*rawOld := Nat.mul_le_mul_right rawOld hjle
        _ ≤ H := by
          calc
            H*rawOld ≤ H*1 := Nat.mul_le_mul_left H hrawOld
            _ = H := by simp
    have hmulTail : j*(2*H+2) ≤ H*(2*H+2) := Nat.mul_le_mul_right _ hjle
    have hmul : j*(rawOld+2*H+2) ≤ H+H*(2*H+2) := by
      calc
        j*(rawOld+2*H+2) = j*rawOld+j*(2*H+2) := by ring
        _ ≤ H+H*(2*H+2) := Nat.add_le_add hmulOld hmulTail
    have hsiz := hOldSize
    omega
  have hOldCharge := native_scheduled_single_charge_bound b s power H (count (t 0))
    0 rawOld j (count (t j)+(x j).size (e j)) ((x j).size (e j))
    hs hbase (by omega) hH hpower hj (by simpa [Nat.zero_add] using hNodj) (by omega)
  have hOldCount := native_published_old_count σ B top root (e j) (x j)
    (w j) (side j) (t j) (L j) (c j) hReady words'' start'' root'' L'' g'' d'' hPublished
  have hNnew : count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j) ≤
      count (t 0)+H*(rawOld+2*H+2)+rawOld+rawNew+4*H+4 := by
    have hc := hcount j hj
    have hn := hNewSize j hj
    have hjle : j ≤ H := Nat.le_of_lt hj
    have hmul : j*(rawOld+2*H+2) ≤ H*(rawOld+2*H+2) := Nat.mul_le_mul_right _ hjle
    have hpack := hOldCount
    have hOldSize' := hOldSize
    have hGrowth : count (t j)+(x j).size (e j) ≤
        count (t 0)+j*(rawOld+2*H+2)+rawOld+2*j+2 := by omega
    calc
      count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j)
          ≤ count (t j)+(x j).size (e j)+(y j).size (e j) := Nat.add_le_add_right hpack _
      _ ≤ count (t 0)+j*(rawOld+2*H+2)+rawOld+2*j+2+(rawNew+2*j+2) := by omega
      _ ≤ count (t 0)+H*(rawOld+2*H+2)+rawOld+rawNew+4*H+4 := by
        have hjle : j ≤ H := Nat.le_of_lt hj
        have hmul : j*(rawOld+2*H+2) ≤ H*(rawOld+2*H+2) := Nat.mul_le_mul_right _ hjle
        omega
  have hNewCharge := native_scheduled_single_charge_bound b s power H (count (t 0))
    rawOld rawNew j (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))
    ((y j).size (e j)) hs hbase hraw hH hpower hj hNnew (hNewSize j hj)
  have hleft : (p j).left.limit = middle fallbackU - 4 := by
    calc
      (p j).left.limit = oldEnd (p j).bank (p j).current.U (p j).current.pass := by
        simp [NativeExecuteEditLayer.Plan.left, NativeEmitParentPatch.window]
      _ = oldEnd (NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j)
          (arenaSize b power s) j := by rw [hU, hphase, hbank]
      _ = middle fallbackU - 4 := by
        have hparity : j%2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt j (by omega))
        have hparityMul : 2*arenaSize b power s*(j%2) ≤ 2*arenaSize b power s := by
          calc
            2*arenaSize b power s*(j%2) ≤ 2*arenaSize b power s*1 :=
              Nat.mul_le_mul_left (2*arenaSize b power s) hparity
            _ = 2*arenaSize b power s := by simp
        have hneed : arenaSize b power s+4+2*arenaSize b power s*(j%2) ≤ middle fallbackU := by
          unfold middle
          omega
        change NativeAdvanceEditPatchHeader.bankBase
          (NativeGoodFallbackPatchBankWindow.bank (arenaSize b power s) fallbackU j)
          (arenaSize b power s) j + arenaSize b power s = middle fallbackU - 4
        unfold NativeAdvanceEditPatchHeader.bankBase NativeGoodFallbackPatchBankWindow.bank
        omega
  have hmiddle : 69*arenaSize b power s+77 ≤ middle fallbackU := by
    unfold middle
    omega
  have hleftLower : 69*arenaSize b power s+73 ≤ (p j).left.limit := by
    rw [hleft]
    omega
  have hUlower : 256+60*(b+16)*s ≤ arenaSize b power s := by
    rw [FixedScaleController.arenaSize]
    have hpow : 1 ≤ (s+3)^power := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hrows : (x j).size (e j) ≤ 12*(b+16)*s+3 := by
    have hjbound : j ≤ 6*(b+16)*s := by omega
    have hrawOld : rawOld ≤ 1 := by omega
    have hj2 : 2*j ≤ 12*(b+16)*s := by
      calc
        2*j ≤ 2*(6*(b+16)*s) := Nat.mul_le_mul_left 2 hjbound
        _ = 12*(b+16)*s := by ring
    have hsz := hOldSize
    omega
  have hUrows : 72*(b+16)*s ≤ 6*arenaSize b power s := by
    have hu := hUlower
    nlinarith
  have hroom : 3*arenaSize b power s+6*(x j).size (e j) ≤ (p j).left.limit := by
    have hm := hleftLower
    have hu := hUlower
    have hur := hUrows
    have hr := hrows
    nlinarith
  rcases hPublished with ⟨hwords, _, _, _, _, _, hRowsSize, _, hstartRows, _, _, _, _, _, _, _, _⟩
  have hrowcount : ((x j).rows (e j) (side j)).length ≤ (x j).size (e j) := hRowsSize
  have hstartRows' : start''+6*((x j).rows (e j) (side j)).length = (p j).left.limit := by
    simpa [← hx] using hstartRows
  have hrowMul : 6*((x j).rows (e j) (side j)).length ≤ 6*(x j).size (e j) :=
    Nat.mul_le_mul_left 6 hrowcount
  have hstartLarge : 3*arenaSize b power s ≤ start'' := by
    have hroom' : 3*arenaSize b power s+6*(x j).size (e j) ≤
        start''+6*((x j).rows (e j) (side j)).length := by omega
    omega
  have hTopSched := htop j hj
  have htopU : top ≤ arenaSize b power s := by omega
  have hCharges :
      wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j)+
      wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)
      ≤ 2*arenaSize b power s := by
    calc
      _ ≤ arenaSize b power s+arenaSize b power s := Nat.add_le_add hOldCharge hNewCharge
      _ = 2*arenaSize b power s := by omega
  have hTotal : top+wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j)+
      wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)
      ≤ 3*arenaSize b power s := by omega
  calc
    top+words''+wordCharge
        (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j)
        ≤ top+wordCharge (count (t j)+(x j).size (e j))*(x j).size (e j)+
            wordCharge (count (pack (t j) ((x j).rows (e j) (side j))).2+(y j).size (e j))*(y j).size (e j) := by
      exact Nat.add_le_add_right (Nat.add_le_add_left hwords _) _
    _ ≤ 3*arenaSize b power s := hTotal
    _ ≤ start'' := hstartLarge

