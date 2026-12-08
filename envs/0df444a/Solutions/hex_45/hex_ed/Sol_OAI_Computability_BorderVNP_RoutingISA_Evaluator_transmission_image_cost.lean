-- Prove2me | solution 1 for OAI.Computability.BorderVNP.RoutingISA.Evaluator.transmission_image_cost
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-12-08T21:40:31.78625+00:00
-- url     : https://prove2.me/submissions/022e53a4-c6e0-4e69-b830-dbb150e9e368

import Mathlib
import Definitions.hex_17.hex_d5.Def_BorderPrefix433D05
import Definitions.hex_a9.hex_20.Def_OAIQ682EF000

/- Derived from OpenAI, openai/math 3344da59991ed94f9ba711217b29c1d760badfa6
   (Apache 2.0). Adapted to Prove2Me, Lean 4.33.1. -/
set_option linter.all false
set_option autoImplicit false

namespace OAI.Computability.VPVNP.MotifGrid
end OAI.Computability.VPVNP.MotifGrid
namespace OAI.Computability.BorderVNP.CellSparse
end OAI.Computability.BorderVNP.CellSparse
namespace OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
end OAI.BinPackingGames.Foundations.Complexity.CookLevin.BoundedExecution
namespace OAI.Computability.BorderVNP.TeamTapeHandoff
end OAI.Computability.BorderVNP.TeamTapeHandoff
namespace OAI.Computability.BorderVNP.Shortening.StaticRows
end OAI.Computability.BorderVNP.Shortening.StaticRows
namespace OAI.Computability.BorderVNP.TeamTapeInputRoute
end OAI.Computability.BorderVNP.TeamTapeInputRoute
namespace OAI.Computability.BorderVNP.TeamLocalClock
end OAI.Computability.BorderVNP.TeamLocalClock
namespace OAI.Computability.BorderVNP.TeamPrivateFragment
end OAI.Computability.BorderVNP.TeamPrivateFragment
namespace OAI.Computability.BorderVNP.TeamRecords
end OAI.Computability.BorderVNP.TeamRecords
namespace OAI.Computability.VPVNP.LiveProgram
end OAI.Computability.VPVNP.LiveProgram
namespace OAI.Computability.BorderVNP.Packing.Directory
end OAI.Computability.BorderVNP.Packing.Directory
namespace OAI.Computability.BorderVNP.GeometryFrameEncoding
end OAI.Computability.BorderVNP.GeometryFrameEncoding
namespace OAI.Computability.BorderVNP.GridPlacement
end OAI.Computability.BorderVNP.GridPlacement
namespace OAI.Computability.BorderVNP.Crossing.Profile.Cell
end OAI.Computability.BorderVNP.Crossing.Profile.Cell
namespace OAI.Computability.BorderVNP.CellSparse.Packet.Source
end OAI.Computability.BorderVNP.CellSparse.Packet.Source
namespace OAI.Computability.BorderVNP.Crossing.CellBox
end OAI.Computability.BorderVNP.Crossing.CellBox
namespace OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
end OAI.Computability.BorderVNP.Packing.BankBoxOrdinal
-- OAI.Computability.BorderVNP.RoutingSchedule
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- The scheduled ordinal of a transmitted bit is its quotient by the relay period. -/
theorem ordinalEquiv_val (hR : 2 < R) (u w v : Fin R) (width : ℕ)
    (j : ↥(pairBits hR u w v width)) :
    (ordinalEquiv hR u w v width j).val = j.val / (R - 2) := by
  by_cases h : u ≠ w
  · have he : j.val ∈ pairBits hR u w v width := j.property
    have result (j' : ℕ) (mem : j' ∈ pairBits hR u w v width) : v ∈ pool u w := by
      rw [pairBits, dite_eq_left h] at mem
      exact (mem_filter.mp mem).2 ▸ (pool u w).orderEmbOfFin_mem _ _
    have hm := result j.val he
    simp [ordinalEquiv, h, hm]
  · have he : j.val ∈ pairBits hR u w v width := j.property
    simp [pairBits, h] at he

/-- The team's address calculation scans partner lengths, then adds the bit's
local ordinal. It can compute these lengths without visiting any individual wires. -/
theorem legEquiv_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val =
      (∑ i : Fin p.1.val,
        let w := Fin.castLE p.1.isLt.le i
        scheduledLength u w v (demand width u w)) +
      p.2.val / (R - 2) := by
  rw [← ordinalEquiv_val hR u p.1 v (demand width u p.1) p.2]
  exact finSigmaFinEquiv_apply (n := fun w ↦ scheduledLength u w v (demand width u w))
    ⟨p.1, ordinalEquiv hR u p.1 v _ p.2⟩

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingOffsets
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

private theorem skip_strictMono (m : ℕ) : StrictMono (skip m) := by
  intro a b hab
  unfold skip
  split_ifs <;> omega

private theorem skipEnds_eq {u w : Fin R} (h : u ≠ w) :
    skipEnds u w = (pool u w).orderEmbOfFin (pool_card h) := by
  apply orderEmbOfFin_unique
  · intro i
    have avoid {a b : ℕ} (hab : a < b) (j : ℕ) :
        skip b (skip a j) ≠ a ∧ skip b (skip a j) ≠ b := by
      unfold skip
      split_ifs <;> omega
    have tofin (v : Fin R) : skipEnds u w i ≠ v ↔ (skipEnds u w i).val ≠ v.val :=
      not_congr Fin.ext_iff
    simp only [pool, mem_erase, mem_univ, and_true]
    rw [tofin w, tofin u]
    change skip _ (skip _ _) ≠ w.val ∧ skip _ (skip _ _) ≠ u.val
    rcases lt_or_gt_of_ne h with hlt | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]
      exact (avoid hlt i.val).symm
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]
      exact avoid hgt i.val
  · intro i j hij
    exact skip_strictMono _ (skip_strictMono _ hij)

/-- Only one modulo and two comparisons with the endpoints are needed to
choose the intermediate team of a particular wire bit. -/
theorem relay_formula (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    (relay hR h j).val = skip (max u w).val (skip (min u w).val (j % (R-2))) := by
  unfold relay
  rw [← skipEnds_eq h]
  rfl

/-- Once the base table is stored, an individual wire does not scan other
wires or other teams to obtain its position. -/
theorem lookup_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val = baseOffset width u v p.1 + p.2.val / (R - 2) :=
  legEquiv_address hR width u v p

end Routing

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressProof
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The numeric endpoint calculation agrees with the order embedding of the
entire allowed relay pool. -/
theorem endpointRelay_eq {R : ℕ} (hR : 2 < R) {u other : Fin R} (h : u ≠ other) (j : ℕ) :
    endpointRelay R u other j = (Routing.relay hR h j).val := (Routing.relay_formula hR h j).symm

/-- The physical position of a scheduled bit is its ordinal in the leg bijection,
following the header and the earlier orientation of the same block. -/
theorem AddressTables.legPosition_eq {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : AddressTables hR width pub mem) {u v : Fin R}
    (bit : Routing.Hop hR width u v) :
    legPosition pub mem u v bit.1 (bit.2.val / (R-2)) =
      (Routing.legEquiv hR width u v bit).val + frameField pub mem 5 +
      (if v < u then Routing.legLoad hR width v u else 0) := by
  simp only [legPosition, h.teams, h.front, h.total, Routing.lookup_address]
  rfl

variable {w : ℕ}

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- The local shared branch makes exactly one binary choice, and its two stores use the
same chosen word. This also handles coinciding destination addresses. -/
theorem localShared_runs (s : Bank w) (m : Memory w) (b : Bool) :
    let v := if b then s 1 else s 2
    ∃ es t, Runs pub macros localShared s m es t (write s (write s m 13 v) 14 v) ∧
      traceCost es = 6 ∧ es.flatMap TeamRAM.Event.choices = [b] ∧ sameRange s t := by
  let z := effect b s m localShared
  have run := effect_runs pub macros b s m localShared (by decide)
  refine ⟨z.trace, z.bank, ?_, ?_, ?_, ?_⟩
  · cases b <;> simpa [z, localShared, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · cases b <;> rfl
  · cases b <;> rfl
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    cases b <;> simp [z, localShared, writeBit, Code.block, effect, h17, h19]

/-- A local delivery copies the real source bit at the current offset, and consumes no
private choices. -/
theorem localData_runs (s : Bank w) (m : Memory w) :
    ∃ es t, Runs pub macros localData s m es t (write s m 14 (m (s 12 + s 16).val)) ∧
      traceCost es = 4 ∧ es.flatMap TeamRAM.Event.choices = [] ∧ sameRange s t := by
  let z := effect false s m localData
  have run := effect_runs pub macros false s m localData (by decide)
  refine ⟨z.trace, z.bank, ?_, rfl, rfl, ?_⟩
  · simpa [z, localData, sourceBit, writeBit, write, Code.block, effect, BinaryOp.eval,
      Function.update] using run
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simp [z, localData, sourceBit, writeBit, effect, h17, h19]

/-- The recipient loads the actual physical word at the endpoint address and copies it
to the offset inside its own destination. -/
theorem receive_runs (peer dest : Reg) (hd : dest.val ≤ 16) (s : Bank w) (m : Memory w)
    (safe : (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s)) :
    ∃ es t, Runs pub macros (receive peer dest) s m es t
        (write s m dest (m (endpointNat peer pub s m))) ∧
      traceCost es ≤ (endpoint peer).slots + 3 ∧ sameRange s t := by
  obtain ⟨es,a,ra,cost,values⟩ := (endpoint peer).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint peer).evalNat_protected _ _ _
      (lo := 30) (by rfl) i (by omega))
  have at48 : (a 48).val = endpointNat peer pub s m := congrFun values 48
  let tail : Code := .seq (.load 19 48) (writeBit dest)
  let z := effect false a m tail
  have rr := effect_runs pub macros false a m tail (by
    simp only [tail, writeBit, DiagonalResidueRAM.straight, Bool.true_and]; rfl)
  have hm : z.mem = write s m dest (m (endpointNat peer pub s m)) := by
    have hdest : dest ≠ 19 := by intro he; subst dest; omega
    simp only [z, tail, writeBit, effect, Function.update, BinaryOp.eval, write]
    simp [hdest, at48, low dest hd, low 16 (by decide)]
  refine ⟨es ++ z.trace,z.bank,hm ▸ Runs.seq ra rr,?_,?_⟩
  · rw [cost_append]
    exact Nat.add_le_add_right cost 3
  · intro i hi
    have h17 : i ≠ 17 := by intro e; subst i; omega
    have h19 : i ≠ 19 := by intro e; subst i; omega
    simpa [z, tail, writeBit, effect, h17, h19] using low i hi

/-- A remote data origin can return exactly when the link bit equals the word at the
actual source address. No write is made by the sender. -/
theorem send_runs_iff (s : Bank w) (m : Memory w)
    (safe : (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)) :
    (∃ es t, Runs pub macros send s m es t m) ↔
      m (s 12 + s 16).val = m (endpointNat 10 pub s m) := by
  obtain ⟨es,a,ra,_,values⟩ := (endpoint 10).runReadOnly pub macros m s safe
  have low : sameRange s a := by
    intro i hi
    apply Fin.ext
    exact (congrFun values i).trans ((endpoint 10).evalNat_protected _ _ _
      (lo := 30) (by decide) i (by omega))
  have at48 : (a 48).val = endpointNat 10 pub s m := congrFun values 48
  let l := Function.update a 20 (m (a 48).val)
  let f := effect false l m sourceBit
  have r₁ := Runs.load pub macros 20 48 a m
  have r₂ := effect_runs pub macros false l m sourceBit (by decide)
  have v₁ : f.bank 19 = m (s 12 + s 16).val := by
    simp [f,l,sourceBit,effect,BinaryOp.eval, low 12 (by decide),low 16 (by decide)]
  have v₂ : f.bank 20 = m (endpointNat 10 pub s m) := by simp [f,l,sourceBit,effect,at48]
  constructor
  · rintro ⟨_,_,h⟩
    suffices weak : ∀ {es t mt}, Runs pub macros send s m es t mt →
        m (s 12+s 16).val = m (endpointNat 10 pub s m) from weak h
    intro es t mt h
    change Runs _ _ (.seq (endpoint 10) (.seq (.load 20 48)
      (.seq sourceBit (.ifEq 19 20 .nop .reject)))) _ _ _ _ _ at h
    cases h with
    | atom hc => cases hc
    | seq raddr tail =>
      obtain ⟨_, rfl, rfl⟩ := ra.unique_of_deterministic (by decide) raddr
      cases tail with
      | atom hc => cases hc
      | seq rload tail =>
        obtain ⟨_, he, hm⟩ := r₁.unique_of_deterministic (by decide) rload
        rw [← he, ← hm] at tail
        change Runs _ _ (.seq sourceBit (.ifEq 19 20 .nop .reject)) l m _ _ _ at tail
        cases tail with
        | atom hc => cases hc
        | seq rsrc chk =>
          obtain ⟨_, hbank, hmem⟩ := r₂.unique_of_deterministic (by decide) rsrc
          rw [← hbank, ← hmem] at chk
          by_contra hd
          have hn : f.bank 19 ≠ f.bank 20 := by simpa only [v₁,v₂] using hd
          cases chk with
          | atom hc => cases hc
          | ifEq hr =>
            change Runs _ _ (if f.bank 19 = f.bank 20 then .nop else .reject) _ _ _ _ _ at hr
            rw [ite_eq_right hn] at hr
            cases hr with | atom hc => cases hc
  · intro h
    have same : f.bank 19 = f.bank 20 := v₁.trans (h.trans v₂.symm)
    have chk : Runs pub macros (.ifEq 19 20 .nop .reject) f.bank f.mem
        [tick w,tick w] f.bank f.mem :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    exact ⟨_,_,Runs.seq ra (.seq r₁ (.seq r₂ chk))⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISAAddressFit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Physical array space, the fitted block position and fitted final address give
all no-wrap and division checks in the compiled leg address program. -/
theorem legAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (room : LegRoom w pub mem (s 32) (s 33) (s 34) (s 35)) :
    legAddress.safeReadOnly w pub mem s := by
  obtain ⟨frame,teamsPos,linkPos,distinct,stride,triple,pair,position,address⟩ := room
  have mulBound : s 32 * frameField pub mem 1 + s 33 ≤
      (s 32 * frameField pub mem 1 + s 33) * frameField pub mem 1 :=
    Nat.le_mul_of_pos_right _ teamsPos
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameSafe, readFrameFixed,
      Code.safeReadOnly, Code.evalNat, pairAddress, tripleAddress, addressOpFits, addressOp, reverse, localEnd] <;>
    simp only [tripleIndex, pairIndex, legPosition, routedAddress, reverse, localEnd, ite_true, ite_false,
      add_zero, true_implies, false_implies] at distinct triple pair position address
  all_goals repeat' first | apply physicalAddress_safe | apply And.intro
  all_goals first | assumption | omega | (simp (config := { decide := true }); first | assumption | rwa [localEnd])

/-- The positive relay period and fitted team count keep the quotient and both
ordinal skips in range. The selected leg then satisfies its own space checks. -/
theorem endpointAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (teams : 2 < frameField pub mem 1) (fits : frameField pub mem 1 < 2^w)
    (room : LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31)) (s 30)
      (s 31 / (frameField pub mem 1 - 2))) :
    endpointAddress.safeReadOnly w pub mem s := by
  have frame := room.frame
  have nonzero : w ≠ 0 := by rintro rfl; simp at frame
  have modBound := Nat.mod_lt (s 31) (by omega : 0 < frameField pub mem 1 - 2)
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_left side.le, max_eq_right side.le, Routing.skip, first, second,
        ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_right (le_of_not_gt side), max_eq_left (le_of_not_gt side), Routing.skip,
        first, second, ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A stored index has the form base plus an offset within the corresponding array. -/
theorem TableLayout.contains_offset (l : TableLayout) {a : TableArray} {i : ℕ} (hi : i < l.length a) :
    l.contains a (l.base a+i) := ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

/-- Prefix pair width is at most the sum of the original widths, independent of the number
of represented bits. -/
theorem TableLayout.pairWidth_le_sum (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i ≤ l.count) (key : ℕ) : l.pairWidth row i key ≤ ∑ j ∈ range l.count, (row j).width :=
  (Finset.sum_le_sum fun j _ => by split <;> omega).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableBounds
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

variable {l : TableLayout} {w : ℕ}

/-- Every interval member represents an actual word address. -/
theorem TableLayout.Allocated.address {a : TableArray} {i : ℕ} (al : l.Allocated w) (hi : l.contains a i) :
    i < 2^w := hi.2.trans_le (al.fits a)

/-- Cumulative pair width is monotone as more transmission records are scanned. -/
theorem TableLayout.pairWidth_mono (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    {i j : ℕ} (h : i ≤ j) : l.pairWidth row i key ≤ l.pairWidth row j key :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) fun _ _ _ => Nat.zero_le _

/-- A nonlocal record's whole interval fits in the unordered-pair table entry
at the end of the scheduling pass. -/
theorem TableLayout.ordinal_add_width_le (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.ordinal row i + (row i).width ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
  have h := l.pairWidth_mono row (l.pairKey (row i).first (row i).second) (i := i+1) hi
  simpa [TableLayout.ordinal, TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableAddressImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The word-level partner length equals the public schedule's list length. -/
theorem TableLayout.partnerLength_eq (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.partnerLength row u v j = Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j) := by
  simp only [TableLayout.partnerLength, u.isLt, v.isLt, j.isLt, and_self, dite_true]
  by_cases h : u = j
  · subst j
    simp [Routing.scheduledLength]
  · rw [Routing.demand, ite_eq_right h]
    rfl

/-- Every word of the cubic prefix array equals its corresponding abstract base offset. -/
theorem TableLayout.legPrefix_eq_baseOffset (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.legPrefix row u v j = Routing.baseOffset (l.widthMatrix row) u v j := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => l.partnerLength_eq row u v (Fin.castLE j.isLt.le i)

/-- The square array of used lengths agrees with the oriented load computed from actual
cyclic relay assignment. -/
theorem TableLayout.legPrefix_eq_legLoad (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (u v : Fin l.teams) : l.legPrefix row u v l.teams = Routing.legLoad hR (l.widthMatrix row) u v := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => (l.partnerLength_eq row u v j).trans (Routing.scheduledLength_eq ..)

/-- The constructed physical arrays satisfy the frame-addressed `AddressTables`
predicate consumed by the endpoint and relay code. -/
theorem TableLayout.Image.addressTables {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before after : ℕ → ℕ} (image : l.Image row before after) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    AddressTables al.teamCount (l.widthMatrix row) pub after := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub after i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  obtain ⟨ht,_,_,_,ho,hu,_⟩ := loaded
  refine ⟨(frame 1 (by decide)).trans ht, fun u v j => ?_, fun u v => ?_⟩
  · rw [frame 17 (by decide), ho, image.offsets _ u.isLt _ v.isLt _ j.isLt]
    exact l.legPrefix_eq_baseOffset row u v j
  · rw [frame 18 (by decide), hu, image.totals _ u.isLt _ v.isLt]
    exact l.legPrefix_eq_legLoad row al.teamCount u v

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.RoutingISATableIntervalImage
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A transmission's accessed fields lie in the actual allocated record array. -/
theorem TableLayout.contains_record {l : TableLayout} {i q : ℕ} (hi : i < l.count) (hq : q < 7) :
    l.contains .records (7*i+l.records+q) := by
  change l.records ≤ _ ∧ _ < l.records+7*l.count
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionStraight
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A path whose only destinations are scratch registers preserves the range state,
including on a path with arbitrary loads, stores and private guesses. -/
theorem Runs.sameRange {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.preservesRange = true) :
    Transmission.sameRange s t := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.preservesRange] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha hb
      split at ha <;> rename_i he
      · simp [TeamRAM.Instr.action] at ha
      · simp [TeamRAM.Instr.action] at ha; subst a
        cases bits <;> simp [he,TeamRAM.Instr.advance,TeamRAM.previous] at hb
        rw [← hb.1]
        intro i hi
        exact Function.update_of_ne (by have hh : 16 < d.val := of_decide_eq_true hc; intro e; subst i; omega) ..
    all_goals simp [Code.atom,TeamRAM.Instr.action] at ha
    all_goals subst a
    all_goals cases bits <;> simp [Code.atom,TeamRAM.Instr.advance,TeamRAM.previous] at hb
    all_goals try (rw [← hb.1]; exact fun _ _ => rfl)
    all_goals rw [← hb.1]; intro i hi
    all_goals exact Function.update_of_ne (by have hh := of_decide_eq_true hc; intro e; subst i; omega) ..
  | seq _ _ ih jh =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact fun i hi => (jh j i hi).trans (ih h i hi)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact ih (by split <;> assumption)
  | whileDone => exact fun _ _ => rfl
  | whileStep _ _ _ ih jh => exact fun i hi => (jh hc i hi).trans (ih hc i hi)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

/-- A selected bit handler realizes exactly the memory update at constant cost. -/
theorem role_runs (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
  have get {es t mt} (h : Runs pub macros mode.bitCode s m es t mt) :
      traceCost es ≤ mode.bitCode.slots ∧ sameRange s t := by
    exact ⟨h.cost_le_slots (by cases mode <;> decide), h.sameRange (by cases mode <;> decide)⟩
  cases mode with
  | sharedHere =>
    obtain ⟨es,t,r,_⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,get r⟩
  | dataHere =>
    obtain ⟨es,t,r,_⟩ := localData_runs pub macros s m
    exact ⟨es,t,r,get r⟩
  | receiveA =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 10 13 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | receiveB =>
    obtain ⟨es,t,r,_⟩ := receive_runs pub macros 9 14 (by decide) s m ok
    exact ⟨es,t,r,get r⟩
  | sendData =>
    obtain ⟨es,t,r⟩ := (send_runs_iff pub macros s m ok.1).mpr ok.2
    exact ⟨es,t,r,get r⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

variable {w : ℕ}

private theorem pop_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (d c : Reg) (hcd : c ≠ d) (h1 : (1 : Reg) ≠ d) :
    ∃ es, Runs pub macros (popWord d c) s m es (afterPop m s d c) m ∧ traceCost es = 2 := by
  have hload := Runs.load pub macros d c s m
  refine ⟨_,.seq hload (Runs.localStep _ rfl ?_),rfl⟩
  simp [Code.atom, BinaryOp.eval, afterPop,hcd,h1]

private theorem afterPop_apply (m : Memory w) (s : Bank w) (d c i : Reg) :
    afterPop m s d c i = if i=c then s c+s 1 else if i=d then m (s c).val else s i := by
  simp [afterPop,Function.update_apply]

/-- Fetching a range performs precisely the prescribed eight reads, leaves memory
unchanged, advances both cursors, and clears the within-range offset. -/
theorem loadRange_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h₁ : s 1 = 1) (h₀ : s 2 = 0) :
    ∃ es t, Runs pub macros loadRange s m es t m ∧ traceCost es = 17 ∧
      rangeBank t = rangeAt m (s 3) (s 6) ∧ t 3 = s 3 + 7 ∧ t 6 = s 6 + 1 ∧ t 16 = 0 ∧
      (∀ i : Reg, i.val ≤ 5 → i ≠ 3 → t i = s i) := by
  let s1 := afterPop m s 8 3
  obtain ⟨e0,r0,h0c⟩ := pop_runs pub macros m s 8 3 (by decide) (by decide)
  let s2 := afterPop m s1 9 3
  obtain ⟨e1,r1,h1c⟩ := pop_runs pub macros m s1 9 3 (by decide) (by decide)
  let s3 := afterPop m s2 10 3
  obtain ⟨e2,r2,h2c⟩ := pop_runs pub macros m s2 10 3 (by decide) (by decide)
  let s4 := afterPop m s3 11 3
  obtain ⟨e3,r3,h3c⟩ := pop_runs pub macros m s3 11 3 (by decide) (by decide)
  let s5 := afterPop m s4 12 3
  obtain ⟨e4,r4,h4c⟩ := pop_runs pub macros m s4 12 3 (by decide) (by decide)
  let s6 := afterPop m s5 13 3
  obtain ⟨e5,r5,h5c⟩ := pop_runs pub macros m s5 13 3 (by decide) (by decide)
  let s7 := afterPop m s6 14 3
  obtain ⟨e6,r6,h6c⟩ := pop_runs pub macros m s6 14 3 (by decide) (by decide)
  let s8 := afterPop m s7 15 6
  obtain ⟨e7,r7,h7c⟩ := pop_runs pub macros m s7 15 6 (by decide) (by decide)
  let t := Function.update s8 16 (s8 2)
  have rc : Runs pub macros (.copy 16 2) s8 m [tick w] t m := Runs.localStep _ rfl rfl
  refine ⟨_,t,r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq rc))))))),?_,?_,?_,?_,?_,?_⟩
  · simp only [cost_append,h0c,h1c,h2c,h3c,h4c,h5c,h6c,h7c]; rfl
  all_goals try
    intro i hi h3
    have above (a : Reg) (h : 5 < a.val) : i ≠ a := by intro e; subst i; omega
    simp (config := { decide := true }) [t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,above,h3]
  all_goals
    have addWord (i j : ℕ) : (Fin.ofNat _ i : Word w) + Fin.ofNat _ j = Fin.ofNat _ (i+j) :=
      Fin.ext (Nat.add_mod ..).symm
    have h2 : (1 : Word w) + 1 = 2 := addWord 1 1
    have h3 : (1 : Word w) + 2 = 3 := addWord 1 2
    have h4 : (1 : Word w) + 3 = 4 := addWord 1 3
    have h5 : (1 : Word w) + 4 = 5 := addWord 1 4
    have h6 : (1 : Word w) + 5 = 6 := addWord 1 5
    have h7 : (1 : Word w) + 6 = 7 := addWord 1 6
    simp (config := { decide := true }) [rangeBank,rangeAt,t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,h₁,h₀,add_assoc]
    all_goals simp only [h2,h3,h4,h5,h6,h7] <;> trivial

/-- The setup opcode table loads the relevant memory-frame words and sets both
loop constants independently of the incoming register bank. -/
theorem setup_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      t 0 = directoryFrame pub m 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 5 = 0 ∧
      t 3 = directoryFrame pub m 12 ∧ t 4 = directoryFrame pub m 13 ∧
      t 6 = directoryFrame pub m 20 := by
  let F (i : Word w) := m (pub 0 + i).val
  have read (d a scratch : Reg) (field : Word 8) (b : Bank w)
      (das : a ≠ scratch) :
      ∃ es u, Runs pub macros (readFrame d a scratch field) b m es u m ∧ traceCost es = 4 ∧
        u = Function.update (Function.update (Function.update b scratch (Fin.ofNat _ field.val))
          a (pub 0 + Fin.ofNat _ field.val)) d (F (Fin.ofNat _ field.val)) := by
    let s₁ := Function.update b a (pub 0)
    let s₂ := Function.update s₁ scratch (Fin.ofNat _ field.val)
    let s₃ := Function.update s₂ a (pub 0 + Fin.ofNat _ field.val)
    have eq : s₂ a = pub 0 := by simp [s₂,s₁,das]
    have eq₂ : s₂ scratch = Fin.ofNat _ field.val := Function.update_self ..
    have h3 : Runs pub macros (.binary .add a a scratch) s₂ m [tick w] s₃ m :=
      Runs.localStep _ rfl (by simp only [Code.atom, BinaryOp.eval, eq, eq₂]; rfl)
    have r₄ := Runs.load pub macros d a s₃ m
    refine ⟨_,_,Runs.seq (Runs.localStep _ rfl rfl) (.seq (Runs.localStep _ rfl rfl) (.seq h3 r₄)), rfl, ?_⟩
    simp [s₃,s₂,s₁,F,Function.update_comm das,Function.update_idem]
  obtain ⟨e0,s0,r0,h0,hs0⟩ := read 0 27 28 0 s (by decide)
  let s1 := Function.update s0 1 (1 : Word w)
  let s2 := Function.update s1 2 (0 : Word w)
  have r1 : Runs pub macros (.constant 1 1) s0 m [tick w] s1 m := Runs.localStep _ rfl rfl
  have r2 : Runs pub macros (.constant 2 0) s1 m [tick w] s2 m := Runs.localStep _ rfl rfl
  obtain ⟨e3,s3,r3,h3,hs3⟩ := read 3 27 28 12 s2 (by decide)
  obtain ⟨e4,s4,r4,h4,hs4⟩ := read 4 27 28 13 s3 (by decide)
  let s5 := Function.update s4 5 (s4 2)
  have r5 : Runs pub macros (.copy 5 2) s4 m [tick w] s5 m := Runs.localStep _ rfl rfl
  obtain ⟨e6,s6,r6,h6,hs6⟩ := read 6 27 28 20 s5 (by decide)
  refine ⟨_,s6,Runs.seq r0 (.seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 r6))))),?_,?_⟩
  · simp only [cost_append,h0,h3,h4,h6]; rfl
  · simp [hs6,s5,hs4,hs3,s2,s1,hs0,F,directoryFrame]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReadPreservation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

private theorem dest_ne_cursor {mode : Role} {d : Reg} (h : d ∈ mode.destinations) : d ≠ 16 := by
  intro he
  subst d
  cases mode <;> revert h <;> decide

/-- A single transmission update preserves every word outside its actual physical writes. -/
theorem Role.output_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (b : Bool) (a : ℕ)
    (outside : ∀ d ∈ mode.destinations, a ≠ (s d + s 16).val) :
    mode.output pub s m b a = m a := by
  cases mode with
  | sharedHere =>
    rw [Role.output,write,Function.update_of_ne (outside 14 (by decide)),
      write,Function.update_of_ne (outside 13 (by decide))]
  | dataHere | receiveB =>
    exact Function.update_of_ne (outside 14 (by decide)) ..
  | receiveA =>
    exact Function.update_of_ne (outside 13 (by decide)) ..
  | sendData => rfl

/-- A prefix of an addressed range leaves every word outside the selected destination
intervals unchanged. The endpoint sums may equal the word capacity at the exclusive end. -/
theorem rangeMemory_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k a : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (outside : ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+k ≤ a) :
    rangeMemory mode pub s m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeMemory,Role.output_eq_of_outside]
    · exact ih (fun d hd ↦ by have := fit d hd; omega)
        (fun d hd ↦ by have := outside d hd; omega)
    · intro d hd
      have hb := fit d hd
      have hk : k < 2^w := by omega
      have hs : (s d).val+k < 2^w := by omega
      rw [Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
        Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hs]
      have := outside d hd
      omega

end RoutingISA.Transmission

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission

variable {w : ℕ} {L : Layout}

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The emitted decision tree is the one used by the native evaluator. -/
theorem decision_code : decision.code = dispatch := rfl

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionModel
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

private theorem fields {r : Range w} {self : Word w} {s : Bank w} (hr : rangeBank s = r)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∀ i : Reg, i = 0 ∨ i = 1 ∨ i = 2 ∨ (8 ≤ i.val ∧ i.val ≤ 15) → s i = r.bank self i := by
  intro i hi
  subst r
  rcases hi with rfl | rfl | rfl | h
  · exact hself
  · exact h1
  · exact h0
  · rcases i with ⟨i,hi⟩
    obtain ⟨hlo,hhi⟩ := h
    interval_cases i <;> rfl

/-- Scratch contents cannot change which interval a team selects. -/
theorem Range.role_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    decision.role s = r.selected self := by
  have h := fields hr hself h1 h0
  simp only [Range.selected,decision,Decision.role,h 0 (by decide),h 1 (by decide),
    h 2 (by decide),h 8 (by decide),h 9 (by decide),h 10 (by decide)]

/-- The ideal memory after any number of processed bits is independent of scratch values
and the directory cursors. The endpoint address and source are re-read from the real memory
at that bit. -/
theorem Range.memory_eq {r : Range w} {s : Bank w} {self : Word w}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (mode : Role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) (k : ℕ) :
    rangeMemory mode pub s m bits k = rangeMemory mode pub (r.bank self) m bits k := by
  have h := fields hr hself h1 h0
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, ih]
    cases mode <;>
      simp only [Role.output,write,endpointNat_eq,Function.update_self,Function.update_of_ne (by decide : (1 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (2 : Reg) ≠ 16),Function.update_of_ne (by decide : (9 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (10 : Reg) ≠ 16),Function.update_of_ne (by decide : (12 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (13 : Reg) ≠ 16),Function.update_of_ne (by decide : (14 : Reg) ≠ 16),
        Function.update_of_ne (by decide : (15 : Reg) ≠ 16),
        h 1 (by decide),h 2 (by decide),h 9 (by decide),h 10 (by decide),h 12 (by decide),
        h 13 (by decide),h 14 (by decide),h 15 (by decide)]

/-- The forward dispatch theorem returns the pure addressed memory transformation of its row. -/
theorem Range.finished_eq {r : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    (hr : rangeBank s = r) (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : r.selected self = some role) (pub : Arg → Word w) (m : Memory w) (bits : ℕ → Bool) :
    finishedMemory role pub s m bits = r.apply self pub m bits := by
  rw [Range.apply,sel]
  cases role with
  | none => rfl
  | some mode =>
    change rangeMemory mode pub s m bits (s 11).val = rangeMemory mode pub (r.bank self) m bits r.width.val
    rw [Range.memory_eq hr hself h1 h0, show s 11 = r.width from congrArg Range.width hr]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionProgram
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

private theorem ready_of_allowed {row : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} {s : Bank w}
    (ok : row.allowed self pub m bits) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) :
    ∃ role, row.selected self = some role ∧ Ready role pub s m bits := by
  obtain ⟨role, sel, allow⟩ := ok
  refine ⟨role, sel, ?_⟩
  intro mode hmode j hj t ht
  have eq (i : Reg) (hi : i.val < 16) : t i = s i := by
    rw [ht i hi.le, Function.update_of_ne (by intro e; subst i; omega)]
  have tr : rangeBank t = row := by
    rw [← hr]
    simp only [rangeBank, eq 8 (by decide), eq 9 (by decide), eq 10 (by decide), eq 11 (by decide),
      eq 12 (by decide), eq 13 (by decide), eq 14 (by decide), eq 15 (by decide)]
  rw [Range.memory_eq hr hself h1 h0]
  exact allow mode hmode j ((congrArg Range.width hr) ▸ hj) t tr
    ((eq 0 (by decide)).trans hself) ((eq 1 (by decide)).trans h1) ((eq 2 (by decide)).trans h0)
    ((ht 16 (by decide)).trans (Function.update_self ..))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInverseBit
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

namespace Transmission

variable {w : ℕ}

/-- A canonical step has precisely the specified choices and physical effects. -/
theorem role_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  by_cases hs : mode = .sharedHere
  · subst mode
    obtain ⟨es,t,r,_,hb,hl⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,by simpa [Role.bits] using hb,hl,r.cost_le_slots (by decide)⟩
  · obtain ⟨es,t,r,hc,hl⟩ := role_runs mode pub macros s m b ok
    have hd : mode.bitCode.deterministic = true := by cases mode <;> first | decide | contradiction
    exact ⟨es,t,r, by simpa [Role.bits, hs] using Pins.noChoices r hd, hl, hc⟩

/-- A successful bit-handler return determines its permittedness, its exact memory
update, and its choice string. Sender agreement is inferred from the physical comparison. -/
theorem role_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : mode.addressSafe pub s m) {es t mt}
    (r : Runs pub macros mode.bitCode s m es t mt) :
    let b := (es.flatMap TeamRAM.Event.choices).headD false
    mode.permits pub s m ∧ mt = mode.output pub s m b ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  let b := (es.flatMap TeamRAM.Event.choices).headD false
  have hp : mode.permits pub s m := by
    cases mode with
    | sendData =>
      have hm := r.memory_eq_of_storeFree (by decide)
      exact ⟨safe, (send_runs_iff pub macros s m safe).mp ⟨es,t, hm ▸ r⟩⟩
    | sharedHere | dataHere | receiveA | receiveB => exact safe
  obtain ⟨fs,u,rr,hbits,hu,hcost⟩ := role_runs_bits mode pub macros s m b hp
  have compat : ∃ tail tail' : List Bool, fs.flatMap TeamRAM.Event.choices ++ tail =
      es.flatMap TeamRAM.Event.choices ++ tail' := by
    rw [hbits, Role.bits]
    by_cases h : mode = .sharedHere
    · simp only [h, ite_true]
      cases he : es.flatMap TeamRAM.Event.choices with
      | nil => exact ⟨[], [b], by simp⟩
      | cons v vs => exact ⟨vs, [], by simp [b, he]⟩
    · exact ⟨es.flatMap TeamRAM.Event.choices, [], by simp [h]⟩
  obtain ⟨u',v',he⟩ := compat
  obtain ⟨etr, eb, em⟩ := DiagonalResidueRAM.unique_returns (by cases mode <;> decide) rr r he
  exact ⟨hp, em.symm, (congrArg (List.flatMap TeamRAM.Event.choices) etr.symm).trans hbits, eb ▸ hu, etr ▸ hcost⟩

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInverseScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A loop invariant carrying the chronological binary choice stream. -/
theorem Runs.while_choices_invariant {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (cursor bound : Reg) (body : Code) (Inv : List Bool → Bank w → Memory w → Prop)
    (step : ∀ {bs s m es t mt}, Inv bs s m → s cursor < s bound →
      Runs pub macros body s m es t mt → Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt)
    (same : c = .whileLt cursor bound body) (bs : List Bool) (init : Inv bs s m) :
    Inv (bs ++ es.flatMap TeamRAM.Event.choices) t mt ∧ ¬t cursor < t bound := by
  induction run generalizing bs with
  | atom ha _ _ => subst same; cases ha
  | seq | ifEq | ifLt | choose => contradiction
  | whileDone hg => cases same; exact ⟨by simpa [tick] using init, hg⟩
  | whileStep hg r _ _ ih =>
    cases same
    simpa [tick, List.append_assoc] using ih rfl _ (step init hg r)

namespace Transmission

variable {w : ℕ}

/-- Choices beyond a prefix do not affect that prefix's actual memory. -/
theorem rangeMemory_congr (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    {a b : ℕ → Bool} {k : ℕ} (h : ∀ i < k, a i = b i) :
    rangeMemory mode pub s m a k = rangeMemory mode pub s m b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [rangeMemory, h k (by omega), ih (fun i hi => h i (by omega))]

private theorem prefixBits_update (mode : Role) (k : ℕ) (a : ℕ → Bool) (v : Bool) :
    mode.prefixBits k a ++ mode.bits v = mode.prefixBits (k+1) (Function.update a k v) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc, Function.update_self]
    congr 2
    funext i
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) ..).symm
  · simp [Role.prefixBits, Role.bits, h]

private theorem permits_congr (mode : Role) (pub : Arg → Word w) {s t : Bank w} {m : Memory w}
    (h : sameRange s t) (safe : mode.addressSafe pub t m) (ok : mode.permits pub s m) :
    mode.permits pub t m := by
  cases mode with
  | sendData =>
    refine ⟨safe, ?_⟩
    have eq := ok.2
    simpa only [endpointNat_eq, h 10 (by decide), h 12 (by decide), h 15 (by decide), h 16 (by decide)]
      using eq
  | sharedHere | dataHere | receiveA | receiveB => exact safe

/-- Every returning scan has the precise memory and guess effects of a permitted
role assignment. The guard's exit also fixes the final offset exactly. -/
theorem scan_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0) (safe : SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros (scan mode.bitCode) s m es t mt) :
    ∃ bits : ℕ → Bool, es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      mt = rangeMemory mode pub s m bits (s 11).val ∧ sameRange (Function.update s 16 (s 11)) t ∧
      Ready (some mode) pub s m bits := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let mem (bits : ℕ → Bool) (i : ℕ) := rangeMemory mode pub s m bits i
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ N, ∃ bits : ℕ → Bool, bs = mode.prefixBits i bits ∧
      sameRange (bank i) t ∧ mt = mem bits i ∧
      ∀ j < i, ∀ v, sameRange (bank j) v → mode.permits pub v (mem bits j)
  have cursor {i : ℕ} {v : Bank w} (hi : i ≤ N) (hv : sameRange (bank i) v) :
      (v 16).val = i ∧ (v 11).val = N := by
    have hfit := hi.trans_lt (s 11).isLt
    simp only [hv 16 (by decide), hv 11 (by decide), bank, N, Function.update_self,
      Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat, Nat.mod_eq_of_lt hfit, and_self]
  have step {bs v mv fs z mz} (init : Inv bs v mv) (guard : v 16 < v 11)
      (hr : Runs pub macros (.seq mode.bitCode (.binary .add 16 16 1)) v mv fs z mz) :
      Inv (bs ++ fs.flatMap TeamRAM.Event.choices) z mz := by
    obtain ⟨i, hi, bits, rfl, hv, rfl, hprev⟩ := init
    have hlt : i < N := by
      change (v 16).val < (v 11).val at guard
      simpa [(cursor hi hv).1,(cursor hi hv).2] using guard
    cases hr with
    | atom ha => cases ha
    | @seq _ _ _ _ gs u mu hs _ _ rbit rinc =>
      let b := (gs.flatMap TeamRAM.Event.choices).headD false
      let bits' := Function.update bits i b
      obtain ⟨hperm, hmem, hbits, hu, _⟩ := role_sound mode pub macros v _ (safe bits i hlt v hv) rbit
      change gs.flatMap TeamRAM.Event.choices = mode.bits b at hbits
      have inc : Runs pub macros (.binary .add 16 16 1) u mu [tick w]
          (Function.update u 16 (u 16 + u 1)) mu := Runs.localStep _ rfl rfl
      obtain ⟨einc, ebank, emem⟩ := inc.unique_of_deterministic (by decide) rinc
      subst hs; subst z; subst mz
      have earlier {j : ℕ} (hj : j ≤ i) : mem bits' j = mem bits j :=
        rangeMemory_congr mode pub s m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
      refine ⟨i+1, hlt, bits', ?_, ?_, ?_, ?_⟩
      · simp only [List.flatMap_append, tick, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, hbits]
        exact prefixBits_update mode i bits b
      · intro j hj
        by_cases he : j = 16
        · subst j
          simp only [Function.update_self, hu 16 (by decide), hu 1 (by decide), hv 1 (by decide),
            hv 16 (by decide), bank, Function.update_self, Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [bank, Function.update_of_ne he, hu j hj, hv j hj]
      · change mu = mode.output pub (bank i) (mem bits' i) (bits' i)
        rw [earlier le_rfl, show bits' i = b from Function.update_self .., hmem]
        exact OAI.Computability.BorderVNP.RoutingISA.Transmission.output_sameRange _ _ _ _ hv
      · intro j hj v' hv'
        have hji : j ≤ i := by omega
        rw [earlier hji]
        by_cases hji' : j = i
        · subst j
          apply permits_congr mode pub (fun k hk => (hv' k hk).trans (hv k hk).symm)
            (safe bits i hlt v' hv') hperm
        · exact hprev j (by omega) v' hv'
  have init : Inv [] s m := by
    refine ⟨0, Nat.zero_le _, fun _ => false, ?_, ?_, rfl, by simp⟩
    · simp [Role.prefixBits]
    · intro j _
      by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨⟨i,hi,bits,hbits,ht,rfl,perm⟩,exit⟩ :=
    r.while_choices_invariant 16 11 _ Inv step rfl [] init
  have hit : i = N := by
    change ¬(t 16).val < (t 11).val at exit
    rw [(cursor hi ht).1, (cursor hi ht).2] at exit
    omega
  subst i
  refine ⟨bits, by simpa using hbits, rfl, ?_, ?_⟩
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht
  · intro other he
    cases he
    exact perm

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionRowSafety
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

private theorem bank_atCursor (s : Bank w) (j : ℕ) (t : Bank w)
    (ht : sameRange (Function.update s 16 (Fin.ofNat _ j)) t) :
    rangeBank t = rangeBank s ∧ t 0 = s 0 ∧ t 1 = s 1 ∧ t 2 = s 2 ∧ t 16 = Fin.ofNat _ j := by
  have h (i : Reg) (hi : i.val < 16) : t i = s i :=
    (ht i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  refine ⟨?_, h 0 (by decide), h 1 (by decide), h 2 (by decide), (ht 16 (by decide)).trans (Function.update_self ..)⟩
  simp only [rangeBank, h 8 (by decide), h 9 (by decide), h 10 (by decide), h 11 (by decide),
    h 12 (by decide), h 13 (by decide), h 14 (by decide), h 15 (by decide)]

/-- The frame-level bound supplies the address-safety contract used to invert a scan. -/
theorem Range.safeScan {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w} {s : Bank w}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0) (mode : Role)
    (sel : decision.role s = some (some mode)) : SafeScan mode pub s m := by
  intro bits j hj t ht
  obtain ⟨hb,ha,hone,hzero,hcursor⟩ := bank_atCursor s j t ht
  have width : s 11 = row.width := congrArg Range.width hr
  rw [Range.memory_eq hr hself h1 h0]
  exact safe mode ((Range.role_eq hr hself h1 h0).symm.trans sel) bits j (width ▸ hj) t
    (hb.trans hr) (ha.trans hself) (hone.trans h1) (hzero.trans h0) hcursor

/-- A returned scan verifies the sender's equality for the descriptor, independently of
the scratch registers chosen to read that descriptor. -/
theorem Range.allowed_of_ready {row : Range w} {self : Word w} {pub : Arg → Word w} {m : Memory w}
    {s : Bank w} {bits : ℕ → Bool} {role : Option Role}
    (safe : row.arithmeticSafe self pub m) (hr : rangeBank s = row)
    (hself : s 0 = self) (h1 : s 1 = 1) (h0 : s 2 = 0)
    (sel : row.selected self = some role) (ok : Ready role pub s m bits) :
    row.allowed self pub m bits := by
  refine ⟨role,sel, ?_⟩
  intro mode he j hj t ht hteam hone hzero hoff
  subst role
  have hs := safe mode sel bits j hj t ht hteam hone hzero hoff
  cases mode with
  | sharedHere | dataHere | receiveA | receiveB => exact hs
  | sendData =>
    refine ⟨hs, ?_⟩
    let v := Function.update s 16 (Fin.ofNat _ j)
    have width : s 11 = row.width := congrArg Range.width hr
    have hcheck := (ok .sendData rfl j (width ▸ hj) v (fun _ _ => rfl)).2
    have hv : rangeBank v = row := (bank_atCursor s j v (fun _ _ => rfl)).1.trans hr
    have heq := ht.trans hv.symm
    have h10 : t 10 = v 10 := congrArg Range.teamB heq
    have h12 : t 12 = v 12 := congrArg Range.source heq
    have h15 : t 15 = v 15 := congrArg Range.ordinal heq
    have h16 : t 16 = v 16 := by simpa [v] using hoff
    rw [Range.memory_eq hr hself h1 h0] at hcheck
    simpa only [endpointNat_eq, h10, h12, h15, h16] using hcheck

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionTableChoices
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Future row assignments do not change a completed memory prefix. -/
theorem tableMemory_congr (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) {a b : ℕ → ℕ → Bool} {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableMemory rows self pub m a i = tableMemory rows self pub m b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableMemory, tableMemory, h i (by omega), ih (fun j hj => h j (by omega))]

/-- Future row assignments do not change a completed choice prefix. -/
theorem tableChoiceBits_congr (rows : ℕ → Range w) (self : Word w) {a b : ℕ → ℕ → Bool}
    {i : ℕ} (h : ∀ j < i, a j = b j) :
    tableChoiceBits rows self a i = tableChoiceBits rows self b i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [tableChoiceBits, tableChoiceBits, h i (by omega), ih (fun j hj => h j (by omega))]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionChoiceScan
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- One more bit appends precisely its possible private choice to the role's stream. -/
theorem Role.prefixBits_succ (mode : Role) (k : ℕ) (bits : ℕ → Bool) :
    mode.prefixBits (k+1) bits = mode.prefixBits k bits ++ mode.bits (bits k) := by
  by_cases h : mode = .sharedHere
  · simp only [Role.prefixBits, Role.bits, h, ite_true, List.ofFn_succ', List.concat_eq_append,
      Fin.val_last, Fin.val_castSucc]
  · simp [Role.prefixBits, Role.bits, h]

/-- For each permitted assignment, there is an actual returning scan with precisely
the assigned chronological choices, final memory, and endpoint cursor. -/
theorem scan_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready (some mode) pub s m bits) :
    ∃ es t, Runs pub macros (scan mode.bitCode) s m es t (rangeMemory mode pub s m bits (s 11).val) ∧
      es.flatMap TeamRAM.Event.choices = mode.prefixBits (s 11).val bits ∧
      sameRange (Function.update s 16 (s 11)) t ∧
      traceCost es ≤ (s 11).val*(mode.bitCode.slots+2)+1 := by
  let N := (s 11).val
  let bank (i : ℕ) := Function.update s 16 (Fin.ofNat _ i)
  let M := rangeMemory mode pub s m bits
  have go (k i : ℕ) (hi : i+k=N) (v : Bank w) (hv : sameRange (bank i) v) :
      ∃ es t, Runs pub macros (scan mode.bitCode) v (M i) es t (M N) ∧
        mode.prefixBits i bits ++ es.flatMap TeamRAM.Event.choices = mode.prefixBits N bits ∧
        sameRange (bank N) t ∧ traceCost es ≤ k*(mode.bitCode.slots+2)+1 := by
    induction k generalizing i v with
    | zero =>
      have e : i = N := by omega
      subst i
      have guard : ¬v 16 < v 11 := by
        change ¬(v 16).val < (v 11).val
        simp [hv 16 (by decide), hv 11 (by decide), bank, N]
      exact ⟨_,v,.whileDone guard,by simp [tick],hv,by simp only [Nat.zero_mul, Nat.zero_add]; exact le_rfl⟩
    | succ k ih =>
      have hlt : i<N := by omega
      have guard : v 16 < v 11 := by
        change (v 16).val < (v 11).val
        simpa only [hv 16 (by decide), hv 11 (by decide), bank, Function.update_self,
          Function.update_of_ne (by decide : (11 : Reg) ≠ 16), Fin.val_ofNat,
          Nat.mod_eq_of_lt (hlt.trans (s 11).isLt)] using hlt
      obtain ⟨es,u,r,bs,hu,ct⟩ := role_runs_bits mode pub macros v (M i) (bits i)
        (ok mode rfl i hlt v hv)
      let z := Function.update u 16 (u 16 + u 1)
      have hm : mode.output pub v (M i) (bits i) = M (i+1) := OAI.Computability.BorderVNP.RoutingISA.Transmission.output_sameRange _ _ _ _ hv
      rw [hm] at r
      have inc : Runs pub macros (.binary .add 16 16 1) u (M (i+1)) [tick w] z (M (i+1)) :=
        Runs.localStep _ rfl rfl
      have hz : sameRange (bank (i+1)) z := by
        intro j hj
        by_cases he : j=16
        · subst j
          simp only [z, bank, Function.update_self, hu 16 (by decide), hu 1 (by decide),
            hv 16 (by decide), hv 1 (by decide), Function.update_of_ne (by decide : (1 : Reg) ≠ 16), h1]
          exact Fin.ext (Nat.add_mod ..).symm
        · simp only [z, bank, Function.update_of_ne he, hu j hj, hv j hj]
      obtain ⟨fs,t,rr,bf,ht,cf⟩ := ih (i+1) (by omega) z hz
      refine ⟨_, t, Runs.whileStep guard (r.seq inc) rr, ?_, ht, ?_⟩
      · simpa only [tick, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.nil_append,
          List.append_nil, bs, Role.prefixBits_succ, List.append_assoc] using bf
      · change 1+traceCost ((es++[tick w])++fs) ≤ _
        rw [cost_append, cost_append, Nat.succ_mul]
        change 1+(traceCost es+1+traceCost fs) ≤ _
        omega
  have init : sameRange (bank 0) s := fun j _ => by by_cases he : j=16 <;> simp [bank, he, h0]
  obtain ⟨es,t,rr,bs,ht,ct⟩ := go N 0 (by omega) s init
  refine ⟨es,t,rr, ?_, ?_,ct⟩
  · have e : mode.prefixBits 0 bits = [] := by simp [Role.prefixBits]
    simpa only [e, List.nil_append] using bs
  · simpa only [bank,N,Fin.ofNat_val_eq_self] using ht

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInverseDispatch
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Exact choices in the forward dispatch of a permitted role. -/
theorem Decision.run_bits {D : Decision} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (bits : ℕ → Bool) {role : Option Role}
    (hrole : D.role s = some role) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (ok : Ready role pub s m bits) :
    ∃ es t, Runs pub macros D.code s m es t (finishedMemory role pub s m bits) ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D with
  | invalid => cases hrole
  | skip => cases hrole; exact ⟨_,_,Runs.localStep _ rfl rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    cases hrole
    obtain ⟨es,t,r,hb,hl,hc⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    exact ⟨es,t,r,hb,fun i hi => (hl i hi.le).trans
      (Function.update_of_ne (fun he => by subst i; omega) ..),by simpa [Decision.depth,payloadCost] using hc⟩
  | test x y a b iha ihb =>
    by_cases eq : s x = s y
    · obtain ⟨es,t,r,bs,hl,hc⟩ := iha (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_left eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega
    · obtain ⟨es,t,r,bs,hl,hc⟩ := ihb (by simpa [Decision.role,eq] using hrole)
      refine ⟨_,t,.ifEq (by rw [ite_eq_right eq]; exact r), by simpa [tick] using bs, hl, ?_⟩
      change 1 + traceCost es ≤ 1 + max a.depth b.depth + _ + 1
      omega

/-- Every returning dispatch selected a valid role. Its chronological choice word gives
the local assignment, and each source comparison in its actual scan succeeded. -/
theorem Decision.sound (D : Decision) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h1 : s 1 = 1) (h0 : s 16 = 0)
    (safe : ∀ mode, D.role s = some (some mode) → SafeScan mode pub s m)
    {es t mt} (r : Runs pub macros D.code s m es t mt) :
    ∃ role : Option Role, ∃ bits : ℕ → Bool, D.role s = some role ∧
      Ready role pub s m bits ∧ mt = finishedMemory role pub s m bits ∧
      es.flatMap TeamRAM.Event.choices = optionBits role (s 11).val bits ∧
      (∀ i : Reg, i.val < 16 → t i = s i) ∧ traceCost es ≤ D.depth + payloadCost role (s 11).val + 1 := by
  induction D generalizing es t mt with
  | invalid => cases r with | atom ha => cases ha
  | skip =>
    have canon : Runs pub macros .nop s m [tick w] s m := Runs.localStep _ rfl rfl
    obtain ⟨rfl,rfl,rfl⟩ := canon.unique_of_deterministic (by decide) r
    exact ⟨none,fun _ => false,rfl,(fun _ h => by cases h),rfl,rfl,fun _ _ => rfl,le_rfl⟩
  | active mode =>
    obtain ⟨bits,hb,hm,hl,ok⟩ := scan_sound mode pub macros s m h1 h0 (safe mode rfl) r
    obtain ⟨fs,u,forward,fb,_,ct⟩ := scan_runs_bits mode pub macros s m bits h1 h0 ok
    have hb' : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [hb,fb]
    have tag : ∀ i, (scan mode.bitCode).program.tag i = .native := by cases mode <;> decide
    have eq := (DiagonalResidueRAM.unique_returns tag forward r hb').1
    refine ⟨some mode,bits,rfl,ok,hm,hb,fun i hi => ?_,by simpa [Decision.depth,payloadCost,← eq] using ct⟩
    exact (hl i hi.le).trans (Function.update_of_ne (fun he => by subst i; omega) ..)
  | test x y a b iha ihb =>
    change Runs _ _ (.ifEq x y a.code b.code) _ _ _ _ _ at r
    cases r with
    | atom ha => cases ha
    | @ifEq _ _ _ _ _ _ fs _ _ hr =>
      by_cases he : s x = s y
      · rw [ite_eq_left he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := iha
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega
      · rw [ite_eq_right he] at hr
        obtain ⟨role,bits,sel,ok,hm,bs,hl,ct⟩ := ihb
          (fun mode h => safe mode (by simpa [Decision.role,he] using h)) hr
        refine ⟨role,bits,by simpa [Decision.role,he] using sel,ok,hm,by simpa [tick] using bs,hl,?_⟩
        change 1+traceCost fs ≤ 1+max a.depth b.depth+_+1
        omega

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionInverseRow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

private theorem choiceBits_eq {row : Range w} {s : Bank w} {self : Word w} {role : Option Role}
    {bits : ℕ → Bool} (hr : rangeBank s = row) (sel : row.selected self = some role) :
    row.choiceBits self bits = optionBits role (s 11).val bits := by
  have hw : row.width = s 11 := (congrArg Range.width hr).symm
  cases role with
  | none => simp [Range.choiceBits, sel, optionBits]
  | some mode => simp [Range.choiceBits, sel, optionBits, Role.prefixBits, hw]

/-- A prescribed permitted row assignment executes with exactly its ordered choice list. -/
theorem directory_step_bits {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {r : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = r)
    (bits : ℕ → Bool) (ok : r.allowed self pub m bits) :
    ∃ es t, Runs pub macros step s m es t (r.apply self pub m bits) ∧
      es.flatMap TeamRAM.Event.choices = r.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + r.teamCost self := by
  obtain ⟨es,a,load,hc,ha,ha3,ha6,hoff,hkeep⟩ := loadRange_runs pub macros s m hs.one hs.zero
  have hr : rangeBank a = r := by rwa [hs.baseAddr, hs.ordinal, table] at ha
  have ateam := (hkeep 0 (by decide) (by decide)).trans hs.team
  have aone := (hkeep 1 (by decide) (by decide)).trans hs.one
  have azero := (hkeep 2 (by decide) (by decide)).trans hs.zero
  obtain ⟨role,sel,hready⟩ := OAI.Computability.BorderVNP.RoutingISA.Transmission.ready_of_allowed ok hr ateam aone azero
  obtain ⟨fs,b,dispatch,bs,low,hf⟩ := Decision.run_bits pub macros a m bits
    ((Range.role_eq hr ateam aone azero).trans sel) aone hoff hready
  rw [decision_code, Range.finished_eq hr ateam aone azero sel] at dispatch
  let t := Function.update b 5 (b 5 + b 1)
  have inc : Runs pub macros (.binary .add 5 5 1) b (r.apply self pub m bits) [tick w] t
      (r.apply self pub m bits) := Runs.localStep _ rfl rfl
  refine ⟨_,t,load.seq (dispatch.seq inc),?_,?_,?_⟩
  · have hb := Pins.noChoices load (by decide)
    simp only [List.flatMap_append, hb, bs, tick, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil]
    exact (choiceBits_eq hr sel).symm
  · have same (j : Reg) (hj : j.val < 16) (h5 : j ≠ 5) : t j = a j :=
      (Function.update_of_ne h5 ..).trans (low j hj)
    refine ⟨(same 0 (by decide) (by decide)).trans ateam, (same 1 (by decide) (by decide)).trans aone,
      (same 2 (by decide) (by decide)).trans azero, ?_, ?_, ?_, ?_⟩
    · rw [same 3 (by decide) (by decide), ha3, hs.baseAddr]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
    · exact (same 4 (by decide) (by decide)).trans ((hkeep 4 (by decide) (by decide)).trans hs.bound)
    · have h5 := hkeep 5 (by decide) (by decide)
      have hfit : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt count.isLt
      simp only [t,Function.update_self,low 5 (by decide),low 1 (by decide),aone,h5,
        Fin.val_add, hs.index]
      have hw : 1 < 2^w := by omega
      simp [Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hfit]
    · rw [same 6 (by decide) (by decide), ha6, hs.ordinal]
      simp only [cursorAt, add_nsmul, one_nsmul, add_assoc]
  · have hp : r.teamCost self = payloadCost role (a 11).val := by
      rw [Range.teamCost, sel, ← congrArg Range.width hr]
      rfl
    rw [cost_append,cost_append,hc,hp]
    change 17 + (traceCost fs + 1) ≤ _
    omega

private theorem row_assignment {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits := by
  change Runs _ _ (.seq loadRange (.seq dispatch (.binary .add 5 5 1))) _ _ _ _ _ at r
  cases r with
  | atom ha => cases ha
  | @seq _ _ _ _ ls a ma rs _ _ load tail =>
    obtain ⟨fs,u,ref,_,hr,_,_,hoff,hlow⟩ := loadRange_runs pub macros s m hs.one hs.zero
    obtain ⟨etr,eb,em⟩ := ref.unique_of_deterministic (by decide) load
    subst a; subst ma
    have hrow : rangeBank u = row := by rwa [hs.baseAddr,hs.ordinal,table] at hr
    have hteam := (hlow 0 (by decide) (by decide)).trans hs.team
    have h1 := (hlow 1 (by decide) (by decide)).trans hs.one
    have h0 := (hlow 2 (by decide) (by decide)).trans hs.zero
    cases tail with
    | atom ha => cases ha
    | @seq _ _ _ _ gs v mv is _ _ dispatchRun inc =>
      rw [← decision_code] at dispatchRun
      obtain ⟨role,bits,sel,ok,_,bs,_,_⟩ := Decision.sound decision pub macros u m h1 hoff
        (Range.safeScan safe hrow hteam h1 h0) dispatchRun
      have selected := (Range.role_eq hrow hteam h1 h0).symm.trans sel
      refine ⟨bits,Range.allowed_of_ready safe hrow hteam h1 h0 selected ok,?_⟩
      rw [choiceBits_eq hrow selected]
      simp only [List.flatMap_append, Pins.noChoices load (by decide), Pins.noChoices inc (by decide),
        List.nil_append, List.append_nil,bs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- The entire transmission row uses the native instruction table. -/
theorem directory_step_native : ∀ pc, step.program.tag pc = .native := by decide

/-- Every returned directory row decodes a permitted assignment, including the actual
sender comparison. Its trace, register advance, memory and cost agree with replay of
that assignment. -/
theorem directory_step_sound {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {self base count ord : Word w} {i : ℕ} {row : Range w}
    (hs : AtRow self base count ord i s) (hi : i < count.val)
    (table : rangeAt m (cursorAt base 7 i) (cursorAt ord 1 i) = row)
    (safe : row.arithmeticSafe self pub m) {es t mt} (r : Runs pub macros step s m es t mt) :
    ∃ bits : ℕ → Bool, row.allowed self pub m bits ∧ mt = row.apply self pub m bits ∧
      es.flatMap TeamRAM.Event.choices = row.choiceBits self bits ∧
      AtRow self base count ord (i+1) t ∧ traceCost es ≤ 19 + decision.depth + row.teamCost self := by
  obtain ⟨bits,ok,bs⟩ := row_assignment hs table safe r
  obtain ⟨fs,u,rr,bf,hr,hc⟩ := directory_step_bits (macros := macros) hs hi table bits ok
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = es.flatMap TeamRAM.Event.choices ++ [] := by rw [bf,bs]
  obtain ⟨et,eb,em⟩ := DiagonalResidueRAM.unique_returns directory_step_native rr r he
  exact ⟨bits,ok,em.symm,bs,eb ▸ hr,et ▸ hc⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionLegRoom
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem rowMajor_lt {a b m n : ℕ} (ha : a < m) (hb : b < n) :
    a*n+b < m*n := by
  calc
    a*n+b < (a+1)*n := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ ha

/-- A routed hop on an incident physical link fits the triple and pair tables,
the assigned two-direction block, and the initialized processor address space.
The caller can be either the endpoint or its relay. -/
theorem hopLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w) {u v : Fin f.teams}
    (caller : f.team = u.val ∨ f.team = v.val) (distinct : u ≠ v)
    (block : f.header + Routing.legLoad fit.three width u v +
      Routing.legLoad fit.three width v u ≤ f.capacity) (bit : Routing.Hop fit.three width u v) :
    LegRoom w pub mem u v bit.1 (bit.2.val / (f.teams-2)) := by
  obtain ⟨h0, h1, _, h3, h4, h5, _⟩ := im
  have hbase : pub 0 + 18 < 2^w := by have := fit.frame; have := fit.out; omega
  have hinput := fit.input
  have hstride : f.stride < 2^w :=
    (Nat.le_mul_of_pos_left _ fit.procs).trans_lt (by omega : f.processors*f.stride < 2^w)
  have hlink : f.link ≤ f.stride :=
    (Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)).trans
      (Nat.le_add_left ..)
  have hcap : f.capacity < 2^w := by
    rw [BroadcastFrame.capacity, Nat.mul_comm]
    exact (Nat.mul_le_mul_left f.processors hlink).trans_lt (by omega)
  have hteam : u.val ≠ v.val := fun e => distinct (Fin.ext e)
  let partner := if f.team = u.val then v.val else u.val
  have hp : partner < f.teams := by unfold partner; split <;> exact Fin.isLt _
  have hd : partner ≠ f.team := by
    unfold partner
    rcases caller with h | h <;> simp [h, hteam, Ne.symm hteam]
  let pos := legPosition pub mem u v bit.1 (bit.2.val / (f.teams-2))
  have hpos : pos < f.capacity := by
    dsimp only [pos]
    rw [tab.legPosition_eq, h5]
    have hr := (Routing.legEquiv fit.three width u v bit).isLt
    split <;> omega
  have ht : (u.val*f.teams+v.val)*f.teams+bit.1.val < f.teams^3 := by
    simpa only [pow_succ, pow_zero, one_mul] using
      rowMajor_lt (rowMajor_lt u.isLt v.isLt) bit.1.isLt
  have hpidx : v.val*f.teams+u.val < f.teams^2 := by
    simpa only [pow_two] using rowMajor_lt v.isLt u.isLt
  refine ⟨hbase, by rw [h1]; have := fit.three; omega, h4 ▸ fit.width, ?_, ?_, ?_, ?_,
    hpos.trans hcap, ?_⟩
  · simpa only [h0] using hd
  · simpa only [h1, h3, h4, BroadcastFrame.stride] using hstride
  · simp only [tripleIndex, h1]
    omega
  · intro _
    simp only [pairIndex, h1]
    omega
  · have ha := f.addr_lt_input fit hp hd hpos
    simpa only [routedAddress, h0, h1, h3, h4, BroadcastFrame.addr, partner, pos] using
      ha.trans_le (hinput.trans (by omega : pub 0 ≤ 2^w))

/-- The endpoint's actual cyclic relay and floor quotient select an in-range
hop for every ordinal of its demand. -/
theorem endpointLegRoom (f : BroadcastFrame) {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ}
    (im : f.At pub mem) (fit : f.Fits w (pub 0)) {width : Fin f.teams → Fin f.teams → ℕ}
    (tab : AddressTables fit.three width pub mem)
    (tripleFit : frameField pub mem 17 + f.teams^3 ≤ 2^w)
    (pairFit : frameField pub mem 18 + f.teams^2 ≤ 2^w)
    (capacity : ∀ v : Fin f.teams, v.val ≠ f.team → f.usedPrefix fit width v ≤ f.capacity)
    (peer : Fin f.teams) (hd : f.team ≠ peer.val) (j : ℕ)
    (hj : j < Routing.demand width ⟨f.team,fit.own⟩ peer) :
    LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) peer j)
      peer (j/(frameField pub mem 1-2)) := by
  let u : Fin f.teams := ⟨f.team,fit.own⟩
  have ends : u ≠ peer := fun e => hd (congrArg Fin.val e)
  let v := Routing.relay fit.three ends j
  have relay_ne : v ≠ u := (Routing.relay_ne_endpoints fit.three ends j).1
  have bit : j ∈ Routing.pairBits fit.three u peer v (Routing.demand width u peer) := by
    simpa only [Routing.pairBits, dite_eq_left ends, Finset.mem_filter, Finset.mem_range, v, and_true] using hj
  let hop : Routing.Hop fit.three width u v := ⟨peer,⟨j,bit⟩⟩
  have room := hopLegRoom f im fit tab tripleFit pairFit (Or.inl rfl) relay_ne.symm
    (capacity v (fun e => relay_ne (Fin.ext e))) hop
  rw [im.1, im.2.1, endpointRelay_eq fit.three ends]
  exact room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSafeTables
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The stored base address and dimension words survive any writes outside the table. -/
theorem KeepsSchedule.field {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {i : ℕ} (hi : i ≤ 25) :
    frameField pub m' i = frameField pub m i := keep _ (Or.inl ⟨_,hi,rfl⟩)

/-- A scan with separated destination slots preserves the complete broadcast frame. -/
theorem KeepsSchedule.broadcast {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {f : BroadcastFrame} (h : f.At pub m) : f.At pub m' := by
  simpa only [BroadcastFrame.At, keep.field (by decide : 0 ≤ 25), keep.field (by decide : 1 ≤ 25),
    keep.field (by decide : 2 ≤ 25), keep.field (by decide : 3 ≤ 25),
    keep.field (by decide : 4 ≤ 25), keep.field (by decide : 5 ≤ 25), keep.field le_rfl] using h

/-- All oriented prefix and load words still agree with the same mathematical hop bijections. -/
theorem KeepsSchedule.addressTables {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') {hR : 2<R} {width : Fin R → Fin R → ℕ}
    (tab : AddressTables hR width pub m) : AddressTables hR width pub m' := by
  refine ⟨(keep.field (by decide)).trans tab.teams, ?_, ?_⟩
  · intro u v j
    rw [keep.field (by decide : 17 ≤ 25)]
    exact (keep _ (.inr (.inl ⟨u,v,j,rfl⟩))).trans (tab.front u v j)
  · intro u v
    rw [keep.field (by decide : 18 ≤ 25)]
    exact (keep _ (.inr (.inr ⟨u,v,rfl⟩))).trans (tab.total u v)

/-- Every prefix of a valid destination range preserves the routing data if its actual
writable intervals fit in memory and are disjoint from the relevant read words. -/
theorem rangeMemory_keepsSchedule {w R : ℕ} (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k : ℕ) (hk : k ≤ (s 11).val)
    (fit : ∀ d ∈ mode.destinations, (s d).val+(s 11).val ≤ 2^w)
    (apart : ∀ a, scheduleRead (readings pub) (readings m) R a →
      ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+(s 11).val ≤ a) :
    KeepsSchedule (readings pub) R (readings m) (readings (rangeMemory mode pub s m bits k)) := by
  intro a ha
  exact congrArg Fin.val (rangeMemory_eq_of_outside mode pub s m bits k a
    (fun d hd => by have := fit d hd; omega)
    (fun d hd => by have := apart a ha d hd; omega))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSafe
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Retaining the addressed routing cells preserves every numerical and table fact. -/
theorem Schedule.of_keeps {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m m' : Memory w} (a : Schedule f width pub m)
    (keep : KeepsSchedule (readings pub) f.teams (readings m) (readings m')) :
    Schedule f width pub m' :=
  ⟨keep.broadcast a.frame, a.fit, keep.addressTables a.table,
    (keep.field (by decide : 17 ≤ 25)) ▸ a.triple, (keep.field (by decide : 18 ≤ 25)) ▸ a.pair, a.capacity⟩

/-- Forming the peer and ordinal registers and then running the complete endpoint-address
routine is safe for any actual bit in the mathematical demand list. -/
theorem endpoint_safe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) (s : Bank w)
    (peer : Reg) (v : Fin f.teams) (hv : (s peer).val = v.val)
    (hd : f.team ≠ v.val) (hword : (s 15).val+(s 16).val < 2^w)
    (hj : (s 15).val+(s 16).val < Routing.demand width ⟨f.team,a.fit.own⟩ v) :
    (endpoint peer).safeReadOnly w (readings pub) (readings m) (readings s) := by
  let state := Function.update (Function.update (readings s) (30 : Reg) (readings s peer))
    (31 : Reg) (readings s 15+readings s 16)
  have hs30 : state 30 = v.val := by simpa only [state, Function.update_of_ne (by decide : (30 : Reg) ≠ 31),
    Function.update_self] using (show readings s peer = v.val from hv)
  have hs31 : state 31 = (s 15).val+(s 16).val := Function.update_self ..
  have room := endpointLegRoom f a.frame a.fit a.table a.triple a.pair a.capacity v hd _ hj
  have teams := a.frame.2.1
  have endSafe := endpointAddress_safe (readings pub) (readings m) state
    (teams ▸ a.fit.three) ((m ((pub 0).val+1)).isLt) (by rw [hs30,hs31]; exact room)
  change True ∧ addressOpFits w .add (readings s 15) (readings s 16) ∧ _
  exact ⟨trivial, hword, endSafe⟩

private theorem peerReg_eq (r : Range w) (mode : Role) (t : Bank w) (hr : rangeBank t = r) :
    t (peerReg mode) = peerWord r mode := by
  cases mode <;> first | exact congrArg Range.teamA hr | exact congrArg Range.teamB hr

/-- Address safety for the bit in register 16 after loading a well-formed descriptor.
No arithmetic or endpoint acceptance premise appears here. -/
theorem Role.addressSafe_of_schedule {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} (a : Schedule f width pub m) {r : Range w}
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team) (mode : Role)
    (sel : r.selected self = some (some mode)) (t : Bank w) (hrow : rangeBank t = r)
    (hj : (t 16).val < r.width.val) : mode.addressSafe pub t m := by
  by_cases rem : remote mode
  · obtain ⟨hne, hends⟩ := selected_remote sel rem
    have hp := peerReg_eq r mode t hrow
    have ho : (t 15).val = r.ordinal.val := congrArg (fun (q : Range w) => q.ordinal.val) hrow
    have hw : (t 15).val+(t 16).val < 2^w := by have := span.word hne; omega
    have sd := span.demand hne
    have ep : (endpoint (peerReg mode)).safeReadOnly w (readings pub) (readings m) (readings t) := by
      rcases hends with ⟨rfl,e⟩ | ⟨rfl,e⟩
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamA.val, span.first⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamB.val, span.second⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne) hw
        rw [hf, ho]
        omega
      · have hf : (⟨f.team, a.fit.own⟩ : Fin f.teams) = ⟨r.teamB.val, span.second⟩ := Fin.ext hs.symm
        apply endpoint_safe_of_schedule a t (peerReg mode) ⟨r.teamA.val, span.first⟩
          (congrArg Fin.val (hp.trans e)) (hs ▸ Fin.val_ne_of_ne hne.symm) hw
        rw [hf, ho]
        have symm (u v : Fin f.teams) : Routing.demand width u v = Routing.demand width v u := by
          by_cases he : u = v
          · subst v; rfl
          · simp [Routing.demand, he, Ne.symm he, min_comm u v, max_comm u v]
        rw [symm]
        omega
    cases mode <;> first | exact ep | trivial
  · cases mode <;> simp_all [remote,Role.addressSafe]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionReady
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Every selected role and every genuine in-range offset has safe endpoint arithmetic.
This includes intermediate memory after all earlier updates in this range. -/
theorem Range.arithmeticSafe_of_tables {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (sep : r.scheduleSeparated self pub m f.teams) : r.arithmeticSafe self pub m := by
  intro mode sel bits j hj t row _ _ _ hjreg
  have h11 : r.bank self 11 = r.width := rfl
  have hk : j ≤ (r.bank self 11).val := h11 ▸ hj.le
  have keep := rangeMemory_keepsSchedule (R := f.teams) mode pub (r.bank self) m bits j hk
    (fun d hd => h11 ▸ (sep mode sel d hd).1)
    (fun addr haddr d hd => h11 ▸ (sep mode sel d hd).2 addr haddr)
  have hjw : j < 2^w := hj.trans r.width.isLt
  apply Role.addressSafe_of_schedule (a.of_keeps keep) span self hs mode sel t row
  simpa only [hjreg, Fin.val_ofNat, Nat.mod_eq_of_lt hjw] using hj

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionLegTable
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The offset and total directories read after scheduling name two completely
addressable intervals, of cubic and square length respectively. -/
theorem TableLayout.Image.directoryFits {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before mem : ℕ → ℕ} (image : l.Image row before mem) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    frameField pub mem 17 + l.teams^3 ≤ 2^w ∧ frameField pub mem 18 + l.teams^2 ≤ 2^w := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub mem i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  rw [frame 17 (by decide), frame 18 (by decide), loaded.2.2.2.2.1, loaded.2.2.2.2.2.1]
  exact ⟨al.fits .offsets, al.fits .used⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionScheduled
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

/-- The checked offset table, physical frame and the two-direction capacity of
each block supply the complete native transmission schedule. -/
theorem Schedule.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (f : BroadcastFrame) (im : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (teams : f.teams = l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity) :
    Schedule f (tableWidth l row teams) pub m := by
  obtain ⟨tripleFit,pairFit⟩ := image.directoryFits al (readings pub) hf loaded
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  exact ⟨im,fit,image.addressTables al (readings pub) hf loaded,tripleFit,pairFit,
    fun v _ => capacity ⟨team,fit.own⟩ v⟩

/-- After scheduling, the actual two-cursor load returns the kind, original
endpoint numbers, recorded bit length, and the newly computed ordinal for this row. -/
theorem tableRange_fields {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (initial : l.recordsMatch row before) {i : ℕ} (hi : i < l.count) :
    let r := tableRange l m i
    r.kind.val = (row i).kind ∧ r.teamA.val = (row i).first ∧ r.teamB.val = (row i).second ∧
      r.width.val = (row i).width ∧ r.ordinal.val = l.ordinal row i := by
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  have hf : 7*i+l.records+3 < 2^w := al.address (l.contains_record hi (by decide : 3 < 7))
  have hb : base.val = 7*i+l.records := by
    have hfit : l.records + i*7 < 2^w := by omega
    calc
      base.val = l.records+i*7 := cursorVal l.records 7 i hfit
      _ = 7*i+l.records := by omega
  have ho : ord.val = l.ordinals+i := by
    have hfit : l.ordinals + i < 2^w := al.address (l.contains_offset (a := .ordinals) hi)
    calc
      ord.val = l.ordinals+i*1 := cursorVal l.ordinals 1 i (by simpa only [Nat.mul_one] using hfit)
      _ = l.ordinals+i := by rw [Nat.mul_one]
  have addr (k : ℕ) (hk : k ≤ 3) : (base + Fin.ofNat _ k).val = 7*i+l.records+k :=
    (addFieldVal base k (by omega)).trans (congrArg (· + k) hb)
  have record (k : ℕ) (hk : k ≤ 3) : readings m (7*i+l.records+k) = before (7*i+l.records+k) := by
    have h := l.contains_record hi (by omega : k < 7)
    exact image.outside _ (al.separate .records .widths _ (by decide) h)
      (al.separate .records .ordinals _ (by decide) h) (al.separate .records .offsets _ (by decide) h)
      (al.separate .records .used _ (by decide) h)
  change readings m base.val = _ ∧ readings m (base+Fin.ofNat _ 1).val = _ ∧ readings m (base+Fin.ofNat _ 2).val = _ ∧
    readings m (base+Fin.ofNat _ 3).val = _ ∧ readings m ord.val = _
  rw [addr 1 (by decide), addr 2 (by decide), addr 3 (by decide), ho,
    record 1 (by decide), record 2 (by decide), record 3 (by decide), image.ordinals i hi, hb]
  have keep := record 0 (by decide)
  simp only [Nat.add_zero] at keep
  exact ⟨keep.trans (initial i hi).1,(initial i hi).2.1,(initial i hi).2.2.1,(initial i hi).2.2.2,rfl⟩

/-- Each concrete two-cursor range in the physical scheduler output satisfies the
pair demand and word-space bounds used by every bit of the transmission scan. -/
theorem ScheduledRange.of_table {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before : ℕ → ℕ} {m : Memory w} (image : l.Image row before (readings m)) (al : l.Allocated w)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before)
    (f : BroadcastFrame) (teams : f.teams = l.teams) {i : ℕ} (hi : i < l.count) :
    ScheduledRange f (tableWidth l row teams) (tableRange l m i) := by
  rcases f with ⟨team,R,processors,literal,link,header,dst⟩
  change R = l.teams at teams
  subst R
  let r := tableRange l m i
  obtain ⟨_,ha,hb,hw,ho⟩ := tableRange_fields image al initial hi
  have first : r.teamA.val < l.teams := ha ▸ (rowsFit.labels i hi).2.1
  have second : r.teamB.val < l.teams := hb ▸ (rowsFit.labels i hi).2.2
  let u : Fin l.teams := ⟨r.teamA.val,first⟩
  let v : Fin l.teams := ⟨r.teamB.val,second⟩
  have ne (h : r.teamA ≠ r.teamB) : (row i).first ≠ (row i).second :=
    fun e => h (Fin.ext (ha.trans (e.trans hb.symm)))
  have bound (h : r.teamA ≠ r.teamB) : r.ordinal.val + r.width.val ≤
      l.pairWidth row l.count (l.pairKey (row i).first (row i).second) := by
    rw [show r.ordinal.val = _ from ho, show r.width.val = _ from hw]
    exact l.ordinal_add_width_le row hi (ne h)
  refine ⟨first,second,?_,fun h => (bound h).trans
    ((l.pairWidth_le_sum row le_rfl _).trans rowsFit.widths.le)⟩
  intro h
  have huv : u ≠ v := fun e => h (Fin.ext (show u.val = v.val from congrArg Fin.val e))
  change _ ≤ Routing.demand (l.widthMatrix row) u v
  rw [Routing.demand, ite_eq_right huv]
  have mono : Monotone (@Fin.val l.teams) := fun _ _ e => e
  simpa only [TableLayout.widthMatrix, TableLayout.pairKey, mono.map_min, mono.map_max,
    show u.val = (row i).first from ha, show v.val = (row i).second from hb] using bound h

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionProgramBits
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The transmission program realizes each allowed row assignment. Its only binary
choices are the local shared-wire bits, in row and slot order. The cost charges payload
work to the executing team. -/
theorem table_runs_bits (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val,
      (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) :
    ∃ es t, Runs pub macros transmitRanges s m es t
        (tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val) ∧
      es.flatMap TeamRAM.Event.choices =
        tableChoiceBits rows (directoryFrame pub m 0) bits (directoryFrame pub m 13).val ∧
      traceCost es ≤ setup.slots + (20 + decision.depth) * (directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 := by
  let team := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows team pub m bits
  let B := tableChoiceBits rows team bits
  let cost (i : ℕ) := 20 + decision.depth + (rows i).teamCost team
  have loop (k i : ℕ) (remains : i+k=count.val) (u : Bank w) (hu : AtRow team base count ord i u) :
      ∃ es t, Runs pub macros (.whileLt 5 4 step) u (M i) es t (M count.val) ∧
        B i ++ es.flatMap TeamRAM.Event.choices = B count.val ∧
        traceCost es ≤ (∑ j ∈ Finset.Ico i count.val, cost j) + 1 := by
    induction k generalizing i u with
    | zero =>
      have h : i = count.val := by omega
      subst i
      have guard : ¬u 5 < u 4 := by
        change ¬(u 5).val < (u 4).val
        simp only [hu.index, hu.bound, lt_self_iff_false, not_false_eq_true]
      exact ⟨_,u,Runs.whileDone guard,by simp [tick],by simp; exact le_rfl⟩
    | succ k ih =>
      have hi : i < count.val := by omega
      have guard : u 5 < u 4 := by
        change (u 5).val < (u 4).val
        simpa only [hu.index, hu.bound] using hi
      obtain ⟨es,t,r,hb,ht,hc⟩ := directory_step_bits (macros := macros) hu hi
        (table i hi) (bits i) (allowed i hi)
      obtain ⟨fs,v,rr,hb',hc'⟩ := ih (i+1) (by omega) t ht
      refine ⟨_,v,Runs.whileStep guard r rr,?_,?_⟩
      · simp only [tick,List.flatMap_cons,List.nil_append,List.flatMap_append,hb]
        simpa only [B,tableChoiceBits,List.append_assoc] using hb'
      · change 1 + traceCost (es ++ fs) ≤ _
        rw [cost_append, Finset.sum_eq_sum_Ico_succ_bot hi]
        dsimp only [cost] at *
        omega
  obtain ⟨es,u,setupRun,hs,hteam,h1,h0,h5,hbase,hcount,hord⟩ := setup_runs pub macros s m
  have start : AtRow team base count ord 0 u :=
    ⟨hteam,h1,h0,by simpa [cursorAt,base] using hbase,hcount,by simp [h5],by simpa [cursorAt,ord] using hord⟩
  obtain ⟨fs,t,r,hb,hc⟩ := loop count.val 0 (Nat.zero_add _) u start
  refine ⟨_,t,setupRun.seq r,?_,?_⟩
  · rw [List.flatMap_append, Pins.noChoices setupRun (by decide), List.nil_append]
    exact hb
  · rw [cost_append]
    rw [Nat.Ico_zero_eq_range] at hc
    simp only [cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id] at hc
    exact (Nat.add_le_add hs hc).trans_eq (by dsimp [team,count]; ring)

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionTableInverse
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

/-- Every returning physical traversal determines a permitted assignment to its
locally shared wires. Arithmetic safety and the directory contents are input conditions;
the comparison with each remote sender's source word follows from the return. -/
theorem table_sound (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w)
    (table : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (safe : ∀ bits : ℕ → ℕ → Bool, ∀ i < (directoryFrame pub m 13).val,
      (rows i).arithmeticSafe (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i))
    {es t mt} (run : Runs pub macros transmitRanges s m es t mt) :
    ∃ bits : ℕ → ℕ → Bool,
      (∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
        (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i)) ∧
      mt = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      es.flatMap TeamRAM.Event.choices = tableChoiceBits rows (directoryFrame pub m 0) bits
        (directoryFrame pub m 13).val := by
  let self := directoryFrame pub m 0
  let base := directoryFrame pub m 12
  let count := directoryFrame pub m 13
  let ord := directoryFrame pub m 20
  let M := tableMemory rows self pub m
  let choices := tableChoiceBits rows self
  let Inv (bs : List Bool) (t : Bank w) (mt : Memory w) :=
    ∃ i ≤ count.val, ∃ bits : ℕ → ℕ → Bool, AtRow self base count ord i t ∧
      mt = M bits i ∧ bs = choices bits i ∧ ∀ j < i, (rows j).allowed self pub (M bits j) (bits j)
  have next {bs a ma fs b mb} (h : Inv bs a ma) (guard : a 5 < a 4)
      (r : Runs pub macros step a ma fs b mb) : Inv (bs ++ fs.flatMap TeamRAM.Event.choices) b mb := by
    obtain ⟨i, _, bits, frame, rfl, rfl, before⟩ := h
    have hi : i < count.val := by
      change (a 5).val < (a 4).val at guard
      rwa [frame.index, frame.bound] at guard
    obtain ⟨rowBits, ok, hm, hb, frame', _⟩ := directory_step_sound frame hi (table bits i hi) (safe bits i hi) r
    let bits' := Function.update bits i rowBits
    have previous {j : ℕ} (hj : j ≤ i) : M bits' j = M bits j :=
      tableMemory_congr rows self pub m (fun k hk => Function.update_of_ne (by omega : k ≠ i) ..)
    have stream : choices bits' i = choices bits i :=
      tableChoiceBits_congr rows self (fun k hk => Function.update_of_ne (Nat.ne_of_lt hk) ..)
    have current : bits' i = rowBits := Function.update_self ..
    refine ⟨i+1, hi, bits', frame', ?_, ?_, ?_⟩
    · change mb = (rows i).apply self pub (M bits' i) (bits' i)
      rw [previous le_rfl, current, hm]
    · change choices bits i ++ fs.flatMap TeamRAM.Event.choices =
        choices bits' i ++ (rows i).choiceBits self (bits' i)
      rw [stream, current, hb]
    · intro j hj
      rw [previous (by omega)]
      by_cases he : j = i
      · subst j; rwa [current]
      · rw [show bits' j = bits j from Function.update_of_ne he ..]
        exact before j (by omega)
  change Runs _ _ (.seq setup (.whileLt 5 4 step)) _ _ _ _ _ at run
  cases run with
  | atom ha => cases ha
  | @seq _ _ _ _ fs a ma gs _ _ rs loop =>
    obtain ⟨es,u,rs',_,hself,h1,h0,h5,h3,h4,h6⟩ := setup_runs pub macros s m
    obtain ⟨_,ha,hm⟩ := rs'.unique_of_deterministic (by decide) rs
    subst a; subst ma
    have frame : AtRow self base count ord 0 u :=
      ⟨hself,h1,h0,by simpa [cursorAt,base] using h3,h4,by simp [h5],by simpa [cursorAt,ord] using h6⟩
    have init : Inv [] u m := ⟨0, Nat.zero_le _, fun _ _ => false, frame, rfl, rfl, by simp⟩
    obtain ⟨⟨i, hle, bits, frame', hmt, hstream, permitted⟩, hexit⟩ :=
      loop.while_choices_invariant 5 4 step Inv next rfl [] init
    have heq : i = count.val := by
      change ¬(t 5).val < (t 4).val at hexit
      rw [frame'.index, frame'.bound] at hexit
      omega
    subst i
    refine ⟨bits, permitted, hmt, ?_⟩
    rw [List.flatMap_append, Pins.noChoices rs (by decide)]
    exact hstream

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionMultiplicity
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Every opcode of the entire transmit-ranges traversal is native. -/
theorem transmitRanges_native : ∀ pc, transmitRanges.program.tag pc = .native := by decide

/-- Replaying any admitted representative of a returned choice word gives the actual
final memory, the incident-only cost bound and positive sign at every transmission event. -/
theorem table_return_effects (rows : ℕ → Range w) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (bits : ℕ → ℕ → Bool)
    (table : ∀ i < (directoryFrame pub m 13).val,
      rangeAt (tableMemory rows (directoryFrame pub m 0) pub m bits i)
        (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = rows i)
    (allowed : ∀ i < (directoryFrame pub m 13).val, (rows i).allowed (directoryFrame pub m 0) pub
      (tableMemory rows (directoryFrame pub m 0) pub m bits i) (bits i))
    (r : TableReturn pub macros s m)
    (word : r.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits rows
      (directoryFrame pub m 0) bits (directoryFrame pub m 13).val) :
    r.val.2.2 = tableMemory rows (directoryFrame pub m 0) pub m bits (directoryFrame pub m 13).val ∧
      traceCost r.val.1 ≤ setup.slots + (20 + decision.depth)*(directoryFrame pub m 13).val +
        (∑ i ∈ Finset.range (directoryFrame pub m 13).val, (rows i).teamCost (directoryFrame pub m 0)) + 1 ∧
      ∀ e ∈ r.val.1, e.sign = .plus := by
  obtain ⟨fs,u,canon,cb,cost⟩ := table_runs_bits rows pub macros m s bits table allowed
  have he : fs.flatMap TeamRAM.Event.choices ++ [] = r.val.1.flatMap TeamRAM.Event.choices ++ [] :=
    congrArg (· ++ []) (cb.trans word.symm)
  obtain ⟨et,_,em⟩ := DiagonalResidueRAM.unique_returns transmitRanges_native canon r.property he
  exact ⟨em.symm,et ▸ cost,r.property.positive (by decide)⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionSafeAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

private theorem two_digits_lt {a b R : ℕ} (ha : a < R) (hb : b < R) : a*R+b < R^2 :=
  calc a*R+b < a*R+R := Nat.add_lt_add_left hb _
       _ = (a+1)*R := (Nat.succ_mul ..).symm
       _ ≤ R^2 := by simpa only [pow_two] using Nat.mul_le_mul_right R ha

/-- All actually addressed schedule words lie below the aggregate allocation bound. -/
theorem scheduleRead_lt_ceiling {pub : Arg → ℕ} {mem : ℕ → ℕ} {R a : ℕ}
    (hr : scheduleRead pub mem R a) : a < scheduleCeiling pub mem R := by
  rcases hr with ⟨i,hi,rfl⟩ | ⟨u,v,j,rfl⟩ | ⟨u,v,rfl⟩
  · unfold scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    have span : (u.val*R+v.val)*R+j.val < R^3 :=
      calc (u.val*R+v.val)*R+j.val < (u.val*R+v.val)*R+R := Nat.add_lt_add_left j.isLt _
           _ = (u.val*R+v.val+1)*R := (Nat.succ_mul ..).symm
           _ ≤ R^3 := by simpa only [pow_succ R 2] using Nat.mul_le_mul_right R uv
    unfold tripleIndex scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    unfold pairIndex scheduleCeiling
    omega

/-- Placing the written cell-input ranges after the routing tables establishes
disjointness for every intermediate lookup without any hypothesis about its execution. -/
theorem Range.scheduleSeparated_of_above (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ)
    (bounds : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      scheduleCeiling (readings pub) (readings m) teams ≤ (r.bank self d).val ∧
        (r.bank self d).val+r.width.val ≤ 2^w) : r.scheduleSeparated self pub m teams := by
  intro mode sel d hd
  obtain ⟨lo, fit⟩ := bounds mode sel d hd
  exact ⟨fit, fun _ h => Or.inl ((scheduleRead_lt_ceiling h).trans_le lo)⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionTableSafety
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- The routing read addresses themselves remain fixed if the frame fields are preserved. -/
theorem KeepsSchedule.sameReads {pub : Arg → ℕ} {R : ℕ} {m m' : ℕ → ℕ}
    (keep : KeepsSchedule pub R m m') (a : ℕ) : scheduleRead pub m' R a ↔ scheduleRead pub m R a := by
  simp only [scheduleRead, keep.field (by decide : 17 ≤ 25), keep.field (by decide : 18 ≤ 25)]

/-- Immutability of the concrete schedule composes across successive ranges. -/
theorem KeepsSchedule.trans {pub : Arg → ℕ} {R : ℕ} {m m' m'' : ℕ → ℕ}
    (k : KeepsSchedule pub R m m') (k' : KeepsSchedule pub R m' m'') : KeepsSchedule pub R m m'' :=
  fun a ha => (k' a ((k.sameReads a).mpr ha)).trans (k a ha)

/-- The destination-separation certificate established at the beginning of the directory
still applies at any later memory with the same routing table. -/
theorem Range.scheduleSeparated_of_keeps {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m m' : Memory w} {R : ℕ} (keep : KeepsSchedule (readings pub) R (readings m) (readings m'))
    (sep : r.scheduleSeparated self pub m R) : r.scheduleSeparated self pub m' R := by
  intro mode sel d hd
  obtain ⟨fit, away⟩ := sep mode sel d hd
  exact ⟨fit, fun a ha => away a ((keep.sameReads a).mp ha)⟩

private theorem keeps_after_range {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {R : ℕ} (sep : r.scheduleSeparated self pub m R) (bits : ℕ → Bool) :
    KeepsSchedule (readings pub) R (readings m) (readings (r.apply self pub m bits)) := by
  cases sel : r.selected self with
  | none => simp only [Range.apply, sel]; exact fun _ _ => rfl
  | some role =>
    cases role with
    | none => simp only [Range.apply, sel, finishedMemory]; exact fun _ _ => rfl
    | some mode =>
      change KeepsSchedule _ R _ (readings ((r.selected self).elim m (fun role =>
        finishedMemory role pub (r.bank self) m bits)))
      rw [sel]
      exact rangeMemory_keepsSchedule mode pub (r.bank self) m bits r.width.val le_rfl
        (fun d hd => (sep mode sel d hd).1) (fun a ha d hd => (sep mode sel d hd).2 a ha)

/-- The actual frame, offsets, and oriented load entries survive all earlier ranges,
including ranges that overwrite destinations many times. Only the written intervals
of a team that actually handles a range are required to avoid those arrays. -/
theorem tableMemory_keepsSchedule (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (bits : ℕ → ℕ → Bool) (R k : ℕ)
    (sep : ∀ i < k, (rows i).scheduleSeparated self pub m R) :
    KeepsSchedule (readings pub) R (readings m) (readings (tableMemory rows self pub m bits k)) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    have prev := ih (fun i hi => sep i (by omega))
    exact prev.trans (keeps_after_range (Range.scheduleSeparated_of_keeps prev (sep k (by omega))) _)

/-- A numerical certificate for the entire sparse directory. Each row's addresses are
checked in the actual prefix memory. The schedule bounds need to be established just
once, before the first destination write. -/
theorem allTableArithmetic {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    (rows : ℕ → Range w) (self : Word w) {pub : Arg → Word w} {m : Memory w}
    (a : Schedule f width pub m) (hs : self.val = f.team) (count : ℕ)
    (spans : ∀ i < count, ScheduledRange f width (rows i))
    (sep : ∀ i < count, (rows i).scheduleSeparated self pub m f.teams) :
    ∀ bits : ℕ → ℕ → Bool, ∀ i < count,
      (rows i).arithmeticSafe self pub (tableMemory rows self pub m bits i) := by
  intro bits i hi
  have keep := tableMemory_keepsSchedule rows self pub m bits f.teams i
    (fun j hj => sep j (hj.trans hi))
  exact Range.arithmeticSafe_of_tables (a.of_keeps keep) (spans i hi) self hs
    (Range.scheduleSeparated_of_keeps keep (sep i hi))

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionImageDirectory
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {l : TableLayout} {row : ℕ → TableRow} {w : ℕ} {before : ℕ → ℕ} {m : Memory w}

private theorem frame_slot (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) {j : ℕ} (hj : j < 21) :
    (directoryFrame pub m (Fin.ofNat _ j)).val = before (l.frame + j) := by
  have inside := l.contains_offset (a := .frame) hj
  have hfit : l.frame + j < 2^w := al.address inside
  have addr := OAI.Computability.BorderVNP.RoutingISA.Transmission.addFieldVal (pub 0) j (hf ▸ hfit)
  change readings m (pub 0 + Fin.ofNat _ j).val = _
  rw [addr,hf]
  exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
    (al.separate .frame .ordinals _ (by decide) inside)
    (al.separate .frame .offsets _ (by decide) inside) (al.separate .frame .used _ (by decide) inside)

/-- The count read by the transmission setup is the actual scheduler's record count. -/
theorem image_count (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    (directoryFrame pub m 13).val = l.count :=
  (frame_slot image al pub hf (j := 13) (by decide)).trans loaded.2.2.1

/-- The descriptor cursor starts at the base of the allocated seven-word records. -/
theorem image_records (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 12 = Fin.ofNat _ l.records := by
  have h : (directoryFrame pub m 12).val = l.records :=
    (frame_slot image al pub hf (j := 12) (by decide)).trans loaded.2.1
  rw [← h, Fin.ofNat_val_eq_self]

/-- The separate ordinal cursor starts at its allocated base. -/
theorem image_ordinals (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 20 = Fin.ofNat _ l.ordinals := by
  have h : (directoryFrame pub m 20).val = l.ordinals :=
    (frame_slot image al pub hf (j := 20) (by decide)).trans loaded.2.2.2.2.2.2
  rw [← h, Fin.ofNat_val_eq_self]

private theorem prefix_at (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (bits : ℕ → ℕ → Bool) (k : ℕ) (a : ℕ) (inside : l.contains .records a ∨ l.contains .ordinals a)
    (sep : ∀ i < k, (rows i).directorySeparated self l) :
    tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tableMemory,Range.apply]
    have prior := ih (fun i hi => sep i (hi.trans k.lt_succ_self))
    cases sel : (rows k).selected self with
    | none => exact prior
    | some role =>
      cases role with
      | none => exact prior
      | some mode =>
        let r := rows k
        have h := sep k k.lt_succ_self mode sel
        exact (rangeMemory_eq_of_outside mode pub (r.bank self) _ _ r.width.val a
          (fun d hd => (h d hd).1) (fun d hd => (h d hd).2 a inside)).trans prior

/-- At every iteration the physical load from the current memory reads the original
seven record words and the ordinal installed by the scheduler. -/
theorem image_directory (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (sep : ∀ j < l.count, (tableRange l m j).directorySeparated (directoryFrame pub m 0) l)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (hi : i < (directoryFrame pub m 13).val) :
    rangeAt (tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i)
      (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = tableRange l m i := by
  rw [image_count image al pub hf loaded] at hi
  rw [image_records image al pub hf loaded, image_ordinals image al pub hf loaded]
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  let M := tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i
  have stay (a : ℕ) (h : l.contains .records a ∨ l.contains .ordinals a) : M a = m a :=
    prefix_at _ _ _ bits i a h (fun j hj => sep j (hj.trans hi))
  have fieldAddr (k : Fin 7) : l.contains .records (7*i+l.records+k.val) := l.contains_record hi k.isLt
  have baseVal : base.val = 7*i+l.records := by
    have room := al.address (fieldAddr 0)
    have bound : l.records+i*7 < 2^w := by omega
    exact (OAI.Computability.BorderVNP.RoutingISA.Transmission.cursorVal l.records 7 i bound).trans (by omega)
  have first : M base.val = m base.val := by
    rw [baseVal]
    exact stay _ (Or.inl (by simpa using fieldAddr 0))
  have field (k : Fin 7) : M (base + Fin.ofNat _ k.val).val = m (base + Fin.ofNat _ k.val).val := by
    have addr := fieldAddr k
    have bound := al.address addr
    rw [OAI.Computability.BorderVNP.RoutingISA.Transmission.addFieldVal base k.val (baseVal ▸ bound),baseVal]
    exact stay _ (Or.inl addr)
  have ordinal : M ord.val = m ord.val := by
    have inside := l.contains_offset (a := .ordinals) hi
    have bound : l.ordinals+i*1 < 2^w := by simpa only [TableLayout.base, Nat.mul_one] using al.address inside
    have val : ord.val = l.ordinals+i := (OAI.Computability.BorderVNP.RoutingISA.Transmission.cursorVal l.ordinals 1 i bound).trans (by rw [Nat.mul_one])
    rw [val]
    exact stay _ (Or.inr inside)
  change rangeAt M base ord = rangeAt m base ord
  unfold rangeAt
  congr 1
  · exact field 1
  · exact field 2
  · exact field 3
  · exact field 4
  · exact field 5
  · exact field 6

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.TransmissionTableAllocation
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- All earlier memory, including any extended frame fields before the chosen record
base, survives construction of the scheduling tables. -/
theorem TableLayout.Image.before_records {l : TableLayout} {row : ℕ → TableRow} {before mem : ℕ → ℕ}
    (image : l.Image row before mem) (ordered : l.Ordered) {a : ℕ} (ha : a < l.records) :
    mem a = before a := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  apply image.outside <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] <;> omega

/-- A row's destinations after the scheduling allocation are disjoint from the
physical descriptor and ordinal arrays at every intervening write. -/
theorem Transmission.Range.directorySeparated_of_ordered {w : ℕ} {l : TableLayout} (ordered : l.Ordered)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.directorySeparated self l := by
  obtain ⟨_,rec,widths,off,used⟩ := ordered
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨room,fun a ha => Or.inl ?_⟩
  rcases ha with h | h <;> simp only [TableLayout.contains,TableLayout.base,TableLayout.length] at h <;> omega

/-- Placing destinations after the ordinal table separates them from the entire schedule:
the physical frame, all cubic offsets and both orientations of the totals. -/
theorem Transmission.Range.scheduleSeparated_of_ordered {w : ℕ} {l : TableLayout}
    {row : ℕ → TableRow} {before : ℕ → ℕ} {m : Memory w}
    (image : l.Image row before (readings m)) (ordered : l.Ordered)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (r : Transmission.Range w) (self : Word w)
    (dest : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      l.ordinals+l.count ≤ (r.bank self d).val ∧ (r.bank self d).val+r.width.val ≤ 2^w) :
    r.scheduleSeparated self pub m l.teams := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub) (readings m) i = before (l.frame+i) := by
    change readings m ((pub 0).val+i) = before (l.frame+i)
    rw [hf]
    exact image.before_records ordered (by have := ordered.frame; omega)
  apply r.scheduleSeparated_of_above
  intro mode sel d hd
  obtain ⟨after,room⟩ := dest mode sel d hd
  refine ⟨le_trans ?_ after,room⟩
  rw [Transmission.scheduleCeiling,field 17 (by decide),field 18 (by decide),
    loaded.2.2.2.2.1,loaded.2.2.2.2.2.1]
  change max ((pub 0).val+26) (max (l.offsets+l.teams^3) (l.used+l.teams^2)) ≤ l.ordinals+l.count
  obtain ⟨frame,rec,widths,off,used⟩ := ordered
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset
open scoped BigOperators Classical

variable {w : ℕ}

private theorem route_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt} :
    Runs pub mac route s m es t mt ↔ Runs pub mac (.seq routeBeforeTransmit transmitRanges) s m es t mt :=
  Runs.block_append_iff (a := [scheduleTable,checkPadding,checkRelays]) (b := [transmitRanges])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativePreparedRoute
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction Transmission
open scoped BigOperators Classical

variable {w : ℕ}

private theorem prepare_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (epochs groups arguments : Code) :
    Runs pub mac (prepareExpansion epochs groups arguments) s m es t mt ↔
      Runs pub mac (.seq (beforeRoute epochs groups) (.seq route arguments)) s m es t mt :=
  Runs.block_append_iff (a := [epochs,Packing.Directory.ISA.program,groups]) (b := [route,arguments])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

variable (epochs groups arguments : Code) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (pre : Runs pub mac (beforeRoute epochs groups) s m es t mt)
    (det : (beforeRoute epochs groups).deterministic = true)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

-- OAI.Computability.BorderVNP.DiagonalNativeRouteWindow
section

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM Transmission Finset TeamContraction.ProcessorSlots

variable {w : ℕ}

/-- The native range scan pays the selected role's real per-bit rate, including the
smaller rate for outbound original data. This holds for every accepted word spelling. -/
theorem transmission_image_cost {l : TableLayout} {row : ℕ → TableRow} {before : ℕ → ℕ}
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : l.Image row before (readings m)) (al : l.Allocated w) (ordered : l.Ordered)
    (rowsFit : l.RowsFit w row) (initial : l.recordsMatch row before) (hf : (pub 0).val=l.frame)
    (loaded : l.frameFields before) (f : BroadcastFrame) (atFrame : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (teams : f.teams=l.teams)
    (capacity : ∀ u v, f.header + Routing.legLoad al.teamCount (l.widthMatrix row) u v +
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : RouteRanges l pub m) (z : TableReturn pub mac s m) :
    let team := directoryFrame pub m 0
    traceCost z.val.1 ≤ setup.slots+(20+decision.depth)*l.count+
      (∑ i ∈ range l.count, (tableRange l m i).teamCost team)+1 := by
  intro team
  let a := Schedule.of_table image al pub hf loaded f atFrame fit teams capacity
  let rows := tableRange l m
  have count := image_count image al pub hf loaded
  have spans (i : ℕ) (hi : i < (directoryFrame pub m 13).val) : ScheduledRange f _ (rows i) :=
    ScheduledRange.of_table image al rowsFit initial f teams (count ▸ hi)
  have teamVal : team.val = f.team := by simpa [team,directoryFrame,frameField,readings] using a.frame.1
  have table := image_directory image al pub hf loaded
    (fun i hi => Range.directorySeparated_of_ordered ordered _ _ (ranges.destinations i hi))
  have safe := allTableArithmetic rows team a teamVal (directoryFrame pub m 13).val spans
    (fun i hi => teams.symm ▸ Range.scheduleSeparated_of_ordered image ordered pub hf loaded _ _ (ranges.destinations i (count ▸ hi)))
  obtain ⟨bits,permit,_,stream⟩ := table_sound rows pub mac m s table safe z.property
  have cost := (table_return_effects rows pub mac m s bits (table bits) permit z stream).2.1
  simpa only [count] using cost

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
theorem solution : type_of% @OAI.Computability.BorderVNP.RoutingISA.Evaluator.transmission_image_cost := @OAI.Computability.BorderVNP.RoutingISA.Evaluator.transmission_image_cost
