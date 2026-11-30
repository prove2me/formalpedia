-- Prove2me | solution 1 for ThreeSumFuture.light_physical_singleton_report
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T08:19:17.326673+00:00
-- url     : https://prove2.me/submissions/e3b226de-de36-45cd-a075-ed1858c6b975

import Definitions.hex_c6.hex_03.Def_Submission_ThreeSum_LightArgumentTable
import Definitions.hex_8a.hex_e0.Def_Submission_ThreeSumApsp_Lang_Rules
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_41.hex_26.Def_ThreeSumFuture_GroupedMomentReport
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Theorems.hex_85.hex_b7.Thm_ThreeSumFuture_buffered_moment_report_sound
import Theorems.hex_03.hex_88.Thm_Light_Ends_callToThen
import Theorems.hex_08.hex_e2.Thm_Light_Ends_iteIffThen
import Theorems.hex_fe.hex_f7.Thm_Light_Ends_pieceThen
import Theorems.hex_87.hex_4e.Thm_Light_Ends_seqSelf
import Theorems.hex_18.hex_3a.Thm_Light_Ends_setToThen
import Theorems.hex_4f.hex_fd.Thm_Light_Ends_skip
import Theorems.hex_91.hex_80.Thm_Light_Ends_skipLast
import Theorems.hex_99.hex_76.Thm_Light_Ends_storeToThen
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_d3.hex_51.Thm_Light_Meets_of_body
import Theorems.hex_79.hex_26.Thm_Light_SameOutside_refl
import Theorems.hex_64.hex_c7.Thm_Light_Seg_get
import Theorems.hex_9d.hex_5c.Thm_Light_Seg_of_sameOutside
import Theorems.hex_af.hex_f7.Thm_Light_Seg_update_out
import Theorems.hex_b9.hex_99.Thm_Light_frame_append_zeros
import Theorems.hex_db.hex_15.Thm_Light_toNat_natCast_add_natCast
import Theorems.hex_32.hex_62.Thm_ThreeSum_LightArgumentTable_meets

/- The Light execution rules are from Anthropic (Apache-2.0), and the four-cell store routine is from Wang-jiong-han. The target report, linear-time loop and certificate proof below are constructed for the Prove2Me 3SUM frontier. -/

attribute [local simp] Light.toNat_natCast_add_natCast

namespace ThreeSumFuture.CountRows
open Light ThreeSum
open scoped BigOperators
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

def row (z : ℤ) (c : ℕ) : List ℤ := [z,c,(c:ℤ)*z,(c:ℤ)*z*z]
def tally (counts : ℕ → ℕ) (j : ℕ) := ∑ k ∈ Finset.range j, counts k

def roundBody (write : ℕ) : Stmt :=
  .set 6 (M (v 0 +' v 5)) ;;
  .set 7 (M (v 1 +' v 5)) ;;
  .call write [v 3 +' k 1 +' k 4 *' v 5, v 6,v 7,v 7 *' v 6,(v 7 *' v 6) *' v 6] 8 ;;
  .set 4 (v 4 +' v 7)

def body (write : ℕ) : Stmt :=
  .set 4 (k 0) ;;
  .for 5 (v 2) (roundBody write) ;;
  .store (v 3) (v 2) ;;
  .ite (k 0 <' v 4) (.set 0 (k 1)) (.set 0 (k 0))

def Inv (μ : ℕ → ℤ) (ta ca n dst : ℕ) (z : ℕ → ℤ) (c : ℕ → ℕ) (j : ℕ) (σ : State) : Prop :=
  ∃ (oldZ oldC ret : ℤ) (ν : ℕ → ℤ),
    σ=⟨frame [ta,ca,n,dst,tally c j,j,oldZ,oldC,ret],ν⟩ ∧
    (∀ k < j, Seg ν (dst+1+4*k) (row (z k) (c k))) ∧ SameOutside μ ν dst (1+4*n)

theorem meets {P : Program} {entry write depth ta ca n dst : ℕ} {lim : Limits}
    (main : P[entry]?=some (body write)) (writer : P[write]?=some (LightArgumentTable.stores 0 4))
    (μ : ℕ → ℤ) (z : ℕ → ℤ) (c : ℕ → ℕ)
    (hw : (lim.space:ℤ)≤lim.word) (hd : depth<lim.depth) (hfour : (4:ℤ)≤lim.word)
    (ha : ta+n≤dst ∨ dst+1+4*n≤ta) (hb : ca+n≤dst ∨ dst+1+4*n≤ca)
    (hta : ta+n≤lim.space) (hca : ca+n≤lim.space) (hspace : dst+1+4*n≤lim.space)
    (hreadZ : ∀ j<n, μ (ta+j)=z j) (hreadC : ∀ j<n, μ (ca+j)=(c j:ℤ))
    (hz : ∀ j<n, |z j|≤lim.word) (hc : ∀ j<n, (c j:ℤ)≤lim.word)
    (hm : ∀ j<n, |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word)
    (hs : ∀ j≤n, (tally c j:ℤ)≤lim.word) :
    Meets lim P entry depth [ta,ca,n,dst] μ (300*n+150) (fun r ν =>
      r=(if 0<tally c n then 1 else 0 : ℤ) ∧ ν dst=(n:ℤ) ∧
      (∀ j<n, Seg ν (dst+1+4*j) (row (z j) (c j))) ∧ SameOutside μ ν dst (1+4*n)) := by
  apply Meets.of_body main
  unfold body
  focus
    (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
    repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    refine Ends.setToThen (0:ℕ) ?_ ?_ ?_
    on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
    on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
    try with_unfolding_none refine Ends.skip ?_
  refine Ends.pieceThen (Ends.for (T := 300*n+40) (Q := Inv μ ta ca n dst z c n)
    (Inv μ ta ca n dst z c) n 240 ?start ?round ?done ?bound (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))))
    ?after (hT := by (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega))))
  case start =>
    refine ⟨0,0,0,μ,?_,?_,SameOutside.refl⟩
    · simp [update_frame_setLocal,tally]
      exact (frame_append_zeros [(ta:ℤ),ca,n,dst,0,0] 3).symm
    · intro k hk; omega
  case round =>
    rintro j _ hj _ ⟨oldZ,oldC,ret,ν,rfl,written,kept⟩
    have hZ : ν (ta+j)=z j := (kept _ (by unfold Outside; rcases ha with h|h <;> omega)).trans (hreadZ j hj)
    have hC : ν (ca+j)=(c j:ℤ) := (kept _ (by unfold Outside; rcases hb with h|h <;> omega)).trans (hreadC j hj)
    have zz := abs_le.mp (hz j hj)
    have cc := hc j hj
    have m1 := abs_le.mp (hm j hj).1
    have m2 := abs_le.mp (hm j hj).2
    have before := hs j (by omega)
    have after := hs (j+1) (by omega)
    have next : tally c (j+1)=tally c j+c j := Finset.sum_range_succ _ _
    rw [next, Nat.cast_add] at after
    have subcall := LightArgumentTable.meets (depth := depth+1) writer (row (z j) (c j)) rfl
      (dst+1+4*j) ν hw (by omega)
    unfold roundBody
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.setToThen (z j) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hZ]; first | omega | (ring_nf; omega)) | omega | (simp [hZ] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, hZ] <;> omega)
      try with_unfolding_none refine Ends.skip ?_
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.setToThen (c j:ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hC]; first | omega | (ring_nf; omega)) | omega | (simp [hC] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, hC] <;> omega)
      try with_unfolding_none refine Ends.skip ?_
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.callToThen subcall ?_ ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, row]; first | omega | (ring_nf; omega)) | omega | (simp [row] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => omega
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul, row] <;> omega)
      on_goal -1 => (rintro value ν₁ ⟨hval,hrow,hkept⟩; try with_unfolding_none refine Ends.skip ?_)
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.setToThen (tally c j+c j:ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_
    refine ⟨by simp,z j,(c j:ℤ),value,ν₁,?_,?_,?_⟩
    · simp [update_frame_setLocal,next]
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      · exact (written k hk).of_sameOutside hkept (Or.inl (by simp [row]; omega))
      · exact hrow
    · intro addr h
      rw [hkept addr (by unfold Outside at *; omega),kept addr h]
  case done => intro _ _ h; exact h
  case bound =>
    rintro j _ hj _ ⟨oldZ,oldC,ret,ν,rfl,_,_⟩
    (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
  case after =>
    rintro _ ⟨oldZ,oldC,ret,ν,rfl,written,kept⟩
    have endRows : ∀ k<n, Seg (Function.update ν dst (n:ℤ)) (dst+1+4*k) (row (z k) (c k)) :=
      fun k hk => (written k hk).update_out (Or.inl (by omega)) _
    have endKeep := kept.update (b:=dst) ⟨by omega,by omega⟩ (n:ℤ)
    have tsum := hs n le_rfl
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.storeToThen dst (n:ℕ) ?_ ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      try with_unfolding_none refine Ends.skip ?_
    focus
      (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
      repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
      refine Ends.iteIffThen ((0:ℤ)<(tally c n:ℤ)) (fun yes => ?_) (fun no => ?_) ?_ ?_
      on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
      on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
      all_goals repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
    · have hy : 0<tally c n := by omega
      focus
        (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
        repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
        refine Ends.setToThen (1:ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_
      exact ⟨by simp [hy],by simp,endRows,endKeep⟩
    · have hn : ¬0<tally c n := by omega
      focus
        (first | refine Ends.seqSelf ?_ | refine Ends.skipLast ?_)
        repeat with_unfolding_none first | refine Ends.seqAssoc ?_ | refine Ends.skipThen ?_
        refine Ends.setToThen (0:ℕ) ?_ ?_ ?_
        on_goal -1 => (first | (simp only [Stmt.blockCost, Cond.cost, Expr.cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; first | omega | (ring_nf; omega)) | omega | (simp [] <;> first | omega | (ring_nf; omega)))
        on_goal -1 => (simp [Limits.Addr, abs_le, -abs_mul] <;> omega)
        try with_unfolding_none refine Ends.skip ?_
      exact ⟨by simp [hn],by simp,endRows,endKeep⟩

end ThreeSumFuture.CountRows

open ThreeSumFuture.GroupedMomentReport
open scoped BigOperators

namespace ThreeSumFuture.CountRows

theorem certificate (left right targets : List ℤ) (base space : ℕ)
    (mem : ℕ → ℤ) (r : ℤ) (c : Fin targets.length → ℕ)
    (head : mem base=targets.length) (bound : base+1+4*targets.length≤space)
    (owners : ∀ i : Fin targets.length, owner mem base 1 i=targets.get i)
    (moments : ∀ i : Fin targets.length, ∀ k ≤ 2,
      table mem base 1 i k=(c i:ℤ)*(targets.get i)^k)
    (correct : ∀ i, 0<c i ↔ pairHit left right (targets.get i))
    (bit : r=0 ∨ r=1) (positive : r=1 ↔ ∃ i, 0<c i) :
    Certificate left right targets 1 base space 0 mem r := by
  classical
  let own (i : Fin targets.length) := owner mem base 1 i.val
  let read (i : Fin targets.length) := table mem base 1 i.val
  let S (i : Fin targets.length) : Finset ℤ :=
    if c i=0 then ∅ else {targets.get i}
  let reportedBit : ℤ := if reported left right targets.length 1 own read then 1 else 0
  have small (i : Fin targets.length) : rowDet (read i) (1+1)=0 := by
    unfold rowDet
    rw [Matrix.det_fin_two]
    change read i 0 * read i 2 - read i 1 * read i 1 = 0
    dsimp [read]
    rw [moments i 0 (by omega),moments i 2 (by omega),moments i 1 (by omega)]
    ring
  have noFlag : flagged targets.length 1 own read = ∅ := by
    unfold flagged
    simp [small]
  have cert : Certificate left right targets 1 base space 0 mem reportedBit := by
    refine ⟨targets.length,S,fun i _ => (c i:ℤ),head,?_,?_,?_,?_,?_,?_,?_,rfl⟩
    · omega
    · intro i
      change owner mem base 1 i.val ∈ targets
      rw [owners i]
      exact List.get_mem targets i
    · intro i s hs
      by_cases hz : c i=0
      · simp [S,hz] at hs
      · have he : s=targets.get i := by simpa [S,hz] using hs
        exact he ▸ (correct i).mp (by omega)
    · intro z hz hh
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
      have hc : 0<c i := (correct i).mpr (hi ▸ hh)
      refine ⟨i,(owners i).trans hi,?_⟩
      rw [← hi]
      simp [S,Nat.ne_of_gt hc]
    · intro i s hs
      by_cases hz : c i=0
      · simp [S,hz] at hs
      · change 0 < (c i : ℤ)
        exact_mod_cast Nat.pos_of_ne_zero hz
    · intro i k hk
      change table mem base 1 i.val k = ∑ s ∈ S i, (c i : ℤ) * s ^ k
      rw [moments i k (by omega)]
      by_cases hz : c i=0 <;> simp [S,hz]
    · change (flagged targets.length 1 own read).card ≤ 0
      simp [noFlag]
  obtain ⟨hbit,hreport⟩ :=
    ThreeSumFuture.buffered_moment_report_sound left right targets 1 base space 0 mem reportedBit cert
  have equiv : (∃ z ∈ targets, pairHit left right z) ↔ ∃ i, 0<c i := by
    constructor
    · rintro ⟨z,hz,hh⟩
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hz
      exact ⟨i,(correct i).mpr (hi ▸ hh)⟩
    · rintro ⟨i,hc⟩
      exact ⟨targets.get i,List.get_mem targets i,(correct i).mp hc⟩
  have one : reportedBit=1 ↔ r=1 := hreport.trans (equiv.trans positive.symm)
  have hr : reportedBit=r := by
    rcases hbit with h | h
    · rcases bit with h' | h'
      · exact h.trans h'.symm
      · have bad : (0:ℤ)=1 := h.symm.trans (one.mpr h')
        exact (by decide : (0:ℤ)≠1) bad |>.elim
    · exact h.trans (one.mp h).symm
  exact hr ▸ cert

end ThreeSumFuture.CountRows

namespace ThreeSumFuture.CountRows

open Light ThreeSum GroupedMomentReport
open scoped BigOperators

theorem tally_positive (c : ℕ → ℕ) (n : ℕ) :
    0 < tally c n ↔ ∃ i : Fin n, 0 < c i := by
  constructor
  · intro h
    by_contra! hz
    have zero : tally c n = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have := hz ⟨k,Finset.mem_range.mp hk⟩
      exact Nat.le_zero.mp this
    omega
  · rintro ⟨i,hi⟩
    have h : c i ≤ tally c n :=
      Finset.single_le_sum (f := c) (fun j _ => Nat.zero_le (c j)) (Finset.mem_range.mpr i.isLt)
    omega

theorem certifiedWriter {P : Program} {entry write depth ta ca dst : ℕ} {lim : Limits}
    (main : P[entry]?=some (body write)) (writer : P[write]?=some (LightArgumentTable.stores 0 4))
    (left right targets : List ℤ) (μ : ℕ → ℤ) (z : ℕ → ℤ) (c : ℕ → ℕ)
    (labels : ∀ i : Fin targets.length, z i=targets.get i)
    (correct : ∀ i : Fin targets.length, 0<c i ↔ pairHit left right (targets.get i))
    (hw : (lim.space:ℤ)≤lim.word) (hd : depth<lim.depth) (hfour : (4:ℤ)≤lim.word)
    (ha : ta+targets.length≤dst ∨ dst+1+4*targets.length≤ta)
    (hb : ca+targets.length≤dst ∨ dst+1+4*targets.length≤ca)
    (hta : ta+targets.length≤lim.space) (hca : ca+targets.length≤lim.space)
    (hspace : dst+1+4*targets.length≤lim.space)
    (hreadZ : ∀ j<targets.length, μ (ta+j)=z j)
    (hreadC : ∀ j<targets.length, μ (ca+j)=(c j:ℤ))
    (hz : ∀ j<targets.length, |z j|≤lim.word)
    (hc : ∀ j<targets.length, (c j:ℤ)≤lim.word)
    (hm : ∀ j<targets.length, |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word)
    (hs : ∀ j≤targets.length, (tally c j:ℤ)≤lim.word) :
    Meets lim P entry depth [ta,ca,targets.length,dst] μ (300*targets.length+150)
      (fun r out => Certificate left right targets 1 dst lim.space 0 out r ∧
        SameOutside μ out dst (1+4*targets.length)) := by
  apply (meets main writer μ z c hw hd hfour ha hb hta hca hspace hreadZ hreadC hz hc hm hs).mono le_rfl
  rintro r out ⟨answer,head,rows,kept⟩
  refine ⟨certificate left right targets dst lim.space out r (fun i => c i) head hspace
    ?_ ?_ correct ?_ ?_,kept⟩
  · intro i
    have first := (rows i i.isLt).get (i:=0) (by simp [row])
    simpa [owner,row, Nat.mul_comm, labels i] using first
  · intro i k hk
    have got := (rows i i.isLt).get (i:=k+1) (by simp [row]; omega)
    have addr : dst+1+4*i.val+(k+1) = dst+2+i.val*(2*1+2)+k := by omega
    rw [addr] at got
    interval_cases k <;> simpa [table,row,labels i,pow_two,mul_assoc] using got
  · rw [answer]
    split <;> simp
  · rw [answer]
    by_cases h : 0<tally c targets.length
    · simpa [h] using (tally_positive c targets.length).mp h
    · have no := mt (tally_positive c targets.length).mpr h
      simp [h,no]

end ThreeSumFuture.CountRows

open Light ThreeSum ThreeSumFuture.GroupedMomentReport
open scoped BigOperators

theorem solution (write : ℕ) : ∃ stmt : Stmt,
    ∀ {P : Program} {entry depth ta ca dst : ℕ} {lim : Limits},
    P[entry]?=some stmt → P[write]?=some (LightArgumentTable.stores 0 4) →
    ∀ (left right targets : List ℤ) (initial : ℕ → ℤ) (z : ℕ → ℤ) (c : ℕ → ℕ),
    (∀ i : Fin targets.length, z i=targets.get i) →
    (∀ i : Fin targets.length, 0<c i ↔ pairHit left right (targets.get i)) →
    (lim.space:ℤ)≤lim.word → depth<lim.depth → (4:ℤ)≤lim.word →
    (ta+targets.length≤dst ∨ dst+1+4*targets.length≤ta) →
    (ca+targets.length≤dst ∨ dst+1+4*targets.length≤ca) →
    ta+targets.length≤lim.space → ca+targets.length≤lim.space →
    dst+1+4*targets.length≤lim.space →
    (∀ j<targets.length, initial (ta+j)=z j) →
    (∀ j<targets.length, initial (ca+j)=(c j:ℤ)) →
    (∀ j<targets.length, |z j|≤lim.word) →
    (∀ j<targets.length, (c j:ℤ)≤lim.word) →
    (∀ j<targets.length, |(c j:ℤ)*z j|≤lim.word ∧ |(c j:ℤ)*z j*z j|≤lim.word) →
    (∀ j≤targets.length, ((∑ i ∈ Finset.range j, c i : ℕ):ℤ)≤lim.word) →
    Meets lim P entry depth [ta,ca,targets.length,dst] initial (300*targets.length+150)
      (fun r out => Certificate left right targets 1 dst lim.space 0 out r ∧
        SameOutside initial out dst (1+4*targets.length)) := by
  exact ⟨ThreeSumFuture.CountRows.body write, fun hmain hwrite left right targets initial z c =>
    ThreeSumFuture.CountRows.certifiedWriter hmain hwrite left right targets initial z c⟩
