-- Prove2me | solution 1 for PPSLattice.dmax_le_one_add_four_clog
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T23:29:01.668567+00:00
-- url     : https://prove2.me/submissions/0893809a-33ef-41bd-b4f2-0c77a2bbe8d8

import Definitions.hex_30.hex_4e.Def_PPSLattice_dmax
import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

private abbrev Gates := List (ℕ × ℕ)

private def extendsGates (before after : Gates) : Prop := ∃ more, after = before ++ more

private theorem extends_refl (gs : Gates) : extendsGates gs gs := ⟨[],by simp⟩

private theorem extends_trans {a b c : Gates} (h₁ : extendsGates a b) (h₂ : extendsGates b c) : extendsGates a c := by
  obtain ⟨u,rfl⟩ := h₁
  obtain ⟨v,rfl⟩ := h₂
  exact ⟨u++v,List.append_assoc _ _ _⟩

private def depths (ell : ℕ) (gs : Gates) :=
  wireDepths ell ({ gates := gs, outs := [] } : RestrictedDec.Circuit)

private theorem depths_length (ell : ℕ) (gs : Gates) : (depths ell gs).length = ell+gs.length := by
  have h (start : List ℕ) (todo : Gates) :
      (todo.foldl (fun ds g => ds ++ [1 + max (ds.getD g.1 0) (ds.getD g.2 0)]) start).length =
        start.length + todo.length := by
    induction todo generalizing start with
    | nil => simp
    | cons g rest ih =>
      rw [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_cons,List.length_nil]
      omega
  unfold depths wireDepths
  simpa only [List.length_replicate] using h (List.replicate ell 0) gs

private theorem depths_extend {ell : ℕ} {gs gs' : Gates} (h : extendsGates gs gs') :
    ∃ extra, depths ell gs' = depths ell gs ++ extra := by
  obtain ⟨more,rfl⟩ := h
  unfold depths wireDepths
  rw [List.foldl_append]
  generalize gs.foldl _ (List.replicate ell 0) = ds
  induction more generalizing ds with
  | nil => exact ⟨[],by simp⟩
  | cons g rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨ext,he⟩ := ih (ds ++ [1 + max (ds.getD g.1 0) (ds.getD g.2 0)])
    exact ⟨_ , by rw [he,List.append_assoc]⟩

private def good (ell : ℕ) (gs : Gates) (i bound : ℕ) : Prop :=
  i < ell + gs.length ∧ (depths ell gs).getD i 0 ≤ bound

private theorem good_weaken {ell : ℕ} {gs : Gates} {i a b : ℕ}
    (h : good ell gs i a) (hAB : a ≤ b) : good ell gs i b := ⟨h.1,h.2.trans hAB⟩

private theorem good_extend {ell : ℕ} {gs gs' : Gates} {i b : ℕ}
    (h : good ell gs i b) (he : extendsGates gs gs') : good ell gs' i b := by
  obtain ⟨ds,hds⟩ := depths_extend (ell := ell) he
  obtain ⟨more,heq⟩ := he
  constructor
  · rw [heq,List.length_append]
    have hi := h.1
    omega
  · rw [hds, List.getD_append _ _ _ _ (by rw [depths_length]; exact h.1)]
    exact h.2

private theorem good_input {ell : ℕ} (gs : Gates) {i : ℕ} (hi : i < ell) :
    good ell gs i 0 := by
  have h : good ell [] i 0 := by
    refine ⟨by simpa using hi,?_⟩
    change (List.replicate ell 0).getD i 0 ≤ 0
    simp
  exact good_extend h ⟨gs,by simp⟩

private theorem appendGate_good {ell : ℕ} {gs : Gates} {i j b : ℕ}
    (hi : good ell gs i b) (hj : good ell gs j b) :
    good ell (gs++[(i,j)]) (ell+gs.length) (b+1) := by
  constructor
  · simp
  · have he : depths ell (gs++[(i,j)]) =
        depths ell gs ++ [1+max ((depths ell gs).getD i 0) ((depths ell gs).getD j 0)] := by
      simp [depths,wireDepths,List.foldl_append]
    rw [he, ← depths_length ell gs]
    simp only [List.getD, List.getElem?_append_right (le_refl (depths ell gs).length),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact Nat.add_le_add_left (max_le hi.2 hj.2) 1 |>.trans_eq (Nat.add_comm 1 b)

private theorem gateOp_good {ell : ℕ} {gs : Gates} {i j b : ℕ} (op : Bool)
    (hi : good ell gs i b) (hj : good ell gs j b) :
    extendsGates gs (gateOp ell op gs i j).1 ∧
    good ell (gateOp ell op gs i j).1 (gateOp ell op gs i j).2 (b+2) := by
  let w := ell+gs.length
  cases op
  · change extendsGates gs (gs++[(i,j),(w,w)]) ∧ good ell (gs++[(i,j),(w,w)]) (w+1) (b+2)
    refine ⟨⟨_,rfl⟩,?_⟩
    have hW := appendGate_good hi hj
    have h := appendGate_good hW hW
    simpa [List.append_assoc,Nat.add_assoc,w] using h
  · change extendsGates gs (gs++[(i,i),(j,j),(w,w+1)]) ∧
      good ell (gs++[(i,i),(j,j),(w,w+1)]) (w+2) (b+2)
    refine ⟨⟨_,rfl⟩,?_⟩
    have hFirst := appendGate_good hi hi
    have hJ := good_extend hj (show extendsGates gs (gs++[(i,i)]) from ⟨_,rfl⟩)
    have hSecond := appendGate_good hJ hJ
    have hFirst' := good_extend hFirst
      (show extendsGates (gs++[(i,i)]) ((gs++[(i,i)])++[(j,j)]) from ⟨_,rfl⟩)
    have hIndex : ell+(gs++[(i,i)]).length = w+1 := by simp [w,Nat.add_assoc]
    rw [hIndex] at hSecond
    have h := appendGate_good hFirst' hSecond
    simpa [List.append_assoc,Nat.add_assoc,w] using h

private theorem treeLevel_good (ell : ℕ) (op : Bool) (gs : Gates) (ws : List ℕ) (b : ℕ)
    (h : ∀ i ∈ ws, good ell gs i b) :
    extendsGates gs (treeLevel ell op gs ws).1 ∧
      ∀ i ∈ (treeLevel ell op gs ws).2, good ell (treeLevel ell op gs ws).1 i (b+2) := by
  induction ws using List.twoStepInduction generalizing gs with
  | nil => simp [treeLevel,extends_refl]
  | singleton a =>
      change extendsGates gs gs ∧ ∀ i ∈ [a], good ell gs i (b+2)
      exact ⟨extends_refl gs,fun i hi => good_weaken (h i hi) (by omega)⟩
  | cons_cons a z rest ih _ =>
      let head := gateOp ell op gs a z
      have hHead := gateOp_good op (h a List.mem_cons_self) (h z (by simp))
      have hTail := ih head.1 fun i hi =>
        good_extend (h i (by simp [hi])) hHead.1
      change extendsGates gs (treeLevel ell op head.1 rest).1 ∧
        ∀ i ∈ head.2 :: (treeLevel ell op head.1 rest).2,
          good ell (treeLevel ell op head.1 rest).1 i (b+2)
      refine ⟨extends_trans hHead.1 hTail.1,?_⟩
      intro i hi
      rw [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact good_extend hHead.2 hTail.1
      · exact hTail.2 i hi

private theorem treeReduce_good (ell : ℕ) (op : Bool) (k : ℕ) (gs : Gates) (ws : List ℕ)
    (b : ℕ) (h : ∀ i ∈ ws, good ell gs i b) :
    extendsGates gs (treeReduce ell op k gs ws).1 ∧
      ∀ i ∈ (treeReduce ell op k gs ws).2, good ell (treeReduce ell op k gs ws).1 i (b+2*k) := by
  induction k generalizing gs ws b with
  | zero => simpa only [treeReduce,Nat.mul_zero,Nat.add_zero] using And.intro (extends_refl gs) h
  | succ k ih =>
    let stage := treeLevel ell op gs ws
    have hs := treeLevel_good ell op gs ws b h
    have hr := ih stage.1 stage.2 (b+2) hs.2
    change extendsGates gs (treeReduce ell op k stage.1 stage.2).1 ∧
      ∀ i ∈ (treeReduce ell op k stage.1 stage.2).2,
        good ell (treeReduce ell op k stage.1 stage.2).1 i (b+2*(k+1))
    refine ⟨extends_trans hs.1 hr.1,fun i hi => ?_⟩
    convert hr.2 i hi using 1
    omega

private def addMembershipLiteral (ell s : ℕ) (p : Gates × List ℕ) (j : ℕ) : Gates × List ℕ :=
  if (s-1).testBit j then (p.1,p.2++[j])
  else (p.1++[(j,j)],p.2++[ell+p.1.length])

private theorem membership_literals_good (ell s : ℕ) (gs : Gates) (lits js : List ℕ)
    (hPrev : ∀ i ∈ lits, good ell gs i 1) (hJs : ∀ i ∈ js, i<ell) :
    let result := js.foldl (addMembershipLiteral ell s) (gs,lits)
    extendsGates gs result.1 ∧ ∀ i ∈ result.2, good ell result.1 i 1 := by
  induction js generalizing gs lits with
  | nil => exact ⟨extends_refl gs,hPrev⟩
  | cons j rest ih =>
    have hJ := good_input gs (hJs j List.mem_cons_self)
    have hRest : ∀ i ∈ rest, i < ell := fun i hi => hJs i (List.mem_cons_of_mem _ hi)
    simp only [List.foldl_cons,addMembershipLiteral]
    split
    · refine ih gs (lits++[j]) ?_ hRest
      intro i hi
      rw [List.mem_append,List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hPrev i hi
      · exact good_weaken hJ (by decide)
    · let more := gs ++ [(j,j)]
      have he : extendsGates gs more := ⟨_,rfl⟩
      have hNew := appendGate_good hJ hJ
      have h := ih more (lits++[ell+gs.length]) ?_ hRest
      · exact ⟨extends_trans he h.1,h.2⟩
      · intro i hi
        rw [List.mem_append,List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact good_extend (hPrev i hi) he
        · exact hNew

private theorem head_good_of_nonempty {ell : ℕ} {gs : Gates} {ws : List ℕ} {b : ℕ}
    (hne : ws ≠ []) (h : ∀ i ∈ ws, good ell gs i b) : good ell gs (ws.headD 0) b := by
  cases ws with
  | nil => exact (hne rfl).elim
  | cons a ws => exact h a List.mem_cons_self

private def addMembershipClause (ell : ℕ) (acc : Gates × List ℕ) (s : ℕ) : Gates × List ℕ :=
  let lit := (List.range ell).foldl (addMembershipLiteral ell s) (acc.1, [])
  let r : Gates × ℕ :=
    if ell = 0 then (lit.1 ++ [(ell+lit.1.length,ell+lit.1.length)],ell+lit.1.length)
    else
      let t := treeReduce ell false (Nat.clog 2 ell) lit.1 lit.2
      (t.1,t.2.headD 0)
  (r.1,acc.2++[r.2])

private theorem addMembershipClause_good (ell : ℕ) (acc : Gates × List ℕ) (s : ℕ)
    (h : ∀ i ∈ acc.2, good ell acc.1 i (1+2*Nat.clog 2 ell)) :
    extendsGates acc.1 (addMembershipClause ell acc s).1 ∧
    ∀ i ∈ (addMembershipClause ell acc s).2,
      good ell (addMembershipClause ell acc s).1 i (1+2*Nat.clog 2 ell) := by
  let lit := (List.range ell).foldl (addMembershipLiteral ell s) (acc.1, [])
  have hLit := membership_literals_good ell s acc.1 [] (List.range ell)
    (by simp) (fun j hj => List.mem_range.mp hj)
  by_cases he : ell = 0
  · subst ell
    simp only [Nat.clog_zero_right,Nat.mul_zero,Nat.add_zero] at h
    simp only [addMembershipClause,List.range_zero,List.foldl_nil,
      Nat.zero_add,Nat.clog_zero_right,Nat.mul_zero,Nat.add_zero]
    change extendsGates acc.1 (acc.1++[(acc.1.length,acc.1.length)]) ∧
      ∀ i ∈ acc.2++[acc.1.length], good 0 (acc.1++[(acc.1.length,acc.1.length)]) i 1
    have hExt : extendsGates acc.1 (acc.1++[(acc.1.length,acc.1.length)]) := ⟨_,rfl⟩
    refine ⟨hExt,?_⟩
    intro i hi
    rw [List.mem_append,List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact good_extend (h i hi) hExt
    · constructor
      · simp
      · have step : depths 0 (acc.1++[(acc.1.length,acc.1.length)]) =
            depths 0 acc.1 ++ [1] := by
          have hg : (depths 0 acc.1).getD acc.1.length 0 = 0 := by
            apply List.getD_eq_default
            rw [depths_length]
            simp
          unfold depths wireDepths at *
          simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,hg,max_self,Nat.add_zero]
        rw [step, ← show (depths 0 acc.1).length = acc.1.length by simp [depths_length]]
        simp only [List.getD, List.getElem?_append_right (le_refl (depths 0 acc.1).length),
          Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
        exact le_rfl
  · unfold addMembershipClause
    dsimp only
    simp only [if_neg he]
    let combined := treeReduce ell false (Nat.clog 2 ell) lit.1 lit.2
    have hComb := treeReduce_good ell false (Nat.clog 2 ell) lit.1 lit.2 1 hLit.2
    have hExt := extends_trans hLit.1 hComb.1
    change extendsGates acc.1 combined.1 ∧
      ∀ i ∈ acc.2++[combined.2.headD 0], good ell combined.1 i (1+2*Nat.clog 2 ell)
    refine ⟨hExt,?_⟩
    intro i hi
    rw [List.mem_append,List.mem_singleton] at hi
    rcases hi with hi | rfl
    · exact good_extend (h i hi) hExt
    · by_cases he' : combined.2 = []
      · rw [he']
        exact good_weaken (good_input combined.1 (show 0 < ell by omega)) (Nat.zero_le _)
      · exact head_good_of_nonempty he' hComb.2

private theorem buildMembership_good (ell : ℕ) (idx : List ℕ) (acc : Gates × List ℕ)
    (h : ∀ i ∈ acc.2, good ell acc.1 i (1+2*Nat.clog 2 ell)) :
    let final := idx.foldl (addMembershipClause ell) acc
    final.2.length = acc.2.length + idx.length ∧
      ∀ i ∈ final.2, good ell final.1 i (1+2*Nat.clog 2 ell) := by
  induction idx generalizing acc with
  | nil => exact ⟨by simp,h⟩
  | cons s rest ih =>
    simp only [List.foldl_cons]
    have hNext := addMembershipClause_good ell acc s h
    obtain ⟨hLength,hh⟩ := ih (addMembershipClause ell acc s) hNext.2
    refine ⟨?_,hh⟩
    rw [hLength]
    unfold addMembershipClause
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

private theorem treeReduce_preserves_nonempty (ell : ℕ) (op : Bool) (k : ℕ)
    (gs : Gates) (ws : List ℕ) (h : ws ≠ []) : (treeReduce ell op k gs ws).2 ≠ [] := by
  induction k generalizing gs ws with
  | zero => exact h
  | succ k ih =>
    rw [treeReduce]
    apply ih
    cases ws with
    | nil => exact (h rfl).elim
    | cons a ws =>
      cases ws with
      | nil => simp [treeLevel]
      | cons b rest => simp [treeLevel]

/-- The mission's actual NAND membership circuit uses no more than
one literal layer plus two logarithmic families of two-layer gates. -/
theorem membershipCircuit_depth_le (N : ℕ) (S : Finset ℕ) (hSubset : S ⊆ Finset.Icc 1 N) :
    circDepth (Nat.clog 2 N) (memCircuit N S) ≤ 1+4*Nat.clog 2 N := by
  let ell := Nat.clog 2 N
  let perS := (S.sort (· ≤ ·)).foldl (addMembershipClause ell) ([],[])
  have hBuilt := buildMembership_good ell (S.sort (· ≤ ·)) ([],[]) (by simp)
  have hCard : S.card ≤ N := by
    have h := Finset.card_le_card hSubset
    simpa using h
  have hPower (i : ℕ) : i ≤ 2^i := by
    induction i with
    | zero => decide
    | succ i ih =>
      have hp : 0 < (2:ℕ)^i := by positivity
      rw [pow_succ]
      omega
  have hAnd : Nat.clog 2 ell ≤ ell := Nat.clog_le_of_le_pow (hPower ell)
  have hOr : Nat.clog 2 S.card ≤ ell := Nat.clog_mono_right 2 hCard
  by_cases hEmpty : S = ∅
  · subst S
    simp [memCircuit,circDepth,wireDepths]
  · have hPer : perS.2 ≠ [] := by
      intro h
      have hz := hBuilt.1
      change perS.2.length = _ at hz
      rw [h] at hz
      simp only [List.length_nil,Nat.zero_add,Finset.length_sort,eq_comm (a := 0)] at hz
      exact hEmpty (Finset.card_eq_zero.mp hz)
    let result := treeReduce ell true (Nat.clog 2 S.card) perS.1 perS.2
    have hPos : result.2 ≠ [] := treeReduce_preserves_nonempty _ _ _ _ _ hPer
    have hResult := treeReduce_good ell true (Nat.clog 2 S.card) perS.1 perS.2
      (1+2*Nat.clog 2 ell) hBuilt.2
    have hWire := head_good_of_nonempty hPos hResult.2
    unfold memCircuit
    dsimp only
    rw [if_neg hEmpty]
    change circDepth ell {gates := result.1,outs := [result.2.headD 0]} ≤ 1+4*ell
    simpa [circDepth,depths,wireDepths] using hWire.2.trans (show _ ≤ 1+4*ell by omega)

/-- The published maximum over all subsets is at most logarithmic in the
population. -/
theorem _root_.solution (N : ℕ) : dmax N ≤ 1+4*Nat.clog 2 N := by
  unfold dmax
  apply Finset.sup_le
  intro S hs
  exact membershipCircuit_depth_le N S (Finset.mem_powerset.mp hs)

end PPSLattice

#print axioms solution
