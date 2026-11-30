-- Prove2me | solution 1 for MSTCuts2027.Parallel.Impl.prune_node_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:16:27.416825+00:00
-- url     : https://prove2.me/submissions/fb00ece4-59f3-4093-9d2e-fb36a21bedc2

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
import Theorems.hex_b4.hex_74.Thm_MSTCuts2027_Parallel_Impl_elim_spec

open MSTCuts2027.Parallel Prog

private theorem cutBase_le_wordBound (n : ℕ) : cutBase n ≤ wordBound n := by
  unfold wordBound
  apply pow6_bound
  unfold cutBase treeBase
  have hq : (n+1)^4 = n*n*n*n + 4*(n*n*n) + 6*(n*n) + 4*n + 1 := by ring
  nlinarith [hq]

theorem solution : ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x l j i u v p : ℕ),
    IsReady n σ → x < n → l < n → j + 1 < n → 2 * i + 1 < n → u < n → v < n →
    σ.mem (treeAddr n x l j (2 * i)) = (u : ℤ) → σ.mem (treeAddr n x l j (2 * i + 1)) = (v : ℤ) →
    σ.mem (tableAddr n u v) = (p : ℤ) → p + n ≤ wordBound n →
    ∃ o, Halts (machine P) algorithms Prog.pPruneNode [(x : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] σ o ∧
      o.store = { σ with mem := Function.update σ.mem (treeAddr n x l (j + 1) i) (survivor σ.mem p x u v) } ∧
      o.reads ⊆ pruneNodeReads n x l j i u v p ∧
      o.writes = {Loc.word (treeAddr n x l (j + 1) i)} ∧ o.work ≤ 10 ∧ o.depth ≤ 10 := by
  intro n P σ x l j i u v p hσ hx hl hj hi hu hv hU hV hP hpW
  have hWb : (n + 2) ^ 6 ≤ (machine P).wordMax := le_refl _
  have hWd : (machine P).wordMax = wordBound n := rfl
  have hCB := cutBase_le_wordBound n
  set S := pruneNodeReads n x l j i u v p with hSdef
  have h0S : Loc.word 0 ∈ S := by simp [S, pruneNodeReads]
  set t := treeAddr n x l (j + 1) i with ht
  have htlt : t < cutBase n := treeAddr_lt hx hl hj (by omega)
  have htge : treeBase n ≤ t := treeAddr_ge _ _ _ _
  have htb1 : 1 ≤ treeBase n := by unfold treeBase; omega
  have hnW : n ≤ wordBound n := by unfold cutBase treeBase at hCB; nlinarith
  have h2n : 2 * n ≤ wordBound n := by unfold cutBase treeBase at hCB; nlinarith
  apply spec_of_halts (body := pruneNodeBody) rfl
  set v0 := frame [(x : ℤ), (l : ℤ), (j : ℤ), (i : ℤ)] with hv0
  -- statement 1: setVar 4
  have hx0 : EvalTo (machine P) σ v0 (.var 0) (x : ℤ) S := evalTo_natVar rfl (by omega)
  have hl0 : EvalTo (machine P) σ v0 (.var 1) (l : ℤ) S := evalTo_natVar rfl (by omega)
  have hj0 : EvalTo (machine P) σ v0 (.var 2) (j : ℤ) S := evalTo_natVar rfl (by omega)
  have hi0 : EvalTo (machine P) σ v0 (.var 3) (i : ℤ) S := evalTo_natVar rfl (by omega)
  have h2i : EvalTo (machine P) σ v0 (2 * .var 3) ((2 * i : ℕ) : ℤ) S :=
    evalTo_natMul (evalTo_natConst 2 (by omega)) hi0 (by omega)
  have h2i1 : EvalTo (machine P) σ v0 (2 * .var 3 + 1) ((2 * i + 1 : ℕ) : ℤ) S :=
    evalTo_natAdd h2i (evalTo_natConst 1 (by omega)) (by omega)
  have ht1 : treeAddr n x l j (2 * i) < cutBase n := treeAddr_lt hx hl (by omega) (by omega)
  have ht2 : treeAddr n x l j (2 * i + 1) < cutBase n := treeAddr_lt hx hl (by omega) (by omega)
  have e1 : EvalTo (machine P) σ v0 (.read (eTree (.var 0) (.var 1) (.var 2) (2 * .var 3)))
      (u : ℤ) S :=
    evalTo_natRead (evalTo_eTree hσ.1 h0S hWb hx0 hl0 hj0 h2i (by omega) (by omega) (by omega)
      (by omega)) (by omega) (by simp [S, pruneNodeReads]) hU (by omega)
  refine spec_seq (spec_setVar e1 ?_)
  intro r1 hr1
  dsimp only
  set v1 := Function.update v0 4 (u : ℤ) with hv1
  have hx1 : EvalTo (machine P) σ v1 (.var 0) (x : ℤ) S := evalTo_natVar rfl (by omega)
  have hl1 : EvalTo (machine P) σ v1 (.var 1) (l : ℤ) S := evalTo_natVar rfl (by omega)
  have hj1 : EvalTo (machine P) σ v1 (.var 2) (j : ℤ) S := evalTo_natVar rfl (by omega)
  have hi1 : EvalTo (machine P) σ v1 (.var 3) (i : ℤ) S := evalTo_natVar rfl (by omega)
  have h2i1' : EvalTo (machine P) σ v1 (2 * .var 3 + 1) ((2 * i + 1 : ℕ) : ℤ) S :=
    evalTo_natAdd (evalTo_natMul (evalTo_natConst 2 (by omega)) hi1 (by omega))
      (evalTo_natConst 1 (by omega)) (by omega)
  have e2 : EvalTo (machine P) σ v1 (.read (eTree (.var 0) (.var 1) (.var 2) (2 * .var 3 + 1)))
      (v : ℤ) S :=
    evalTo_natRead (evalTo_eTree hσ.1 h0S hWb hx1 hl1 hj1 h2i1' (by omega) (by omega) (by omega)
      (by omega)) (by omega) (by simp [S, pruneNodeReads]) hV (by omega)
  refine spec_seq (spec_setVar e2 ?_)
  intro r2 hr2
  dsimp only
  set v2 := Function.update v1 5 (v : ℤ) with hv2
  have hx2 : EvalTo (machine P) σ v2 (.var 0) (x : ℤ) S := evalTo_natVar rfl (by omega)
  have hl2 : EvalTo (machine P) σ v2 (.var 1) (l : ℤ) S := evalTo_natVar rfl (by omega)
  have hj2 : EvalTo (machine P) σ v2 (.var 2) (j : ℤ) S := evalTo_natVar rfl (by omega)
  have hi2 : EvalTo (machine P) σ v2 (.var 3) (i : ℤ) S := evalTo_natVar rfl (by omega)
  have hu2 : EvalTo (machine P) σ v2 (.var 4) (u : ℤ) S := evalTo_natVar rfl (by omega)
  have hvv2 : EvalTo (machine P) σ v2 (.var 5) (v : ℤ) S := evalTo_natVar rfl (by omega)
  have hj12 : EvalTo (machine P) σ v2 (.var 2 + 1) ((j + 1 : ℕ) : ℤ) S :=
    evalTo_natAdd hj2 (evalTo_natConst 1 (by omega)) (by omega)
  have hT2 : EvalTo (machine P) σ v2 (eTree (.var 0) (.var 1) (.var 2 + 1) (.var 3)) (t : ℤ) S :=
    evalTo_eTree hσ.1 h0S hWb hx2 hl2 hj12 hi2 (by omega) (by omega) (by omega) (by omega)
  have hp2 : EvalTo (machine P) σ v2 (.read (eTable (.var 4) (.var 5))) (p : ℤ) S :=
    evalTo_natRead (evalTo_eTable hσ.1 h0S hWb hu2 hvv2 (by omega) (by omega))
      (by have := tableAddr_lt hu hv; have := table_lt_treeBase (n := n); omega)
      (by simp [S, pruneNodeReads]) hP (by omega)
  have hargs : EvalListTo (machine P) σ v2
      [.var 0, .var 4, .var 5, .read (eTable (.var 4) (.var 5)),
        eTree (.var 0) (.var 1) (.var 2 + 1) (.var 3)]
      [(x : ℤ), (u : ℤ), (v : ℤ), (p : ℤ), (t : ℤ)] S :=
    evalListTo_cons hx2 (evalListTo_cons hu2 (evalListTo_cons hvv2 (evalListTo_cons hp2
      (evalListTo_cons hT2 evalListTo_nil))))
  refine spec_seq (spec_call_halts hargs
    (MSTCuts2027.Parallel.Impl.elim_spec n P σ x u v p t hσ hx hu hv hpW (by omega)) ?_)
  rintro oe ⟨hst, hrd, hwr, hwk, hdp⟩ r3 hr3
  dsimp only
  set aN : ℕ := if (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0) then v else u with haN
  have hA : (if (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0) then (v : ℤ) else (u : ℤ)) = (aN : ℤ) := by
    rw [haN]; split_ifs <;> rfl
  rw [hA] at hst
  rw [hst]
  set σ1 : Store ℝ := { σ with mem := Function.update σ.mem t (aN : ℤ) } with hσ1
  have h01 : σ1.mem 0 = n := by
    simp only [σ1]; rw [Function.update_of_ne (by omega)]; exact hσ.1
  have haNle : aN ≤ u + v := by rw [haN]; split_ifs <;> omega
  have haNlt : aN < n := by rw [haN]; split_ifs <;> omega
  have hx3 : EvalTo (machine P) σ1 v2 (.var 0) (x : ℤ) S := evalTo_natVar rfl (by omega)
  have hl3 : EvalTo (machine P) σ1 v2 (.var 1) (l : ℤ) S := evalTo_natVar rfl (by omega)
  have hj3 : EvalTo (machine P) σ1 v2 (.var 2) (j : ℤ) S := evalTo_natVar rfl (by omega)
  have hi3 : EvalTo (machine P) σ1 v2 (.var 3) (i : ℤ) S := evalTo_natVar rfl (by omega)
  have hu3 : EvalTo (machine P) σ1 v2 (.var 4) (u : ℤ) S := evalTo_natVar rfl (by omega)
  have hv3 : EvalTo (machine P) σ1 v2 (.var 5) (v : ℤ) S := evalTo_natVar rfl (by omega)
  have hj13 : EvalTo (machine P) σ1 v2 (.var 2 + 1) ((j + 1 : ℕ) : ℤ) S :=
    evalTo_natAdd hj3 (evalTo_natConst 1 (by omega)) (by omega)
  have hT3 : EvalTo (machine P) σ1 v2 (eTree (.var 0) (.var 1) (.var 2 + 1) (.var 3)) (t : ℤ) S :=
    evalTo_eTree h01 h0S hWb hx3 hl3 hj13 hi3 (by omega) (by omega) (by omega) (by omega)
  have hrd3 : EvalTo (machine P) σ1 v2 (.read (eTree (.var 0) (.var 1) (.var 2 + 1) (.var 3)))
      (aN : ℤ) S :=
    evalTo_natRead hT3 (by omega) (by simp [S, pruneNodeReads, t])
      (by simp [σ1]) (by omega)
  have hval : EvalTo (machine P) σ1 v2
      (.var 4 + .var 5 - .read (eTree (.var 0) (.var 1) (.var 2 + 1) (.var 3)))
      ((u + v - aN : ℕ) : ℤ) S :=
    evalTo_natSub (evalTo_natAdd hu3 hv3 (by omega)) hrd3 haNle (by omega)
  refine spec_write hT3 (by omega) hval ?_
  intro r4 hr4
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hsv : ((u + v - aN : ℕ) : ℤ) = survivor σ.mem p x u v := by
      unfold survivor
      rw [haN]
      by_cases hc : (σ.mem (p + x) = 0 ↔ σ.mem (p + u) = 0)
      · have hc' : (σ.mem (p + x) ≠ 0 ↔ σ.mem (p + u) ≠ 0) := by
          rw [ne_eq, ne_eq, not_iff_not]; exact hc
        rw [if_pos hc, if_pos hc']; push_cast [show v ≤ u + v by omega]; ring
      · have hc' : ¬ (σ.mem (p + x) ≠ 0 ↔ σ.mem (p + u) ≠ 0) := by
          rw [ne_eq, ne_eq, not_iff_not]; exact hc
        rw [if_neg hc, if_neg hc']; push_cast [show u ≤ u + v by omega]; ring
    simp only [σ1, Function.update_idem, hsv]
  · simp only [Finset.union_subset_iff]
    refine ⟨hr1, hr2, ⟨hr3, hrd.trans ?_⟩, hr4⟩
    simp [S, pruneNodeReads, Finset.insert_subset_iff]
  · rw [hwr]; simp
  · rw [hwk]; norm_num
  · rw [hdp]; norm_num
