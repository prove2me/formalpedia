-- Prove2me | solution 1 for VHC.YoungControl.graphElection_auxiliary_cap
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-03T17:24:00.059809+00:00
-- url     : https://prove2.me/submissions/3731c450-816b-46a4-a84d-fa254f4f9750

import Theorems.hex_c7.hex_40.Thm_VHC_YoungControl_graphElection_complete
import Theorems.hex_c6.hex_46.Thm_VHC_YoungControl_clone_margin_bound
import Theorems.hex_2d.hex_80.Thm_VHC_YoungControl_pairwise_score_bound

open VHC VHC.YoungControl

private theorem clones_append (N : ℕ) (R A : List (List ℕ)) :
    cloneBallots N 0 (R++A) = cloneBallots N 0 R ++ cloneBallots N R.length A := by
  simp only [cloneBallots,List.zipIdx_append,Nat.zero_add,List.map_append]
  rw [List.zipIdx_eq_map_add (l := A) (i := R.length)]
  simp [List.map_map,Function.comp_def]

theorem solution (V U : List ℕ) (E : List (ℕ × ℕ)) (k v : ℕ) :
    let (C,R,A,_,_) := graphElection V U E k v
    ∀ d ∈ C.toFinset, d ≠ 0 → d ≠ 1 → ∀ W, W.Sublist (R++A) →
      WeakCondorcet C.toFinset W d → W.length ≤ 2 := by
  let tests := graphTests (V++U) E
  let f := fun u => vertexBallot tests (adjacentTo E v u) u
  let bg := supportBallot tests.length true ::
    List.replicate (2*(V.length+U.length+1)) (supportBallot tests.length false)
  let R := bg ++ V.map f
  let A := U.map f
  let N := R.length+U.length
  let C := ((List.range (5+tests.length)).flatMap (cloneBlock N 0)).toFinset
  change ∀ d ∈ C, d ≠ 0 → d ≠ 1 → ∀ W, W.Sublist (cloneBallots N 0 R ++ cloneBallots N R.length A) →
    WeakCondorcet C W d → W.length ≤ 2
  intro d hd hd0 hd1 W hW hw
  have hN : 2 ≤ N := by dsimp [N,R,bg]; simp; omega
  obtain ⟨c,hc,hdc⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hd)
  have hc2 : 2≤c := by
    by_contra! h
    have he : d=c := by simpa [cloneBlock,h] using hdc
    omega
  simp only [cloneBlock,if_neg (Nat.not_lt_of_ge hc2),List.rotate_zero,List.mem_map,List.mem_range] at hdc
  obtain ⟨j,hj,rfl⟩ := hdc
  let prev := if j=0 then N-1 else j-1
  have hp : prev<N := by dsimp [prev]; split <;> omega
  have hne : j ≠ prev := by dsimp [prev]; split <;> omega
  let d' := 2+(c-2)*N+prev
  have hd' : d' ∈ C := by
    apply List.mem_toFinset.mpr
    apply List.mem_flatMap.mpr
    refine ⟨c,hc,?_⟩
    simp only [cloneBlock,if_neg (Nat.not_lt_of_ge hc2),List.rotate_zero,List.mem_map,List.mem_range]
    exact ⟨prev,hp,rfl⟩
  have hcomp : CompleteVotes C (cloneBallots N 0 R ++ cloneBallots N R.length A) :=
    graphElection_complete V U E k v
  have neq : 2+(c-2)*N+j ≠ d' := fun h => hne (Nat.add_left_cancel h)
  have hpair := pairwise_score_bound hcomp hW hw hd' neq
  rw [← clones_append] at hpair
  have hlen : 0+(R++A).length ≤ N := by simp [A,N]
  have hm := clone_margin_bound hN hc2 hj (R++A) hlen
  change margin (cloneBallots N 0 (R++A)) (2+(c-2)*N+j) d' ≤ 1 at hm
  omega
