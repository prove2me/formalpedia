-- Prove2me | solution 1 for DynApproxIdx.Main.native_complete_operation_from_linked_traces
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T01:25:40.394903+00:00
-- url     : https://prove2.me/submissions/9e430d81-7e4e-4e00-b319-77d396a81dc1

import Definitions.hex_8d.hex_8d.Def_DynApproxIdx_Main_NativeOperationCompletion

open DynBrooks DynApproxIdx.Main DynApproxIdx.Main.NativeOperationCompletion

private theorem consecutive {w : ℕ} (P : Program) (η : ℕ → BitVec w) (s : Config w) (i j : ℕ) :
    run P η s (i+j)=run P η (run P η s i) j := by
  rw [Nat.add_comm i j,run,Function.iterate_add_apply]
  rfl

theorem solution : NativeOperationCompletion.Spec := by
  intro w R η c front body space u d last prefixStarted tailStarted frontSpace nextSpace
  classical
  have reached : run R η c (front+body)=d := consecutive R η c front body
  have final : IsCompleted R (run R η c (front+body)) := reached.symm ▸ last
  have earliest (j : ℕ) (hi : j<front+body) : ¬IsCompleted R (run R η c j) := by
    by_cases h : j<front
    · exact prefixStarted j h
    · rw [show j=front+(j-front) by omega,consecutive]
      exact tailStarted _ (by omega)
  have found : ∃j,IsCompleted R (run R η c j) := ⟨front+body,final⟩
  have equal : Nat.find found=front+body := (Nat.find_eq_iff found).mpr ⟨final,earliest⟩
  refine ⟨by simp [complete,found,equal,reached],?_,?_⟩
  · apply le_antisymm
    · exact iInf_le_of_le (front+body) (iInf_le_of_le final le_rfl)
    · apply le_iInf
      intro i
      apply le_iInf
      intro done
      exact ENat.natCast_le_natCast.mpr (by by_contra! h;exact earliest i h done)
  · intro j hi
    by_cases small : j≤front
    · exact frontSpace j small
    · rw [show j=front+(j-front) by omega,consecutive]
      exact nextSpace _ (by omega)
