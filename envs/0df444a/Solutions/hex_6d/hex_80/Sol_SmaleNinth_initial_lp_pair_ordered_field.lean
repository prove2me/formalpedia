-- Prove2me | solution 1 for SmaleNinth.initial_lp_pair_ordered_field
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-28T22:22:56.001689+00:00
-- url     : https://prove2.me/submissions/e30062ea-0dc6-4562-b741-8733e10fb785

-- Ordered-field adaptation of OpenAI's InitialPairParity.lean (Apache-2.0).
import Definitions.hex_55.hex_a0.Def_OAILP_Recovery_InitialPairShared
import Definitions.hex_13.hex_a6.Def_OAILP_Recovery_PairBuilderPublish
import Definitions.hex_31.hex_65.Def_OAILP_Recovery_PairAccess
import Theorems.hex_0a.hex_2b.Thm_OAI_Optimization_LinearProgramming_Recovery_InitialPair_program_spec
import Theorems.hex_7b.hex_4f.Thm_OAI_Optimization_LinearProgramming_Recovery_InitialPair_stepBound_le
import Theorems.hex_1a.hex_79.Thm_OAI_Optimization_LinearProgramming_Recovery_InitialPair_retained_after_pair
import Theorems.hex_d1.hex_b8.Thm_SmaleNinth_complementary_bases_over_ordered_field

open Matrix OAI.Optimization.LinearProgramming
open OAI.Optimization.LinearProgramming.RAM OAI.Optimization.LinearProgramming.RAM.Callable
open OAI.Optimization.LinearProgramming.Recovery
open scoped Matrix

theorem solution {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : ℕ} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K) :
    ∃ (native caller : Memory K) (r s : ℕ) (D : Matrix (Fin r) (Fin (m+1)) K)
      (E : Matrix (Fin s) (Fin (m+1)) K),
      InitialPair.fragment.Run (fun _ : K => True)
        (Odd.memory (start [] ([] : List K)).memory (start [m,d] (lpInput A b)).memory)
        (InitialPair.fragmentTime m d) (Odd.memory native caller) ∧
      Footprint (PairBuilder.capacity (d+1) (m+1) 0-1) (native.atPC 0) ∧
      InitialPair.Retained A b caller ∧
      PairBuilder.Prepared false (InitialPair.layout m d) (slackColumns A b)ᵀ D E caller ∧ r ≤ d+1 := by
  let P := fun _ : K => True
  let blank := (start [] ([] : List K)).memory
  let layout := InitialPair.layout m d
  obtain ⟨caller,k,hk,first,ready⟩ := InitialPair.program_spec A b P True.intro True.intro
    (fun _ _ => True.intro) (fun _ => True.intro)
  have onTape : PairBuilder.InputRegs layout caller :=
    ⟨ready.header.height,ready.header.dimension,ready.header.input,ready.header.output,
      ready.header.scratch,ready.header.clean⟩
  have blankFoot : Footprint layout.previous (blank.atPC 0) :=
    ⟨fun _ => le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨native,last,r,s,D,E,run,foot,saved,pair,rank⟩ :=
    SmaleNinth.complementary_bases_over_ordered_field false layout (slackColumns A b)ᵀ blank caller
      onTape ready.transpose blankFoot
  have lifted := Odd.leaf_run P blank (fun _ => True.intro) first
  have time : 4*k+PairBuilder.time layout ≤ InitialPair.fragmentTime m d :=
    Nat.add_le_add_right (Nat.mul_le_mul_left 4 (hk.trans (InitialPair.stepBound_le m d))) _
  exact ⟨native,last,r,s,D,E,(lifted.seq run).mono time,foot,
    InitialPair.retained_after_pair ready saved,pair,rank⟩
