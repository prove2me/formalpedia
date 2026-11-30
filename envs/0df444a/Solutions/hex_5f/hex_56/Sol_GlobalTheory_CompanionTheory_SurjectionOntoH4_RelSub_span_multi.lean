-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub.span_multi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:53:05.470228+00:00
-- url     : https://prove2.me/submissions/8a5a8784-0bf2-4d61-b977-f50fc8473471

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_24.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegMul
import Definitions.hex_96.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExceptionalIdealLeSpanPosDegree
import Definitions.hex_83.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelativeFormsMapMemSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
theorem _root_.solution {K M N ι : Type} [Semiring K] [AddCommMonoid M] [Module K M] [AddCommMonoid N] [Module K N]
    [Fintype ι] [DecidableEq ι] (F : (ι → M) → N) (T : Submodule K N)
    (hadd : ∀ (x : ι → M) (i : ι) (y z : M), F (Function.update x i (y + z)) =
      F (Function.update x i y) + F (Function.update x i z))
    (hsmul : ∀ (x : ι → M) (i : ι) (c : K) (y : M), F (Function.update x i (c • y)) =
      c • F (Function.update x i y))
    (V : ι → Set M) (h : ∀ x : ι → M, (∀ i, x i ∈ V i) → F x ∈ T)
    (x : ι → M) (hx : ∀ i, x i ∈ Submodule.span K (V i)) : F x ∈ T := by
  have key : ∀ s : Finset ι, ∀ x : ι → M, (∀ i ∈ s, x i ∈ Submodule.span K (V i)) →
      (∀ i, i ∉ s → x i ∈ V i) → F x ∈ T := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro x _ h2; exact h x fun i => h2 i (by simp)
    | insert i s hi ih =>
      intro x h1 h2
      have claim : ∀ y ∈ Submodule.span K (V i), F (Function.update x i y) ∈ T := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem y hy =>
          refine ih _ (fun j hj => ?_) (fun j hj => ?_)
          · have hne : j ≠ i := fun e => hi (e ▸ hj)
            rw [Function.update_of_ne hne]
            exact h1 j (Finset.mem_insert_of_mem hj)
          · by_cases e : j = i
            · subst e
              simpa using hy
            · rw [Function.update_of_ne e]
              exact h2 j (by simp [e, hj])
        | zero =>
          have h0 := hsmul x i 0 0
          rw [zero_smul, zero_smul] at h0
          rw [h0]
          exact T.zero_mem
        | add y z _ _ hy hz => rw [hadd]; exact T.add_mem hy hz
        | smul c y _ hy => rw [hsmul]; exact T.smul_mem c hy
      have h3 := claim (x i) (h1 i (Finset.mem_insert_self _ _))
      rwa [Function.update_eq_self] at h3
  exact key Finset.univ x (fun i _ => hx i) fun i hi => absurd (Finset.mem_univ i) hi
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelSub
