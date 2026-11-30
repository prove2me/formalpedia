-- Prove2me | solution 1 for GlobalTheory.HermNbr.mem_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:25:02.504044+00:00
-- url     : https://prove2.me/submissions/52ef39a0-5413-4d99-a26b-e136bfd1bfd8

import Mathlib
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitMulMemIff
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StdPowMemOfLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open GlobalTheory GlobalTheory.HermNbr
variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K]
  [Algebra O K] [IsFractionRing O K] {r : ℕ}
omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
namespace GlobalTheory.HermNbr
theorem _root_.solution {x : Fin r → K} :
    x ∈ Submodule.span O (Set.range (Pi.basisFun K (Fin r))) ↔
      ∀ i, x i ∈ (algebraMap O K).range := by
  classical
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro i
      rw [Pi.basisFun_apply, Pi.single_apply]
      split_ifs
      · exact ⟨1, map_one _⟩
      · exact ⟨0, map_zero _⟩
    | zero => intro i; exact ⟨0, map_zero _⟩
    | add y z _ _ hy hz => intro i; exact add_mem (hy i) (hz i)
    | smul a y _ hy =>
      intro i
      rw [Pi.smul_apply, Algebra.smul_def]
      exact mul_mem ⟨a, rfl⟩ (hy i)
  · intro hx
    choose a ha using hx
    have : x = ∑ i, a i • Pi.basisFun K (Fin r) i := by
      funext j
      simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply, Algebra.smul_def, ha]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
end GlobalTheory.HermNbr
