-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Kon.finsum_mass_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:28:58.1079+00:00
-- url     : https://prove2.me/submissions/6203207b-ca90-4d0e-a6c9-3442b5f551b2

import Mathlib
import Definitions.hex_98.hex_f3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzKFour
import Definitions.hex_d6.hex_cd.Def_Development_DiscreteGroups_GlobalIrreducibility_MassEqZeroOfNotPrimary
import Theorems.hex_d4.hex_30.Thm_DiscreteGroups_sglob_DzType_Kon_mem_polys

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Kon
variable {F : Type} [Field F] [Finite F]
namespace DiscreteGroups.sglob.DzType.Kon
theorem _root_.solution (V : Type) [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : Module.End F V → ℂ) (X : F[X] → ℂ) :
    ∑ᶠ P ∈ {P : F[X] | P.Monic ∧ P.natDegree = Module.finrank F V ∧ P.coeff 0 ≠ 0}, mass φ P * X P =
      ∑ P ∈ polys (F := F) V, mass φ P * X P := by
  rw [finsum_mem_def]
  rw [finsum_eq_sum_of_support_subset _ (s := polys (F := F) V) ?_]
  · refine Finset.sum_congr rfl fun P hP => ?_
    rw [Set.indicator_of_mem (mem_polys.1 hP).2]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, mem_polys]
    by_cases hS : P ∈ {P : F[X] | P.Monic ∧ P.natDegree = Module.finrank F V ∧ P.coeff 0 ≠ 0}
    · refine ⟨?_, hS⟩
      by_contra hc
      apply hP
      rw [Set.indicator_of_mem hS]
      have hm : mass φ P = 0 := by
        unfold mass
        exact finsum_mem_of_eqOn_zero fun g hg => absurd ⟨g, hg⟩ hc
      rw [hm, zero_mul]
    · exact absurd (Set.indicator_of_notMem hS _) hP
end DiscreteGroups.sglob.DzType.Kon
