-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.frMap_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:48:32.745265+00:00
-- url     : https://prove2.me/submissions/948ec179-2b89-4371-ae82-a657a542b8d2

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R] (s : R)
variable (L : Type*) [CommRing L] [Algebra R L] [IsLocalization.Away s L] [Algebra K L] [IsScalarTower K R L]
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution (k : ℕ) (g : R) : frMap (K := K) s L k g = 0 ↔ ∃ m : ℕ, s ^ m * g = 0 := by
  have h : algebraMap R L s * (IsLocalization.Away.invSelf s : L) = 1 := IsLocalization.Away.mul_invSelf s
  have hu : IsUnit ((IsLocalization.Away.invSelf s : L) ^ k) := (IsUnit.of_mul_eq_one _ (by rwa [mul_comm] at h)).pow k
  rw [frMap_apply, hu.mul_left_eq_zero, IsLocalization.map_eq_zero_iff (Submonoid.powers s)]
  constructor
  · rintro ⟨⟨_, m, rfl⟩, hm⟩
    exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨⟨_, m, rfl⟩, hm⟩
end Formalism.MainNotions.Gaps.EtaleWeightGaps
