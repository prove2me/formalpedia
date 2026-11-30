-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.eO_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:55:58.844136+00:00
-- url     : https://prove2.me/submissions/964649ae-1d32-4b10-9b8a-8e3b126d5b3b

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_b4.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentBoundLevelIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)
include P
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution : 1 ≤ eO (O := O) l := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible P.hl0 hϖ
  have hv : IsDiscreteValuationRing.addVal O (l : O) = n := by
    rw [hu, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, IsDiscreteValuationRing.addVal_eq_zero_of_unit]
    simp
  have hn : n ≠ 0 := by
    rintro rfl
    have h := P.hl
    rw [hu, pow_zero, mul_one, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
    exact h u.isUnit
  unfold eO
  rw [hv]
  simp
  omega
end Formalism.MainNotions.N.FrobeniusPowerSeries
