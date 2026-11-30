-- Prove2me | solution 1 for ModelDimension.Near.vV_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:54.378818+00:00
-- url     : https://prove2.me/submissions/37c66999-6e42-4c15-845c-7a04a1c1488d

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {n r : ℕ}
variable {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
namespace ModelDimension.Near
theorem _root_.solution {x : K} (hx : x ≠ 0) (h1 : x ∈ (algebraMap V K).range) (h2 : x⁻¹ ∈ (algebraMap V K).range) :
    vV V x = 0 := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  have hle : valV V x ≤ 1 := by
    rw [← ha]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ a
  have hle' : valV V x⁻¹ ≤ 1 := by
    rw [← hb]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ b
  have hge : 1 ≤ valV V x := by
    calc (1 : _) = valV V (x * x⁻¹) := by rw [mul_inv_cancel₀ hx, map_one]
      _ = valV V x * valV V x⁻¹ := map_mul _ _ _
      _ ≤ valV V x * 1 := by gcongr
      _ = valV V x := mul_one _
  unfold vV
  rw [le_antisymm hle hge, WithZero.log_one, neg_zero]
end ModelDimension.Near
