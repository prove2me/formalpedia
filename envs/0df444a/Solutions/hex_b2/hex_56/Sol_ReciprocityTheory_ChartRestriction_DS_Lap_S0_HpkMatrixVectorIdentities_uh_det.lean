-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities.uh_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:05:31.580371+00:00
-- url     : https://prove2.me/submissions/56ee58fb-6d5c-4010-87c7-8cc726ff652c

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_db.hex_75.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_HermitianMeasures_MuSHaar
import Definitions.hex_3e.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_SquareIntegrableSiegelDomain
import Theorems.hex_73.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_HpkMatrixVectorIdentities_Hpk_det_unit
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
theorem _root_.solution {k r : ℕ} {a : Mat k r} (ha : a ∈ UH (Hpk k r)) : IsUnit a.det := by
  have h := congrArg Matrix.det (show aᴴ * Hpk k r * a = Hpk k r from ha)
  rw [Matrix.det_mul, Matrix.det_mul] at h
  have hH := Hpk_det_unit k r
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, mul_zero] at h
  exact hH.ne_zero h.symm
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.HpkMatrixVectorIdentities
