-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.Lap.continuous_blkW_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:34:44.057679+00:00
-- url     : https://prove2.me/submissions/5040c7c0-0cb1-4f1c-ae59-b6a637e79d26

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
theorem solution {k r : ℕ} (g : Mat k r) : Continuous fun x : Mat k r => blkW k r (g⁻¹ * x * g) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Mat; try unfold blkW; first | fun_prop | continuity | measurability | simp_all | aesop)
