-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.HW.urepHom_toMK_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:44:53.017313+00:00
-- url     : https://prove2.me/submissions/fe6708fb-3b6b-4d70-a4e5-840d2cfde660

import Definitions.hex_4a.hex_fc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_DerivExistsAllPosStatement
import Definitions.hex_eb.hex_6b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ContinuousRepresentations_URepHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution {ε : Fin n → Bool} (k k' : KG ε) : toMK (k * k') = toMK k * toMK k' := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold toMK; first | rfl | omega | ring | norm_num | simp_all | grind)
