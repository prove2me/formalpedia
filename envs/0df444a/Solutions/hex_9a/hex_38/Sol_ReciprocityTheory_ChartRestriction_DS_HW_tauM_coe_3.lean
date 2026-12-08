-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.HW.tauM_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:43:58.372583+00:00
-- url     : https://prove2.me/submissions/6a166021-144c-48b2-afd8-456def7aed56

import Definitions.hex_52.hex_d2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelInner
import Definitions.hex_cf.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelGen
import Definitions.hex_c0.hex_5a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_ModelTau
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (m : Fin n → ℤ) (k : KG ε) :
    ((tauM ε m k : unitary (MV ε m →L[ℂ] MV ε m)) : MV ε m →L[ℂ] MV ε m) = tauC ε m k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold tauC; first | rfl | simp_all | ring | omega | grind | aesop)
