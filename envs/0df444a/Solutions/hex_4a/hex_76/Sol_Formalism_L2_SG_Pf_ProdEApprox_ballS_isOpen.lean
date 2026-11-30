-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEApprox.ballS_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:07:07.126431+00:00
-- url     : https://prove2.me/submissions/3e2d06b6-5902-4fc8-8da0-70390115e978

import Mathlib
import Definitions.hex_1b.hex_96.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_LocalIntegralOfSubstitution
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_ExistsLatticeAutomorphismApprox
import Definitions.hex_98.hex_0c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StrongApproximation_DedekindLFunctions
import Definitions.hex_5c.hex_15.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ProdEApproxAd
import Theorems.hex_bc.hex_35.Thm_Formalism_L2_SG_Pf_ProdEApprox_mem_ballS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField ValuativeRel
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEApprox
variable {K : Type*} [Field K] [ValuativeRel K]
namespace Formalism.L2.SG.Pf.ProdEApprox
theorem _root_.solution [TopologicalSpace K] [IsValuativeTopology K] {c : K} (hc : c ≠ 0) :
    IsOpen (ballS c : Set K) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hv : valuation K c ≠ 0 := by simpa using hc
  refine IsValuativeTopology.mem_nhds_iff'.mpr ⟨Units.mk0 _ hv, fun y hy => ?_⟩
  have hy' : valuation K (y - x) < valuation K c := by simpa using hy
  rw [SetLike.mem_coe, mem_ballS]
  have e : y = (y - x) + x := by ring
  rw [e]
  exact Valuation.map_add_le _ hy'.le hx
end Formalism.L2.SG.Pf.ProdEApprox
