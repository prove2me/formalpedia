-- Prove2me | solution 1 for Formalism.L2.S.Pv.Mom.parameter_gap_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:27:17.093942+00:00
-- url     : https://prove2.me/submissions/6edfc5a7-9023-401f-bcb3-0700b6717e9a

import Definitions.hex_d6.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomSchurG
import Definitions.hex_97.hex_67.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NearParameterGap
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_e7.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_CfgTopFalseIff
import Definitions.hex_b0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_MomTie
import Theorems.hex_50.hex_fc.Thm_Formalism_L2_S_Pv_Mom_paramTieG_of
import Theorems.hex_cd.hex_a5.Thm_Formalism_MainNotions_BridgeLemma_ev_L
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.Mom
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Bridge
namespace Formalism.L2.S.Pv.Mom
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (Cg cb Cu cT CT C0 : ℝ) :
    ParamTieGF Fm Cg cb Cu cT CT C0 := by
  intro Cn
  obtain ⟨x0, -, hx0⟩ := Formalism.MainNotions.BridgeLemma.ev_L (Fm := Fm) ((1000 + |Cn|) / Formalism.MainNotions.S.sCl Fm)
  refine ⟨x0, fun x hx i hH => ?_⟩
  have hCl : 0 < Formalism.MainNotions.S.sCl Fm := hH.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine paramTieG_of hH.1 Cn ?_
  have h := hx0 x hx i
  rw [div_le_iff₀ hCl] at h
  linarith
end Formalism.L2.S.Pv.Mom
