-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.sphMono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:33:56.050618+00:00
-- url     : https://prove2.me/submissions/e2e6f400-7280-4391-a451-97ab3198149d

import Definitions.hex_39.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_Target
import Definitions.hex_0d.hex_11.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_IsobaricBaseChange_IntegralCoefficientBaseChange_ResidualRigidity_SphLocProd
import Definitions.hex_2c.hex_90.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_SphMono
import Theorems.hex_7e.hex_d3.Thm_GlobalTheory_IwahoriInj_mem_fixed
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e1.hex_a0.Thm_GlobalTheory_OpTrace_mem_fixed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.PRep
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail
namespace PositivityTheory.Rg.BcB.F.Tail
theorem _root_.solution : SphMono := by
  intro E _ _ _ n D w K K' hle h
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 h
  exact (Submodule.ne_bot_iff _).2
    ⟨v, GlobalTheory.LGrp.mem_fixed.2 fun k hk => GlobalTheory.LGrp.mem_fixed.1 hv k (hle hk), hv0⟩
end PositivityTheory.Rg.BcB.F.Tail
