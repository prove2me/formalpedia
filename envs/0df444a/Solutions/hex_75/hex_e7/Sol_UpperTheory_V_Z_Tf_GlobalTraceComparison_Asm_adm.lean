-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T01:12:00.409902+00:00
-- url     : https://prove2.me/submissions/d9e824c6-d5cd-4629-bd56-bcbd55d43eed

import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_75.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalFixedOpenSubgroupGLw
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_46.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_Imports
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_3f.hex_bd.Thm_GlobalTheory_LFun_SatCompare_isOpen_isCompact_KGL
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter
import Theorems.hex_58.hex_db.Thm_PositivityTheory_Tls2_BZGL_irreducibleAdmissibleGL_top
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep GlobalTheory.PRep
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
theorem _root_.solution :
    UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.admitted := by
  intro E _ _ _ n w τ U hU
  letI := GlobalTheory.LocalData.complRel w
  haveI := GlobalTheory.LocalData.isLocalField w
  have hadm := PositivityTheory.Tls2.BZGL.irreducibleAdmissibleGL_top (w.adicCompletion E) n τ.V τ.ρ τ.smooth τ.irred
  obtain ⟨ho, hc⟩ := GlobalTheory.LFun.SatCompare.isOpen_isCompact_KGL (E := E) w n
  have hsmall : FiniteDimensional ℂ (fixed τ.ρ (U ⊓ GlobalTheory.LFun.KGL w n)) :=
    hadm.2 _ (hU.inter ho) (hc.inter_left (U.isClosed_of_isOpen hU))
  have hle : fixed τ.ρ U ≤ fixed τ.ρ (U ⊓ GlobalTheory.LFun.KGL w n) := fun v hv h => hv ⟨h.1, h.2.1⟩
  exact Submodule.finiteDimensional_of_le hle
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
