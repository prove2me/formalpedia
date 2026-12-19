-- Prove2me | solution 1 for UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.unramOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-19T01:11:53.762655+00:00
-- url     : https://prove2.me/submissions/90a19771-3446-4563-99f1-95a2156a0604

import Definitions.hex_54.hex_0e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_FinprodSplitAlt
import Definitions.hex_0d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicUnitaryPointEqOfSectionComponentsEq
import Definitions.hex_bf.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_TraceAsymptotics_UnramOf
import Theorems.hex_85.hex_61.Thm_GlobalTheory_LocInj_cLoc_mem_UL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open scoped Classical
namespace UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
theorem _root_.solution :
    UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm.UnramOf := by
  intro E _ _ _ n S π K' hlev w hw hK
  obtain ⟨φ, hφ, h0, hfix⟩ := hlev
  refine ⟨φ, hφ, h0, fun x hx hk => hfix w hw x hx ?_⟩
  have hmem : cLoc w x ∈ UL n w := by
    by_cases hs : IsSplitAt w
    · unfold UL
      rw [if_pos hs]
      trivial
    · exact GlobalTheory.LocInj.cLoc_mem_UL hs x
  refine ⟨⟨cLoc w x, hmem⟩, ?_, rfl⟩
  rw [hK]
  exact Subgroup.mem_subgroupOf.2 hk
end UpperTheory.V.Z.Tf.GlobalTraceComparison.Asm
