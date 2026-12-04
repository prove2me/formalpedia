-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kfour.exists_compact_AE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:41:51.941642+00:00
-- url     : https://prove2.me/submissions/3cd9ad6d-0e21-4e04-af43-2df907ef82cd

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_e1.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_UnitsBorelSpace_BorelSpaceDoubledGroup
import Definitions.hex_52.hex_0b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_BlockTriangularFrames_SiegelParabolicEqStabiliserCols
import Definitions.hex_e3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MeanSquareAddFundamentalDomainOfCocompact
import Definitions.hex_fc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsNhdsZeroPrincipalEqZero
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_34.hex_d1.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_DoubledGroupTopologicalProperties
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kfour
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.kfour
theorem _root_.solution : ∃ C : Set (AE F E), IsCompact C ∧ ∀ z : AE F E, ∃ x : E, inclR (F := F) (AF F) x + z ∈ C := by
  obtain ⟨K, hK, hKa⟩ := GlobalTheory.AdeleCocompact.exists_compact_adele F
  refine ⟨(bsA F E).equivFun.symm '' Set.univ.pi (fun _ => K), ?_, ?_⟩
  · exact (isCompact_univ_pi fun _ => hK).image
      (IsModuleTopology.continuous_of_linearMap (bsA F E).equivFun.symm.toLinearMap)
  · intro z
    choose y hy using fun k => hKa ((bsA F E).repr z k)
    have hx : ∀ k, (bsE F E).repr ((bsE F E).equivFun.symm (-y)) k = -y k := by
      intro k
      rw [← (bsE F E).equivFun_apply, LinearEquiv.apply_symm_apply]
      rfl
    refine ⟨(bsE F E).equivFun.symm (-y),
      (bsA F E).equivFun (inclR (F := F) (AF F) ((bsE F E).equivFun.symm (-y)) + z), ?_, ?_⟩
    · intro k _
      rw [(bsA F E).equivFun_apply, map_add, Finsupp.add_apply, coord_inclR, hx, map_neg, neg_add_eq_sub]
      exact hy k
    · exact LinearEquiv.symm_apply_apply _ _
end PositivityTheory.SiegelWeilFormula.kfour
