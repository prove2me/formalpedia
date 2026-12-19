-- Prove2me | solution 1 for UpperTheory.V.Lit.Bor.piForm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:53:08.443482+00:00
-- url     : https://prove2.me/submissions/78b06209-3bae-4b16-8e9c-0b6b3ed75ad9

import Definitions.hex_8a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_DerivativeRightTranslateL2
import Definitions.hex_d8.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_AdmEx
import Definitions.hex_8c.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_PetEx
import Definitions.hex_40.hex_42.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_CuspSq
import Definitions.hex_bb.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_TformPos
import Definitions.hex_cf.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_SmForm
import Definitions.hex_60.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_InclFacts
import Definitions.hex_e6.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_BorelHarmonicForms_PiForm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e3.hex_c4.Thm_UpperTheory_V_Lit_Bor_admEx
import Theorems.hex_c2.hex_cb.Thm_UpperTheory_V_Lit_Bor_cuspSq
import Theorems.hex_65.hex_75.Thm_UpperTheory_V_Lit_Bor_inclFacts
import Theorems.hex_be.hex_9f.Thm_UpperTheory_V_Lit_Bor_mem_tens
import Theorems.hex_c0.hex_a7.Thm_UpperTheory_V_Lit_Bor_petEx
import Theorems.hex_8a.hex_ee.Thm_UpperTheory_V_Lit_Bor_smForm
import Theorems.hex_ea.hex_c4.Thm_UpperTheory_V_Lit_Bor_tformPos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Bor
open scoped TensorProduct
namespace UpperTheory.V.Lit.Bor
theorem _root_.solution :
    UpperTheory.V.Lit.Bor.PiForm := by
  intro E _ _ _ a ha π Ξ r hone
  obtain ⟨G, hG⟩ := admEx E a Ξ
  obtain ⟨H, hH⟩ := petEx E a ha r
  obtain ⟨hinj, hcmp, -, hlie, hadj⟩ := inclFacts E a π Ξ r
  have hpos := tformPos _ Ξ.d H _ G hH.pos hG.pos
  have hmem : ∀ m, incl π Ξ m ∈ tens Ξ.d (sqSub E a r) := fun m =>
    mem_tens.2 fun i => by
      rw [hcmp]
      exact Submodule.subset_span (cuspSq E a ha π r hone _ (UpperTheory.V.Lit.Bor.cmp i m).2)
  refine ⟨((tform H G) ∘ₛₗ (incl π Ξ)).compl₂ (incl π Ξ), ⟨fun x y => ?_, fun x _ => ?_, fun x _ hx => ?_⟩,
    fun X x y => ?_⟩
  · exact hpos.herm _ _
  · exact hpos.nonneg _ (hmem x)
  · exact hinj ((hpos.definite _ (hmem x) hx).trans (map_zero _).symm)
  · show tform H G (incl π Ξ x) (incl π Ξ _) = tform H G (incl π Ξ _) (incl π Ξ y)
    rw [hlie, hadj]
    exact smForm E a Ξ r H G hH hG X _ (hmem x) _ (hmem y)
end UpperTheory.V.Lit.Bor
