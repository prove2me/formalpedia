-- Prove2me | solution 1 for UpperTheory.V.Cj.trans_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T00:53:05.148816+00:00
-- url     : https://prove2.me/submissions/c9f5b5a9-3b0c-4c82-a199-dcc7b495758d

import Definitions.hex_71.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_PartHOfSs
import Definitions.hex_69.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CuspidalSupport_HasCapOneFn
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Definitions.hex_95.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_ClozelConjCOf
import Definitions.hex_e1.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_CobordismLinearRelations_ClozelConjCOfSteps
import Theorems.hex_86.hex_67.Thm_UpperTheory_V_Cj_transRep_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_15.hex_f9.Thm_UpperTheory_V_Af_Sep_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.LFun
open UpperTheory.V.Af UpperTheory.V.AlgRepEndIrreducible UpperTheory.V.Lit UpperTheory.V.Lit.Geo UpperTheory.V.Lit.Bor
open scoped TensorProduct
open UpperTheory UpperTheory.V UpperTheory.V.Cj
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Cj
theorem _root_.solution {Ξ : AlgRep E a} {q : ℕ} (α : Co Ξ q) : trans 1 α = α := by
  rw [← transRep_apply, map_one]; rfl
end UpperTheory.V.Cj
