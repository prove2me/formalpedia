-- Prove2me | solution 1 for GlobalTheory.AbLaw.finrank_sections_principal_polarisation_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:15:38.708218+00:00
-- url     : https://prove2.me/submissions/3c97207e-eec4-4a06-b901-9826e226b199

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_8e.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOneStatement
import Definitions.hex_55.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_OneLeFinrankSecMStatement
import Definitions.hex_9c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FinrankSectionsPrincipalPolarisationEqOne
import Theorems.hex_b0.hex_e1.Thm_GlobalTheory_T_finrank_principalPolarisation_sectionModule_le_one
import Theorems.hex_c0.hex_64.Thm_GlobalTheory_T_one_le_finrank_secM_one_of_isAlgClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.AbLaw
theorem _root_.solution :
    ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))),
      Module.finrank Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤)
        (SecM P.A P.L 1 (baseOver (Spec (CommRingCat.of K)))) = 1 :=
  fun K _ _ P => le_antisymm (GlobalTheory.T.finrank_principalPolarisation_sectionModule_le_one K P) (GlobalTheory.T.one_le_finrank_secM_one_of_isAlgClosed K P)
end GlobalTheory.AbLaw
