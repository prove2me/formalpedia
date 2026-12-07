-- Prove2me | solution 1 for GlobalTheory.DelGlob.LocalDict.isUnram_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:03.852162+00:00
-- url     : https://prove2.me/submissions/815fa50c-6b81-4086-86d3-72d66acb8d89

import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_11.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldTwoVocabulariesDictionary
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_59.hex_30.Thm_GroundTheory_LocalField_mem_unitFiltrationUnits_zero_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.DelEps GlobalTheory.DelGlob
open GroundTheory.Global (HeckeCharacter localAdelicChar)
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.DelGlob GlobalTheory.DelGlob.LocalDict
variable (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {F}
namespace GlobalTheory.DelGlob.LocalDict
theorem _root_.solution (χ : Fˣ →* ℂˣ) : GlobalTheory.SplitWeil.IsUnram χ ↔ GroundTheory.LocalField.IsUnramifiedChar χ := by
  constructor
  · intro h x hx
    exact MonoidHom.mem_ker.mpr (h x (GroundTheory.LocalField.mem_unitFiltrationUnits_zero_iff.mp hx))
  · intro h x hx
    exact MonoidHom.mem_ker.mp (h (GroundTheory.LocalField.mem_unitFiltrationUnits_zero_iff.mpr hx))
end GlobalTheory.DelGlob.LocalDict
