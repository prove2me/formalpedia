-- Prove2me | solution 1 for GlobalTheory.DefiniteBCFrozen.baseChangeDefinite_of_cmDatum_recLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:56:05.38346+00:00
-- url     : https://prove2.me/submissions/7e7904df-58e9-41c0-bd7c-5b6380a6f449

import Mathlib
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
import Theorems.hex_1c.hex_15.Thm_GlobalTheory_DefiniteBCFrozen_isBC_of_isBaseChange
import Theorems.hex_10.hex_2c.Thm_GlobalTheory_DefiniteBC_baseChangeDefinite_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
open GlobalTheory GlobalTheory.DefiniteBCFrozen
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
namespace GlobalTheory.DefiniteBCFrozen
theorem _root_.solution : ∀ (D : D7) (rc : RecMap D.naut), GlobalTheory.Published.BaseChangeDefiniteUnitary →
    GlobalTheory.Published.BernsteinUnitaryProductIrreducible → DiscreteSpectrum D.host.E → RecProd rc → RecSpeh rc →
    RecSatake rc → CuspRead rc → UnitaryRead D.nbc rc → SphericalInertData.Conclusion1 D := by
  intro D rc hNT hB hMW hP hS hSat hC hU _ _ j h1 h2 _ _ π hπ
  obtain ⟨Pa, hPa⟩ := baseChangeDefinite_at D.nbc rc hNT hB hMW hP hS hSat hC hU j h1 h2 π hπ
  exact ⟨Pa, isBC_of_isBaseChange hPa⟩
end GlobalTheory.DefiniteBCFrozen
