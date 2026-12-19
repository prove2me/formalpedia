-- Prove2me | solution 1 for UpperTheory.One.M.Ud.baseChangeDefinite_of_cmDatum_recLaws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-19T02:31:14.968754+00:00
-- url     : https://prove2.me/submissions/ad4d8f2d-918d-4f40-a3cd-99632f05497f

import Definitions.hex_43.hex_49.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_UnitaryReadS
import Definitions.hex_ae.hex_43.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_BaseChangeDefiniteOfCmDatumRecLaws
import Theorems.hex_72.hex_8d.Thm_UpperTheory_One_M_Ud_bcAt
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1c.hex_15.Thm_GlobalTheory_DefiniteBCFrozen_isBC_of_isBaseChange
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_ba.hex_7b.Thm_PositivityTheory_Rg_Rs_Re_bcAt
import Theorems.hex_b5.hex_24.Thm_UpperTheory_BaseChangeIdentities_bcAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.BasicNotions Formalism.MainNotions.N GlobalTheory.DefiniteBC
open PositivityTheory.Rg.BcN UpperTheory.BaseChangeIdentities UpperTheory.Zero.LLC
open UpperTheory UpperTheory.One UpperTheory.One.M UpperTheory.One.M.Ud
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
attribute [local instance] host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions
namespace UpperTheory.One.M.Ud
theorem _root_.solution : ∀ (D : D7) (rc : RecMap D.naut), DefiniteN →
    DiscCsd D.host.E → RecProd rc → RecSpeh rc →
    RecSatake rc → CuspReadG rc → UnitaryReadS D.nbc rc → SphericalInertData.Conclusion1 D := by
  intro D rc hNT hMW hP hS hSat hC hU _ _ j h1 h2 _ _ π hπ
  obtain ⟨Pa, hPa⟩ := Ud.bcAt D.nbc rc hNT hMW hP hS hSat hC hU j h1 h2 π hπ
  exact ⟨Pa, GlobalTheory.DefiniteBCFrozen.isBC_of_isBaseChange hPa⟩
end UpperTheory.One.M.Ud
