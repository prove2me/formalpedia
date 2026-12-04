-- Prove2me | solution 1 for GlobalTheory.BlockCrys.blockCrysAt_of_rules
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:24:03.272152+00:00
-- url     : https://prove2.me/submissions/d1170faf-7918-4620-9431-4e6c4bba6d6e

import Mathlib
import Definitions.hex_a1.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockCharactersCrystalline
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_bc.hex_f6.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RepresentationOverSumChar
import Definitions.hex_e9.hex_0e.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CrystallineSubrepresentation
import Definitions.hex_e1.hex_09.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_CrystallineCyclotomic
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChiCrysOfConstituent
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_ca.hex_36.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TateDualCrystalline_c05f7fbdc389ae58
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockCharactersCrystallineOfRules
import Theorems.hex_d8.hex_fa.Thm_GlobalTheory_BlockCrys_isCrys_inv
import Theorems.hex_74.hex_12.Thm_GlobalTheory_BlockCrys_locChi_inv
import Theorems.hex_45.hex_35.Thm_GlobalTheory_BlockCrys_chiRatioCrysAt
import Theorems.hex_37.hex_cc.Thm_GlobalTheory_BlockCrys_charCrysAt_of_constituent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockCrys
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke Module TensorProduct
variable (D : D7) (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E))
  (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace GlobalTheory.BlockCrys
theorem _root_.solution
    (hS : CrystallineSubrepresentation.SubCrys (Br.PD D.loc D.nbr i w hw) (Br.LL D.nbr i w hw))
    (hD : CrystallineSubrepresentation.DualCrys (Br.PD D.loc D.nbr i w hw) (Br.LL D.nbr i w hw)) {n : ℕ}
    (M : GE D.nd →* Matrix (Fin n) (Fin n) (D.nd.O i))
    (h : BlockCharactersCrystallineNonGaloisCusps.IsConstituent D i (chiU D.nd i 1) M) (hc : BlockCharactersCrystallineNonGaloisCusps.MatCrysAt D i w hw M) :
    BlockCharactersCrystallineNonGaloisCusps.BlockCrysAt D i w hw := by
  refine ⟨?_, chiRatioCrysAt D i w hw⟩
  unfold BlockCharactersCrystallineNonGaloisCusps.ChiOneInvCrysAt BlockCharactersCrystallineNonGaloisCusps.CharCrysAt
  rw [locChi_inv]
  exact isCrys_inv _ hS hD _ (charCrysAt_of_constituent D i w hw hS _ M h hc)
end GlobalTheory.BlockCrys
