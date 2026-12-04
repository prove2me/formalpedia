-- Prove2me | solution 1 for GlobalTheory.BlockCrys.blockCrys_at_of_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:47:25.906028+00:00
-- url     : https://prove2.me/submissions/2a8fcb16-ba15-48da-904f-07d688fc6dab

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
import Theorems.hex_45.hex_17.Thm_GlobalTheory_BlockCrys_blockCrysAt_of_rules
import Theorems.hex_5e.hex_d9.Thm_GlobalTheory_BlockCrys_matCrysAt_iff
import Theorems.hex_28.hex_11.Thm_GlobalTheory_BlockCrys_isConstituent_of_splitsAs
import Theorems.hex_70.hex_6d.Thm_GlobalTheory_BlockCrys_subDualRules_of_fontaine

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
namespace GlobalTheory.BlockCrys
theorem _root_.solution (h : GlobalTheory.Published.FontaineBcris) (D : D7) (hG : PrimeTypeWeightPartitions.Crys_at D)
    (hS : Splitting_at D) : BlockCharactersCrystallineNonGaloisCusps.BlockCrys_at D := by
  rintro i hi ⟨π, hπ⟩ w hw
  obtain ⟨⟨a, ha⟩, hZ⟩ := hS i hi
  obtain ⟨r, ρ, hr, hρ⟩ := hZ π hπ
  have hR := subDualRules_of_fontaine h (D.nd.l i) (D.loc _) (D.locA _) ⟨D.locT _⟩
  exact blockCrysAt_of_rules D i w hw (hR.1 _ _) (hR.2 _ _) _ (isConstituent_of_splitsAs D i r ρ hρ)
    ((matCrysAt_iff D i w hw r).2 (hG i hi a ha π r hr w hw).1)
end GlobalTheory.BlockCrys
