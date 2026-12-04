-- Prove2me | solution 1 for GlobalTheory.TwExportSup.twistTheorem_allPowers_of_selmer_supLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T17:43:32.21431+00:00
-- url     : https://prove2.me/submissions/e48e0f73-d30a-4167-9594-3ceff479b5e2

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedSelmerLengthsEqDeterminantValuation
import Definitions.hex_86.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTwistedSelmerAuxprimesOfMatrixAndBounds
import Definitions.hex_dc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleIndexBoundAllPowersOfConditions
import Definitions.hex_31.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExportAllOfSixInputs
import Definitions.hex_1b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralIdempotentOfCommStatement
import Definitions.hex_9d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmIntOfSupLawsStatement
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmT3OfHeckeSemisimpleStatement
import Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistTheoremAllPowersOfSelmerSupLattice
import Theorems.hex_5d.hex_65.Thm_GlobalTheory_TwExportSup_heckeLaws_of_range
import Theorems.hex_c9.hex_be.Thm_GlobalTheory_SelDetLength_twisted_selmer_lengths_eq_determinant_valuation
import Theorems.hex_62.hex_de.Thm_GlobalTheory_T_admALG_of_commG_var
import Theorems.hex_d9.hex_40.Thm_GlobalTheory_T_admInt_of_sup_laws
import Theorems.hex_7a.hex_ab.Thm_GlobalTheory_T_admT3_of_hecke_semisimple
import Theorems.hex_8d.hex_51.Thm_GlobalTheory_TwSys_galois_twisted_selmer_auxprimes_of_matrix_and_bounds
import Theorems.hex_94.hex_78.Thm_GlobalTheory_TwistChoiceAll_admissibleIndexBoundAllPowers_of_conditions
import Theorems.hex_18.hex_9c.Thm_GlobalTheory_TwistDet_propABCD_of_rel
import Theorems.hex_ab.hex_51.Thm_GlobalTheory_exportAll_of_six_inputs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.TwExportSup
namespace GlobalTheory.TwExportSup
theorem _root_.solution :
    ∀ (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ), ThmS (BlochKatoReduction.bk0 D) → ResidualBoundOddPrimes (BlochKatoReduction.bk0 D) → ThmC (BlochKatoReduction.bk0 D) →
      BlochKatoReduction.Gen.AdmACD (BlochKatoReduction.bk0 D) N0 → DelUTie D.nexp → ThURel D.nexp → HkComm D → OffRange D → AllGood D.nexp →
      BlochKatoReduction.Gen.adm8 D.ntw D.nexp → SupG D → SupFull D → SupHk D → UnivSup D E → TypeKept E → CommG D →
      IntegralHeckeForms.admT4 D.nexp E → IntegralHeckeForms.TwistedSeriesSpecialisation D.nexp → D.nexp.sig_all → HkSS D →
      ∀ i, D.ntw.NonzeroIndexPlace i → goodTwistExistsAllCoprimePowers D.nexp (BlochKatoReduction.bk0 D) E N0 i := by
  intro D E N0 hS h103 hC hACD hTie hRel hHC hOff hGood h8 hG hFull hHk hU hT hComm hT4 hL3 hSig hSS
  have hX : GaloisSideTwistedSelmerAuxiliaryPrimes (BlochKatoReduction.bk0 D) :=
    GlobalTheory.TwSys.galois_twisted_selmer_auxprimes_of_matrix_and_bounds D D.nd D.ntw (BlochKatoReduction.bk0 D) hS
      (GlobalTheory.SelDetLength.twisted_selmer_lengths_eq_determinant_valuation D D.nd D.ntw (BlochKatoReduction.bk0 D)) h103 hC
  have hP : PropABCD D.nexp :=
    GlobalTheory.TwistDet.propABCD_of_rel D D.nd D.ntw D.nexp hRel (heckeLaws_of_range D hHC hOff) hGood h8
  have hAB : admissibleIndexBoundAllPowers D.nexp (BlochKatoReduction.bk0 D) N0 :=
    GlobalTheory.TwistChoiceAll.admissibleIndexBoundAllPowers_of_conditions D D.nd D.ntw (BlochKatoReduction.bk0 D) N0 hTie hP hX hACD
  have hInt : IntegralHeckeForms.IsotypicPartsInternalDirectSum D.nexp E := GlobalTheory.T.admInt_of_sup_laws D E hG hFull hHk hU hT hComm
  have hAlg : IntegralHeckeForms.GroupAlgebraIntegrality D.nexp := GlobalTheory.T.admALG_of_commG_var D hComm
  exact GlobalTheory.exportAll_of_six_inputs D E N0 hAB hInt hAlg hT4 hL3 (GlobalTheory.T.admT3_of_hecke_semisimple D E hInt hAlg hSig hSS)
end GlobalTheory.TwExportSup
