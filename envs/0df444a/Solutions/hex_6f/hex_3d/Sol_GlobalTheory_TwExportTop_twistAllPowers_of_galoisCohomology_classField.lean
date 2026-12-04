-- Prove2me | solution 1 for GlobalTheory.TwExportTop.twistAllPowers_of_galoisCohomology_classField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:21:18.266951+00:00
-- url     : https://prove2.me/submissions/8f7c6d32-1a5d-4e0f-ab2d-707ebcace4f3

import Mathlib
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_8d.hex_c8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsIdealsPrimeToEqSpan_24d5071d8cd4efff
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_4e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistTheoremAllPowersOfSelmerSupLattice
import Definitions.hex_ff.hex_05.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotValuationNatCastLtOne
import Definitions.hex_7d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DualityDimOfLocalTheorem
import Definitions.hex_73.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualSelmerBoundOfAuxiliaryPrimesOddStatement
import Definitions.hex_a7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BoundModTwoUniformizerAtTwoOfChebotarevStatement
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerPresentationMatrixOfGaloisCohomologyStatement
import Definitions.hex_9d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistAllPowersOfGaloisCohomologyClassField
import Theorems.hex_48.hex_49.Thm_GlobalTheory_AdmChars_exists_admissible_family
import Theorems.hex_13.hex_a7.Thm_GlobalTheory_T_boundModTwoUniformizerAtTwo_of_chebotarev
import Theorems.hex_3e.hex_f8.Thm_GlobalTheory_T_residualSelmerBound_of_auxiliaryPrimes_odd
import Theorems.hex_9f.hex_0b.Thm_GlobalTheory_T_selmerPresentationMatrix_of_galois_cohomology
import Theorems.hex_6a.hex_e8.Thm_GlobalTheory_TwExportSup_twistTheorem_allPowers_of_selmer_supLattice
import Theorems.hex_fe.hex_93.Thm_GlobalTheory_UnivChar_delUTie_of_isUnivChar
import Theorems.hex_30.hex_c6.Thm_P2M_GlobalTheory_BlochKato__duality_dim_of_localTheorem_6e977d1c3352


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LiftLeaf GlobalTheory.TwSys GlobalTheory.TwAll GlobalTheory.SupLaw Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Published
open GlobalTheory GlobalTheory.TwExportTop
namespace GlobalTheory.TwExportTop
theorem _root_.solution :
    Cheb → PoitouTateTotallyComplex → CohDimTwo → TameLocal → LocalFiniteness → LocalTateDuality → LocalEulerChar → GlobalFiniteness → GlobalEulerChar → UnramifiedOrthogonality → BlochKatoReduction.Gen.ArchimedeanSignatureMatching → GreenbergWiles → RayCharacterArtin → ∀ (D : D7) (E : IntegralHeckeForms.XD D) (N0 : D.ntw.Tw → ℕ), LocalSituation.Conclusion5 D → BlochKatoReduction.adm1 (BlochKatoReduction.bk0 D) → BlochKatoReduction.adm2 D → BlochKatoReduction.adm8 D → AllGood D.nexp → D.nexp.sig_all → BlochKatoReduction.adm9 D N0 → BlochKatoReduction.adm10 D → GlobalTheory.UnivChar.IsUnivChar D.nexp → OffRange D → ThURel D.nexp → IntegralHeckeForms.TwistedSeriesSpecialisation D.nexp → IntegralHeckeForms.admT4 D.nexp E → TypeKept E → UnivSup D E → SupG D → SupFull D → SupHk D → CommG D → HkComm D → HkSS D → ∀ i, D.ntw.NonzeroIndexPlace i → goodTwistExistsAllCoprimePowers D.nexp (BlochKatoReduction.bk0 D) E N0 i := by
  intro hCh hPT hCD hTL hLF hLT hLE hGF hGE hUO h4 hGW hRC D E N0 h5 h1 h2 h8 hGood hSig h9 h10 hUniv hOff hRel
    hL3 hT4 hT hU hG hFull hHk hComm hHC hSS
  exact GlobalTheory.TwExportSup.twistTheorem_allPowers_of_selmer_supLattice D E N0
    (GlobalTheory.T.selmerPresentationMatrix_of_galois_cohomology hCh hPT hCD hTL hLF hLT hLE hGF hGE hUO h4 D D.nd D.ntw (BlochKatoReduction.bk0 D))
    (GlobalTheory.T.residualSelmerBound_of_auxiliaryPrimes_odd hCh hPT hCD hTL hLF hLT hLE hGF hGE hUO h4 hGW D D.nd D.ntw (BlochKatoReduction.bk0 D))
    (GlobalTheory.T.boundModTwoUniformizerAtTwo_of_chebotarev hCh hPT hCD hTL hLF hLT hLE hGF hGE hUO h4 D D.nd D.ntw (BlochKatoReduction.bk0 D))
    ⟨h1, h2, (GlobalTheory.BlochKato₂.duality_dim_of_localTheorem D h5).1, h4, h9, h10⟩
    (GlobalTheory.UnivChar.delUTie_of_isUnivChar D.nexp (GlobalTheory.AdmChars.exists_admissible_family D.ntw hRC) hUniv)
    hRel hHC hOff hGood h8 hG hFull hHk hU hT hComm hT4 hL3 hSig hSS
end GlobalTheory.TwExportTop
