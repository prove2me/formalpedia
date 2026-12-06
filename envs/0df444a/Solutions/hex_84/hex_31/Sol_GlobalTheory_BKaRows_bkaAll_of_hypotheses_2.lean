-- Prove2me | solution 2 for GlobalTheory.BKaRows.bkaAll_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:17:19.541144+00:00
-- url     : https://prove2.me/submissions/edfeda0f-8f3e-4e6a-875a-e8e66163b181

import Mathlib
import Definitions.hex_7b.hex_75.Def_Formalism_AdmissibleDesigns_RestrictedSevenEightOfFull
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_24.hex_56.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BlochKatoAnnihilatorAboveL
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_aa.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllPrimesOfBlochKato
import Definitions.hex_d9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntegersFiniteExtGoodCoefficientRingStatement
import Definitions.hex_67.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoAnnihilatorAllOfTateDualityEulerChar
import Theorems.hex_92.hex_db.Thm_Formalism_MainNotions_N_bloch_kato_annihilator_above_l
import Theorems.hex_c2.hex_e1.Thm_GlobalTheory_BlochKatoLocalOfHyp_blochKatoLocal_allPrimes_of_blochKato
import Theorems.hex_32.hex_22.Thm_GlobalTheory_T_padicIntegers_finiteExt_goodCoefficientRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory GlobalTheory.BKaRows
namespace GlobalTheory.BKaRows
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK →
    Formalism.GaloisCohomology.LocalEulerCharK → ∀ D : D7, Formalism.MainNotions.N.K.Rows.BKaAll D := by
  intro hBK hTD hEC D i
  exact bloch_kato_annihilator_above_l D i (GlobalTheory.BlochKatoLocalOfHyp.blochKatoLocal_allPrimes_of_blochKato hBK hTD hEC D) GlobalTheory.T.padicIntegers_finiteExt_goodCoefficientRing
end GlobalTheory.BKaRows
