-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormChainLemmas.nGChain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:23.567943+00:00
-- url     : https://prove2.me/submissions/94e7a2fb-7ae8-4712-a4fa-6f722b301b09

import Definitions.hex_4b.hex_5e.Def_Formalism_HermitianCurvature_StatementPN
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_55.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SecondDerivativeHolds
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_ae.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormChainLemmas
import Theorems.hex_22.hex_d6.Thm_Formalism_FourierDecayAlt_P_NormChainLemmas_exactCores
import Theorems.hex_17.hex_35.Thm_Formalism_FourierDecayAlt_Final_pn_classCS
import Theorems.hex_f6.hex_e5.Thm_Formalism_FourierDecayAlt_Final_pn_classSquaresSum
import Theorems.hex_91.hex_39.Thm_Formalism_FourierDecayAlt_Final_pn_exponentSum
import Theorems.hex_59.hex_e3.Thm_Formalism_FourierDecayAlt_Final_pn_firstBracket
import Theorems.hex_54.hex_d3.Thm_Formalism_FourierDecayAlt_Final_pn_framePassage
import Theorems.hex_e1.hex_e2.Thm_Formalism_FourierDecayAlt_Final_pn_meanAmpJoint
import Theorems.hex_e5.hex_78.Thm_Formalism_FourierDecayAlt_Final_pn_nGNumbers
import Theorems.hex_3b.hex_15.Thm_Formalism_FourierDecayAlt_Final_pn_normBound
import Theorems.hex_41.hex_9c.Thm_Formalism_FourierDecayAlt_Final_pn_normRe
import Theorems.hex_c3.hex_82.Thm_Formalism_FourierDecayAlt_Final_pn_rowFromClasses
import Theorems.hex_d4.hex_d2.Thm_Formalism_FourierDecayAlt_Final_pn_rowNGAbstract
import Theorems.hex_bb.hex_71.Thm_Formalism_FourierDecayAlt_Final_pn_secondBracket


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormChainLemmas
open Formalism.FourierDecayAlt.PN Finset NumberField
open scoped ComplexOrder ComplexConjugate
open Classical
namespace Formalism.FourierDecayAlt.P.NormChainLemmas
theorem _root_.solution : Formalism.FourierDecayAlt.PN.NGChain :=
  ⟨exactCores, Formalism.FourierDecayAlt.Final.pn_classSquaresSum, Formalism.FourierDecayAlt.Final.pn_rowFromClasses,
   Formalism.FourierDecayAlt.Final.pn_classCS, Formalism.FourierDecayAlt.Final.pn_firstBracket, Formalism.FourierDecayAlt.Final.pn_secondBracket,
   Formalism.FourierDecayAlt.Final.pn_meanAmpJoint, Formalism.FourierDecayAlt.Final.pn_rowNGAbstract, Formalism.FourierDecayAlt.Final.pn_normBound,
   Formalism.FourierDecayAlt.Final.pn_framePassage, Formalism.FourierDecayAlt.Final.pn_normRe, Formalism.FourierDecayAlt.Final.pn_exponentSum,
   Formalism.FourierDecayAlt.Final.pn_nGNumbers⟩
end Formalism.FourierDecayAlt.P.NormChainLemmas
