-- Prove2me | solution 1 for GlobalTheory.T.siegel_multiplicity_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:56:10.269387+00:00
-- url     : https://prove2.me/submissions/cbeeec91-4e25-4193-ac99-ff96e5a9da19

import Definitions.hex_20.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativityStatement
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_ef.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelMultK
import Definitions.hex_49.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelMultOfKAlt
import Definitions.hex_65.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_SiegelMultiplicityOfLaws
import Theorems.hex_39.hex_81.Thm_GlobalTheory_CompanionTheory_SiegelFrame_siegelMult_of_k


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.RgEis.SecLaw → PositivityTheory.RgEis.WallLaw → PositivityTheory.RgEis.Dict → PositivityTheory.RgEis.DictInf → PositivityTheory.RgEis.CMGood → PositivityTheory.RgEis.GrpTop → PositivityTheory.RgEis.BdetLaw → PositivityTheory.RgEis.ExtLaw → PositivityTheory.RgEis.ParLaw → PositivityTheory.RgEis.SgAll → _root_.SiegelEisensteinSeries.BRoad.SiegelMult_k := by
  first | exact @_root_.GlobalTheory.CompanionTheory.SiegelFrame.siegelMult_of_k | exact _root_.GlobalTheory.CompanionTheory.SiegelFrame.siegelMult_of_k | (intros; apply _root_.GlobalTheory.CompanionTheory.SiegelFrame.siegelMult_of_k <;> assumption)
end _root_.GlobalTheory.T
