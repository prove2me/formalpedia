-- Prove2me | solution 2 for GlobalTheory.PsCo.PcEF.maxCompactPolynomial_blockTimesConjDetPower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:27:47.645917+00:00
-- url     : https://prove2.me/submissions/c24fbc22-e1d1-4c56-89ad-658c22aea0ba

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
import Theorems.hex_af.hex_ae.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev blockAlg detbP)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF
namespace GlobalTheory.PsCo.PcEF
theorem _root_.solution : BlockForm := by
  intro n ε P
  exact BlockEvaluationOffDiagonal.good ε P
end GlobalTheory.PsCo.PcEF
