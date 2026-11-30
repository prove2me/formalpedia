-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.fc_coeff_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:41:00.173896+00:00
-- url     : https://prove2.me/submissions/f5ba6ae5-3954-4a52-a759-251b2fecf100

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_ce.hex_3c.Thm_Formalism_L2_KerInert_Jet_fc_add_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.Jet
open MvPowerSeries Finset
variable {K : Type*} [Field K] {σ : Type*}
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution [DecidableEq σ] (f : MvPowerSeries σ K) (n : σ →₀ ℕ) (i : σ) :
    fc n * coeff n (pderiv K i f) = fc (n + Finsupp.single i 1) * coeff (n + Finsupp.single i 1) f := by
  rw [MvPowerSeries.coeff_pderiv, fc_add_single]
  ring
end Formalism.L2.KerInert.Jet
