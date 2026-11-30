-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.killCompl_expS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:37:16.733002+00:00
-- url     : https://prove2.me/submissions/5d4bd395-f800-40d7-8656-f614d824989a

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_f4.hex_2f.Thm_Formalism_L2_KerInert_Jet_degree_embDomain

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
open MvPowerSeries Finset Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [Fact p.Prime] (K1 : Type) [Field K1] [Algebra (K0 p) K1]
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution {σ τ : Type} (e : σ ↪ τ) (G : MvPowerSeries τ (K0 p)) :
    killCompl e (expS p G) = expS p (killCompl e G) := by
  ext x
  rw [coeff_killCompl]
  show ∑ k ∈ range ((Finsupp.embDomain e x).degree + 1), _ = ∑ k ∈ range (x.degree + 1), _
  rw [degree_embDomain]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, coeff_killCompl]
end Formalism.L2.KerInert.Jet
