-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.jets_low_order_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:23:35.237855+00:00
-- url     : https://prove2.me/submissions/69680337-e1f7-47ed-923f-5b6283618034

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_b7.hex_37.Thm_Formalism_L2_KerInert_Jet_hur_neg
import Theorems.hex_aa.hex_4d.Thm_Formalism_L2_KerInert_Jet_hur_mul
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_bb.hex_3b.Thm_Formalism_L2_KerInert_Jet_hur_map
import Theorems.hex_d3.hex_d2.Thm_Formalism_L2_KerInert_Jet_Wr_to
import Theorems.hex_53.hex_8f.Thm_Formalism_L2_KerInert_Jet_hur_of_inParam
import Theorems.hex_49.hex_4c.Thm_Formalism_L2_KerInert_Jet_hur_expS
import Theorems.hex_5f.hex_e0.Thm_Formalism_L2_KerInert_Jet_hur_PhAt
import Theorems.hex_50.hex_0d.Thm_Formalism_L2_KerInert_Jet_hur_coordZA
import Theorems.hex_19.hex_ff.Thm_Formalism_L2_KerInert_Jet_geC_zero_of_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {p : ℕ} [Fact p.Prime]
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution : LowAtZero := by
  intro p _ X Y h v j _ U hU I n
  classical
  apply geC_zero_of_mem
  have hexp : Hur Y.Oc (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v))) := by
    obtain ⟨h1, h2⟩ := hur_PhAt Y h j v
    exact hur_map (Wr p) (algebraMap (K0 p) Y.Kc) Y.Oc (Wr_to p Y.Kc Y.Oc Y.witt_mem_integers_Cp)
      (hur_expS (hur_neg _ h1) (by rw [map_neg, h2, neg_zero]))
  have hUh : Hur Y.Oc U := hur_of_inParam p Y.Kc Y.Oc Y.witt_mem_integers_Cp hU
  have hF : Hur Y.Oc (X.ThZA Y.Kc j
      (MvPowerSeries.map (algebraMap (K0 p) Y.Kc) (expS p (-Y.PhAt j v)) * U)) := by
    unfold Sys.ThZA
    exact hur_subst Y.Oc (fun e => (hur_coordZA Y j e).2) (fun e => (hur_coordZA Y j e).1)
      (hur_mul _ hexp hUh)
  unfold applyD
  rw [MvPolynomial.coeff_sum]
  refine Y.Oc.sum_mem fun m _ => ?_
  rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_map, smul_eq_mul]
  refine Y.Oc.mul_mem (hF m) ?_
  rw [eq_intCast]
  exact intCast_mem _ _
end Formalism.L2.KerInert.Jet
