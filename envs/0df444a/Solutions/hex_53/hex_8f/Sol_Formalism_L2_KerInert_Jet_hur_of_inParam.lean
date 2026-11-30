-- Prove2me | solution 1 for Formalism.L2.KerInert.Jet.hur_of_inParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:12:36.532451+00:00
-- url     : https://prove2.me/submissions/1dfba517-f842-42ce-b778-e0c8acca0661

import Mathlib
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_3b.hex_21.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementZ
import Definitions.hex_d1.hex_71.Def_Formalism_LocalToGlobal_InertKernelTheory_Adm11OfBeProp
import Definitions.hex_89.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_EnInParamKProd
import Definitions.hex_44.hex_75.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_WittTeichmullerRoot
import Definitions.hex_12.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_CoeffPowEqZeroOfCc
import Definitions.hex_88.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_DegreeLeOfMemAntidiagonal
import Definitions.hex_4c.hex_7f.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_HurwitzSubstituteTwoSeries
import Theorems.hex_4d.hex_65.Thm_Formalism_L2_KerInert_Jet_hur_of_int
import Theorems.hex_50.hex_99.Thm_Formalism_L2_KerInert_Jet_hur_X
import Theorems.hex_cd.hex_2d.Thm_Formalism_L2_KerInert_Jet_hur_subst
import Theorems.hex_8a.hex_b4.Thm_Formalism_L2_KerInert_Jet_hur_en_E
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_69.hex_a4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_inParamK
import Theorems.hex_fd.hex_b4.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_en_Ec_zero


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
variable (p : ℕ) [Fact p.Prime]
variable (K1 : Type) [Field K1] [Algebra (K0 p) K1] (R1 : Subring K1)
  (hW : ∀ x : WW p, algebraMap (K0 p) K1 (algebraMap (WW p) (K0 p) x) ∈ R1)
include hW
namespace Formalism.L2.KerInert.Jet
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {U : MvPowerSeries ι K1}
    (hU : IntR R1 (inParamK p K1 U)) : Hur R1 U := by
  have hE := hur_en_E p K1 R1 hW
  have hEc : ∀ i, Hur R1 (Formalism.MainNotions.FormalGroupSystem.Pf.en_Ec p K1 i : MvPowerSeries ι K1) := by
    intro i
    unfold Formalism.MainNotions.FormalGroupSystem.Pf.en_Ec
    rw [PowerSeries.subst_def]
    exact hur_subst R1 (fun _ => constantCoeff_X i) (fun _ => hur_X R1 i) hE
  rw [← Formalism.MainNotions.FormalGroupSystem.Pf.en_Ec_inParamK p K1 U]
  exact hur_subst R1 (Formalism.MainNotions.FormalGroupSystem.Pf.en_Ec_zero p K1) hEc (hur_of_int R1 hU)
end Formalism.L2.KerInert.Jet
