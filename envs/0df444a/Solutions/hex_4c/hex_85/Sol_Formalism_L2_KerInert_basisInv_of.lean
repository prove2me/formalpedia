-- Prove2me | solution 1 for Formalism.L2.KerInert.basisInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:16:32.902832+00:00
-- url     : https://prove2.me/submissions/ee77a7ce-2634-4138-9ee8-385617a911f8

import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_20.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntRing
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Theorems.hex_e5.hex_15.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_integral_mul
import Theorems.hex_6d.hex_17.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_integral_subst
import Theorems.hex_0f.hex_0c.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_atLog_change
import Theorems.hex_ca.hex_4d.Thm_Formalism_ELL_FormalGroupCubeJets_integral_mul
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_73.hex_22.Thm_Formalism_ELL_SubstitutionCoefficientCongruence_integral_mul
import Theorems.hex_3b.hex_91.Thm_Formalism_ELL_SubstitutionCoefficientCongruence_integral_subst
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_4b.hex_5e.Thm_Formalism_FG_IntegralSubstitution_integral_mul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_8f.hex_27.Thm_Formalism_InvariantFactorPaths_G7_LemOne_integral_mul
import Theorems.hex_b0.hex_93.Thm_Formalism_InvariantFactorPaths_G7_LemTwo_integral_mul
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_90.hex_e7.Thm_Formalism_LT_InvIntP_integral_mul
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
open IntegralOrthonormalChange
namespace Formalism.L2.KerInert
theorem _root_.solution (hO : OrthChange) (hU : UnitSubst) : BasisInv := by
  intro D cc δ hcc hδ p _ hp5 hin lam N N' L L' F hS
  obtain ⟨r, b, hbL, hbO, hI⟩ := hS
  intro C wq r' b' hC hW hb'L hb'O
  obtain ⟨hrr, A, hAK, hAp, hAu, hb'⟩ := hO D p Fact.out N N' L L' r r' b b' hbL hbO hb'L hb'O
  subst hrr
  obtain ⟨S, hS0, hSI, hSl, V, hV, hPV⟩ := hU D cc δ hcc hδ p hp5 hin lam C wq hC hW _ A hAK hAp hAu
  have hSs : MvPowerSeries.HasSubst S := MvPowerSeries.hasSubst_of_constantCoeff_zero hS0
  have key := atLog_change D lam (lamOf D cc δ) C wq b b' A hAK hb' S hS0 hSl F
  show IntegralMv (atLog D lam (lamOf D cc δ) C wq b' F * ePh lam (lamOf D cc δ) C wq _)
  rw [key, hPV, ← mul_assoc, ← MvPowerSeries.subst_mul hSs]
  exact integral_mul (integral_subst S hS0 hSI (hI C wq hC hW)) hV
end Formalism.L2.KerInert
