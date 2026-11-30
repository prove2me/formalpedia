-- Prove2me | solution 1 for Formalism.L2.Th1.C.hyperbolic_sum_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:49:38.734738+00:00
-- url     : https://prove2.me/submissions/c79eb09e-c3e2-4ebf-9e13-328ccab521c0

import Definitions.hex_4d.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_IsotropicVanish
import Definitions.hex_b1.hex_05.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Points
import Definitions.hex_b3.hex_02.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_SecondCoeffConsistency
import Definitions.hex_f1.hex_f5.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ArithmeticFrobeniusAction
import Mathlib
import Definitions.hex_79.hex_62.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HyperbolicPlaneSplit
import Definitions.hex_e3.hex_fb.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FourFoldOrthogonalSum
import Definitions.hex_1c.hex_87.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FinsuppZmodOneEqSingle
import Definitions.hex_3e.hex_12.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BimultiplicativeDivisibleTorsion
import Definitions.hex_62.hex_ea.Def_Formalism_GL3MeanSquares_FinalB
import Definitions.hex_2b.hex_ee.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_UnitaryInverseIdentity
import Theorems.hex_91.hex_14.Thm_Formalism_L2_Th1_C_Calc_pt_toM
import Theorems.hex_c9.hex_03.Thm_Formalism_L2_Th1_C_Calc_cls_eq
import Theorems.hex_59.hex_22.Thm_Formalism_L2_Th1_C_Calc_cls_sum
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_Th1_C_Calc_cob_phi
import Theorems.hex_85.hex_8a.Thm_Formalism_L2_Th1_C_Calc_algebraMap_inj
import Theorems.hex_8b.hex_69.Thm_Formalism_L2_Th1_C_Calc_algebraMap_nm
import Theorems.hex_17.hex_bf.Thm_Formalism_L2_Th1_C_Calc_cob_add
import Theorems.hex_d2.hex_06.Thm_Formalism_L2_Th1_C_Calc_cob_adj
import Theorems.hex_ae.hex_67.Thm_Formalism_L2_Th1_C_Calc_phi_norm
import Theorems.hex_cc.hex_87.Thm_Formalism_L2_Th1_C_Calc_pt_sum_two
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_2a.hex_07.Thm_Formalism_HermitianLattices_IntegralLatticeDensity_hyperbolic_plane_split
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
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.C
open Pts Calc Formalism.HermitianLattices.IntegralLatticeDensity
namespace Formalism.L2.Th1.C
theorem _root_.solution : HyperbolicSum := by
  intro K _ _ R l linv ph hFr O _ _ τ hE hB hF1 hN hA n ι _ _ _ f f' hf hf' hff σ t t' ht ht'
  have D : Data R l linv τ := ⟨hFr.1, hFr.2.1, hE, hB⟩
  have key := hyperbolic_plane_split (saRing O) O (ptsSub D σ) (Ser τ σ ⧸ lgSub D σ)
    (phi D ph) nm algebraMap_inj algebraMap_nm (cob_add D hF1)
    (fun α a b => cob_adj D (hA α) a b) (fun α u => phi_norm D (hN α) u) n ι f f' hf hf' hff
    (fun e => toM D (t e) (ht e)) (fun e => toM D (t' e) (ht' e))
  simp only [cob_phi, pt_toM] at key
  unfold phi at key
  simp only [pt_sum_two] at key
  rw [← cls_sum, ← cls_sum, cls_eq] at key
  exact key
end Formalism.L2.Th1.C
