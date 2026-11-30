-- Prove2me | solution 1 for Formalism.L2.Th1.D.kernel_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:11:14.388738+00:00
-- url     : https://prove2.me/submissions/2d756073-7e34-4a85-b27a-8df966b5bb89

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_cf.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_OneLetterGaussFinal
import Definitions.hex_df.hex_f1.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_OneLetterGaussFinalOf
import Theorems.hex_94.hex_33.Thm_Formalism_L2_Th1_D_FAux_exists_pi
import Theorems.hex_64.hex_0d.Thm_Formalism_L2_Th1_D_FAux_exists_root2
import Theorems.hex_85.hex_1c.Thm_Formalism_L2_Th1_D_FAux_ffs
import Theorems.hex_ed.hex_6e.Thm_Formalism_L2_Th1_D_FAux_norm_coe
import Theorems.hex_94.hex_1f.Thm_Formalism_L2_Th1_D_first_level_on_curve
import Theorems.hex_82.hex_d0.Thm_Formalism_L2_Th1_D_kernelOfF
import Theorems.hex_1e.hex_2e.Thm_Formalism_L2_Th1_D_kurComplete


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
open Finset
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
namespace Formalism.L2.Th1.D
theorem _root_.solution : KernelAll := by
  intro l _ _ g2 g3 ε hg2 hg3 hε hth σ hσ F hF s2 hN ν r0 r1 _ om oms
  obtain ⟨a1, a2, -⟩ := FAux.ffs l first_level_on_curve g2 g3 ε hg2 hg3 hε hth σ hσ F hF s2 hN
  have : CompleteSpace (MaximalUnramifiedExtension l) := kurComplete l
  exact kernelOfF l (MaximalUnramifiedExtension l) σ hσ (FAux.exists_root2 l) F hF _ a1 a2 ℂ_[l] (MaximalUnramifiedExtension l).subtype ν r0 r1
    (FAux.norm_coe l) (FAux.exists_pi l) om oms
end Formalism.L2.Th1.D
