-- Prove2me | solution 1 for UpperTheory.Esk.ImaginaryUnitActionLemmas.automorphy_factor_at_i_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T15:27:31.637807+00:00
-- url     : https://prove2.me/submissions/09f09ace-a5ca-4174-96c6-e55c281b5c68

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_c1.hex_19.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicOrbitBoundProof
import Theorems.hex_7d.hex_72.Thm_Formalism_CyclotomicNorms_residueMatrixData_det_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_57.Thm_Formalism_L2_Th1_F_PeriodAreaSignLemmas_det_eq
import Theorems.hex_91.hex_3f.Thm_Formalism_L2_Th1_F_ThreeTermRelation_det_eq
import Theorems.hex_47.hex_0b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_det_eq
import Theorems.hex_c9.hex_ca.Thm_GlobalTheory_LiftsToDetOne_det_eq
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_a4.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_UnitaryGroupOfForm_jj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped ContDiff
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ImaginaryUnitActionLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ImaginaryUnitActionLemmas
theorem _root_.solution (k : ℕ) (g : GL (Fin 2) ℝ) : j1 k g iP = jj k g.val := by
  unfold j1 jj dt
  rw [det_eq]
  rfl
end UpperTheory.Esk.ImaginaryUnitActionLemmas
