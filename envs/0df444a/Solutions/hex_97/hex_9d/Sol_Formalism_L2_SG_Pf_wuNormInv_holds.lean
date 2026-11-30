-- Prove2me | solution 1 for Formalism.L2.SG.Pf.wuNormInv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:26:49.093703+00:00
-- url     : https://prove2.me/submissions/fb90c120-7a6a-4ddf-9658-f68a4a3243b5

import Mathlib
import Definitions.hex_5f.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHCut
import Definitions.hex_3b.hex_62.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ExplicitFormulaBoundHolds
import Definitions.hex_34.hex_33.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHAlg
import Definitions.hex_d4.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_LevelSubgroupProperties
import Definitions.hex_b4.hex_02.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_ReductionTau
import Definitions.hex_4a.hex_1f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_ExistsMulMulConjTransposeEqOne
import Definitions.hex_4c.hex_85.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_TauReduction_BlockGramReduction_FreeQuotientRank
import Definitions.hex_67.hex_e8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_IUnfold
import Theorems.hex_fa.hex_48.Thm_Formalism_L2_SG_Pf_psiR_norm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped InnerProductSpace TensorProduct Classical ENNReal NNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
namespace Formalism.L2.SG.Pf
theorem _root_.solution : WuNormInv X u := by
  intro s hs x
  have h1 := (X.Wu_spec u).1 s hs x
  rw [h1, norm_smul]
  have hp : ‖psiInf X.B.I X.B.g (fun a => crdOf X.B.I X.ιE X.bas (X.eX a))
      (fun a => crdOf X.B.I X.ιE X.bas (X.fY a)) (crdOf X.B.I X.ιE X.bas (X.zu u)) s‖ = 1 := by
    unfold psiInf
    rw [norm_prod]
    exact Finset.prod_eq_one fun v _ => psiR_norm _ _ _ _ _ _
  rw [hp, one_mul]
  have hu := (X.piU_rep u).2.2.1 s hs (X.Wu u x) (X.Wu u x)
  have h2 : ‖X.piU u s (X.Wu u x)‖ ^ 2 = ‖X.Wu u x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ, hu]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
end Formalism.L2.SG.Pf
