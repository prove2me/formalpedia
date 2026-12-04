-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.EmbP.atMN_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T16:20:05.044937+00:00
-- url     : https://prove2.me/submissions/f2f9fc4f-1283-4528-8d5c-b480ed5b9a2e

import Definitions.hex_00.hex_eb.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_FourierZeroN
import Definitions.hex_89.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContinuousSplitInv
import Definitions.hex_e7.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ContinuousAtMN
import Theorems.hex_43.hex_60.Thm_PositivityTheory_Rg_Sw_Glob_EmbP_psi_atMN
import Theorems.hex_af.hex_e4.Thm_PositivityTheory_Rg_Sw_Glob_EmbP_fin_atMN
import Theorems.hex_89.hex_db.Thm_Formalism_IndefR_Eqv_continuous_glueA
import Theorems.hex_e4.hex_6e.Thm_Formalism_IndefR_Eqv_continuous_splitInv
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC
import Theorems.hex_28.hex_7a.Thm_GlobalTheory_UnitarySplit_mat_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.StdUnn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.EmbP
open Formalism.IndefR.Eqv (glueA splitInv psiT psiT_glueA finPart_glueA mat_ext psiT_sigR finPart_sigR psiT_inclR
  finPart_inclR continuous_glueA continuous_splitInv thetaC eq_thetaC)
variable (D : D7) {N : ℕ}
open Classical
namespace PositivityTheory.Rg.Sw.Glob.EmbP
theorem _root_.solution (τ : D.what₂.Tau) : atMN D τ (1 : Matrix (Fin N) (Fin N) ℂ) = 1 := by
  apply mat_ext D
  · intro τ'
    rw [psi_atMN, Matrix.map_one _ (map_zero _) (map_one _)]
    split_ifs <;> rfl
  · rw [fin_atMN, Matrix.map_one _ (map_zero _) (map_one _)]
end PositivityTheory.Rg.Sw.Glob.EmbP
