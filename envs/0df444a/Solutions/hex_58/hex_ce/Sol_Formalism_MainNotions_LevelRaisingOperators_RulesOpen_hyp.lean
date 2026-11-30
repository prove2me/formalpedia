-- Prove2me | solution 1 for Formalism.MainNotions.LevelRaisingOperators.RulesOpen.hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:41:16.230132+00:00
-- url     : https://prove2.me/submissions/f78a2613-0024-4296-84dd-7530d1ec0ecc

import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_06.hex_f8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChoiceOfModulusAndDiscriminant
import Definitions.hex_96.hex_d1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialRules
import Definitions.hex_ce.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LevelRaisingOperators
import Theorems.hex_ad.hex_ff.Thm_Formalism_MainNotions_LevelRaisingOperators_isOpen_BDom
import Theorems.hex_53.hex_e9.Thm_Formalism_MainNotions_LevelRaisingOperators_Img_smooth
import Theorems.hex_7b.hex_c5.Thm_Formalism_MainNotions_LevelRaisingOperators_pullZ_c
import Theorems.hex_30.hex_e5.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sub
import Theorems.hex_1b.hex_86.Thm_Formalism_QuantumDeterminants_WirtingerDerivatives_diff_of_reg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff Topology
open Filter
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LevelRaisingOperators
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.WirtingerDerivatives Formalism.MainNotions.S.LevR Formalism.MainNotions.S.TopsChoicePartA
namespace Formalism.MainNotions.LevelRaisingOperators
namespace RulesOpen
theorem _root_.solution {Lt : Lev} {h : (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom}
    {SS : Fin Lt.k0 → (Fin 1 → ℂ) → Lt.Hom →L[ℂ] Lt.Hom} (K : RulesOpen Lt h SS) (hS : Lt.Std)
    (u u' : Fin (Lt.k0 + 1) → ℝ) (I : Set ℝ) (hr : Lt.r + 0 = Lt.r)
    (R : ℂ → Matrix (Fin 2) (Fin 2) (Lt.down Lt.r 0 hr).POp) :
    RulesHyp (ctx0 Lt u u' I hr R) (pullZ h) (fun l => pullZ (SS l)) where
  isOpen := isOpen_BDom _ _ _ _
  sub := fun _ hx => hx.1
  pos := fun _ hx => hx.2
  cls_sm := fun φ hφ => Img_smooth Lt hS φ hφ
  h_sm := K.h_sm
  hs_sm := K.hs_sm
  h_c := fun x hx a v => pullZ_c h (diff_of_reg (cda (isOpen_BDom _ _ _ _) K.h_sm hx)) a v
  hs_c := fun x hx a v => pullZ_c _ (diff_of_reg (cda (isOpen_BDom _ _ _ _) K.hs_sm hx)) a v
  SS_sm := K.SS_sm
  SSs_sm := K.SSs_sm
  SS_c := fun l x hx a v => pullZ_c _ (diff_of_reg (cda (isOpen_BDom _ _ _ _) (K.SS_sm l) hx)) a v
  SSs_c := fun l x hx a v => pullZ_c _ (diff_of_reg (cda (isOpen_BDom _ _ _ _) (K.SSs_sm l) hx)) a v
  nab_SS := K.nab_SS
  nabs_SS := K.nabs_SS
  nab_SSs := K.nab_SSs
  nabs_SSs := K.nabs_SSs
end RulesOpen
end Formalism.MainNotions.LevelRaisingOperators
