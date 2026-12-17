-- Prove2me | solution 1 for GlobalTheory.FlagPushProof.flagPushForward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:44:53.5181+00:00
-- url     : https://prove2.me/submissions/959765a4-b2e1-47b5-b57e-eb75d2d7f26d

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_92.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearFormEqOfWeylAntisymmetrizationEqStatement
import Definitions.hex_ad.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceIntersectionNumberAdjacentSwapNegStatement
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AntisymmChernRootsMulFibrePoint
import Definitions.hex_0f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFlagBundlePushForwardFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0b.hex_d6.Thm_GlobalTheory_GoodMetric_antisymm_chernRoots_mul_fibrePoint
import Theorems.hex_f4.hex_30.Thm_GlobalTheory_T_flagSpace_intersectionNumber_adjacent_swap_neg
import Theorems.hex_36.hex_02.Thm_GlobalTheory_T_linearForm_eq_of_weylAntisymmetrization_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
open GlobalTheory GlobalTheory.FlagPushProof
namespace GlobalTheory.FlagPushProof
theorem _root_.solution : GlobalTheory.Published.FlagPushForward := by
  intro F _ _ X Y ι _ m E E' φ f gr hf hg Q R hR
  have hswap := GlobalTheory.T.flagSpace_intersectionNumber_adjacent_swap_neg F X Y ι m E E' φ f hf gr hg
  refine GlobalTheory.T.linearForm_eq_of_weylAntisymmetrization_eq ι m (Y.interPoly gr) hswap Q (chernRoots m R * fibrePoint m) ?_
  rw [hR, antisymm_chernRoots_mul_fibrePoint]
end GlobalTheory.FlagPushProof
