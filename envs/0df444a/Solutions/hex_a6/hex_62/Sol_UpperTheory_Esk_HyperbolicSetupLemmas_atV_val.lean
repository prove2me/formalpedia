-- Prove2me | solution 1 for UpperTheory.Esk.HyperbolicSetupLemmas.atV_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T19:17:21.283772+00:00
-- url     : https://prove2.me/submissions/1b57cab4-24eb-4997-9c39-2b58f6fd4b9d

import Definitions.hex_06.hex_c6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_IsHolVOf
import Definitions.hex_cc.hex_50.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HyperbolicOrbitIntegralProof
import Theorems.hex_07.hex_02.Thm_UpperTheory_Esk_HyperbolicSetupLemmas_pU_symm_val
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1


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
open GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd UpperTheory.V.Sd.Wc Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.HyperbolicSetupLemmas
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
open Classical
omit [NumberField F] [IsTotallyReal F]
namespace UpperTheory.Esk.HyperbolicSetupLemmas
theorem _root_.solution (v w : InfinitePlace F) (x : ℝˣ) :
    ((atV v x : (TR.Rinf F)ˣ) : TR.Rinf F) w = (((Pi.mulSingle v x : InfinitePlace F → ℝˣ) w : ℝˣ) : ℝ) := pU_symm_val _ w
end UpperTheory.Esk.HyperbolicSetupLemmas
