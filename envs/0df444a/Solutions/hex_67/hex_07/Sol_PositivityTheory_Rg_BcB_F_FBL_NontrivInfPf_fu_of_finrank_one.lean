-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf.fu_of_finrank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:46:23.990304+00:00
-- url     : https://prove2.me/submissions/3e2ae15f-5562-4a87-99c8-3913d825922b

import Definitions.hex_74.hex_ef.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_NontrivInf
import Definitions.hex_2f.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_HermitianConvolution_NontrivInfPf
import Theorems.hex_df.hex_6b.Thm_PositivityTheory_Rg_BcB_F_FBL_NontrivInfPf_surj_of_finrank_one
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
attribute [local instance] FractionRing.liftAlgebra
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FBL PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf
namespace PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf
theorem _root_.solution (F : Type) [Field F] [NumberField F] (h : Module.finrank ℚ F = 1) :
    Algebra.FormallyUnramified ℤ (𝓞 F) :=
  Algebra.FormallyUnramified.of_surjective (Algebra.ofId ℤ (𝓞 F)) (surj_of_finrank_one F h)
end PositivityTheory.Rg.BcB.F.FBL.NontrivInfPf
