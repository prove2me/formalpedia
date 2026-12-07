-- Prove2me | solution 1 for GlobalTheory.T.idele_module_base_change_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:21.024699+00:00
-- url     : https://prove2.me/submissions/78e08489-8758-4f8b-9576-7a86f79fee24

import Mathlib
import Definitions.hex_ee.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBaseChangeSq
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_69.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdeleModuleBaseChangeSqStatement
import Theorems.hex_74.hex_dd.Thm_GlobalTheory_CompanionTheory_SW_MdBase_ideleModule_ideleEquiv_ofF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ a : (AF F)ˣ, (IdeleGroup.ideleModule E (GroundTheory.BlockD.ThmBHecke.ideleEquiv F E (ofF a)) : ℝ) = md a ^ 2 := by
  first | exact @GlobalTheory.CompanionTheory.SW.MdBase.ideleModule_ideleEquiv_ofF | exact GlobalTheory.CompanionTheory.SW.MdBase.ideleModule_ideleEquiv_ofF | (intros; apply GlobalTheory.CompanionTheory.SW.MdBase.ideleModule_ideleEquiv_ofF <;> assumption)
end _root_.GlobalTheory.T
