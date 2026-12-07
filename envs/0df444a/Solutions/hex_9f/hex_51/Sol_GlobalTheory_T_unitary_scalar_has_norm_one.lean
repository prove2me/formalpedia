-- Prove2me | solution 1 for GlobalTheory.T.unitary_scalar_has_norm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:25:35.101807+00:00
-- url     : https://prove2.me/submissions/8cc21246-adfe-409d-971b-1b99347d64e3

import Mathlib
import Definitions.hex_d4.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryScalarHasNormOne
import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
import Definitions.hex_eb.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryScalarHasNormOneStatement
import Theorems.hex_6b.hex_d2.Thm_GlobalTheory_CompanionTheory_SW_RankOneSiegelWeil_isNm_ue_one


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (J : Matrix (Fin 1) (Fin 1) E), IsHermND σ J → ∀ h : HA (AF F) σ J, IsNm σ (ue (AF F) σ J h) 1 := by
  first | exact @GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.isNm_ue_one | exact GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.isNm_ue_one | (intros; apply GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.isNm_ue_one <;> assumption)
end _root_.GlobalTheory.T
