-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.inv_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:33:35.612486+00:00
-- url     : https://prove2.me/submissions/4abdc7f2-d1bb-4001-8330-d87eba11cc19

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CompanionTheory.CMAdele
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKG.CayleyTransformDarboux
theorem _root_.solution {t : (AE F E)ˣ} (h : (t : AE F E) - 1 ∈ atI F E) : ((t⁻¹ : (AE F E)ˣ) : AE F E) - 1 ∈ atI F E := by
  have := neg_mem (Ideal.mul_mem_left _ ((t⁻¹ : (AE F E)ˣ) : AE F E) h)
  rwa [mul_sub, Units.inv_mul, mul_one, neg_sub] at this
end PositivityTheory.ThKG.CayleyTransformDarboux
