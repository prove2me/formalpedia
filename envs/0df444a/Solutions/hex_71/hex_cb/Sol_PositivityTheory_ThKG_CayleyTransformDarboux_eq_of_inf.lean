-- Prove2me | solution 1 for PositivityTheory.ThKG.CayleyTransformDarboux.eq_of_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T03:07:56.08698+00:00
-- url     : https://prove2.me/submissions/ed1d42eb-b4ad-456d-9679-f809c7c7e97a

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_54.hex_31.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ExistsTorus
import Theorems.hex_17.hex_a1.Thm_GlobalTheory_CompanionTheory_CMAdele_eq_zero_of_piInf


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
theorem _root_.solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {a b : AE F E} (hab : a - b ∈ atI F E)
    (e : ∀ w, piInf (τ w) a = piInf (τ w) b) : a = b :=
  sub_eq_zero.1 (eq_zero_of_piInf σ h τ _ hab fun w => by rw [map_sub, e, sub_self])
end PositivityTheory.ThKG.CayleyTransformDarboux
