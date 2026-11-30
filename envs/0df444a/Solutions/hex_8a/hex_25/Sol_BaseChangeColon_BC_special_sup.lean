-- Prove2me | solution 1 for BaseChangeColon.BC.special_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:42:41.145096+00:00
-- url     : https://prove2.me/submissions/fc7bb9a3-ba5a-4c05-bdc9-fea0a7225c8f

import Mathlib
import Definitions.hex_04.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyCN
import Definitions.hex_fa.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialQuotDim
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_96.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSupSpanMultiHomog
import Definitions.hex_5f.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PLocCyclePos
import Definitions.hex_b1.hex_f0.Def_Development_WeilBound_CoreStatements_IdealCycleValues_OfIdealCycleNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.BC
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O}
omit [Fintype K] [DecidableEq K] [∀ k, Fintype (ι k)]
namespace BaseChangeColon.BC
theorem _root_.solution (hϖ : Irreducible ϖ) (J : Ideal (MRing ι O)) :
    specialIdeal (J ⊔ Ideal.span {C ϖ}) = specialIdeal J := by
  unfold specialIdeal
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_C,
    (IsLocalRing.residue_eq_zero_iff ϖ).2 hϖ.not_isUnit, C_0, Ideal.span_singleton_zero, sup_bot_eq]
end BaseChangeColon.BC
