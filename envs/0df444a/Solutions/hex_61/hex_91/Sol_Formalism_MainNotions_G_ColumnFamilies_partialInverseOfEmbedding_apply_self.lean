-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.partialInverseOfEmbedding_apply_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:12:50.61977+00:00
-- url     : https://prove2.me/submissions/a0aee4b7-2be0-4670-8cb7-cf4353277da2

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_af.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SubProjectorProductMemStrict
import Definitions.hex_85.hex_cb.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_DominantOfIsHighestWeightVectorPolynomial

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {m k : ℕ} (e : Fin m → Fin k) (he : Function.Injective e) (a : Fin m) :
    partialInverseOfEmbedding e (e a) = some a := by
  classical
  unfold partialInverseOfEmbedding
  have h : ∃ a', e a' = e a := ⟨a, rfl⟩
  rw [dif_pos h]
  exact congrArg some (he (Classical.choose_spec h))
end Formalism.MainNotions.G.ColumnFamilies
