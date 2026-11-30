-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.SizeBoundsAlt.gp_Cf_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:48:58.956129+00:00
-- url     : https://prove2.me/submissions/758f77f5-dd1b-43ab-9eb9-d42697da4451

import Mathlib
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_b5.hex_8b.Def_Formalism_FilteredPoleLength_LocalDescentLevels_InvFromBlocksApplyZero
import Definitions.hex_b9.hex_08.Def_Formalism_PeriodIntegrals_Transference
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_1f.hex_5c.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxBase
import Definitions.hex_51.hex_a1.Def_Formalism_LogFactorialIndices_SignedSubspaceIndex_IdxDet
import Definitions.hex_cc.hex_69.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PairedCharacterCondition
import Definitions.hex_be.hex_9d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LogSupSumLeOfNonvanishingDetLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.SizeBoundsAlt
variable {R : Type} [CommRing R] {ι : Type} {W : Type} {G : W → Type} [∀ w, AddCommGroup (G w)]
  (inc : ∀ w, G w →+ R) (Pr : ∀ w, G w → Prop)
variable {inc Pr}
namespace Formalism.MainNotions.Gaps.SizeBoundsAlt
theorem _root_.solution (padd : ∀ w x y, Pr w x → Pr w y → Pr w (x + y)) {w : W} {p q : MvPolynomial ι R}
    (hp : Cf inc Pr w p) (hq : Cf inc Pr w q) : Cf inc Pr w (p + q) := by
  obtain ⟨c, c1, c2⟩ := hp
  obtain ⟨c', c1', c2'⟩ := hq
  exact ⟨c + c', fun β => by rw [Finsupp.add_apply, map_add, c1, c1', MvPolynomial.coeff_add],
    fun β => by rw [Finsupp.add_apply]; exact padd _ _ _ (c2 β) (c2' β)⟩
end Formalism.MainNotions.Gaps.SizeBoundsAlt
