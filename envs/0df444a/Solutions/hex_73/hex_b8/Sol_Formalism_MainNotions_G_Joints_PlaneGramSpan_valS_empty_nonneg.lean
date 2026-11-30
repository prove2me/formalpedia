-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.PlaneGramSpan.valS_empty_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:22:05.704333+00:00
-- url     : https://prove2.me/submissions/8abec14f-c36c-43bb-9d6b-576a71f82f9e

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_89.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardFilterValLt
import Definitions.hex_5f.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpanG
import Theorems.hex_f5.hex_8b.Thm_Formalism_MainNotions_G_Joints_PlaneGramSpan_twistSub_empty
import Theorems.hex_25.hex_36.Thm_Formalism_MainNotions_G_Joints_LGe_C
import Theorems.hex_e8.hex_14.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_twistSub_empty
import Theorems.hex_f2.hex_00.Thm_Formalism_MainNotions_G_Joints_le_valuation_iff_twist_order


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
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.PlaneGramSpan
open Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints.PlaneGramSpan
theorem _root_.solution {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι)
    (F : MvPolynomial (ι × Fin n) R) : ((0 : ℤ) : WithTop ℤ) ≤ valS LL (∅ : Set ι) F := by
  rw [le_valuation_iff_twist_order]
  intro m
  rw [twistSub_empty, coeff_map]
  exact LGe_C _
end Formalism.MainNotions.G.Joints.PlaneGramSpan
