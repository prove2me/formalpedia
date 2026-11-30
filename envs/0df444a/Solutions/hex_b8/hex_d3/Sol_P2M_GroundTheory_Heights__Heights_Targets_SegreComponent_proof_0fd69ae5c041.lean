-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_SegreComponent_proof_0fd69ae5c041
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:08:29.51806+00:00
-- url     : https://prove2.me/submissions/964683ed-6113-4393-abf1-070f3159bcc5

import Mathlib
import Definitions.hex_dc.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsSegreComponent
import Definitions.hex_04.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartDimBound
import Definitions.hex_60.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsChartFiniteIrrel
import Definitions.hex_ea.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
universe u v w
namespace GroundTheory.Heights₂.Heights.Targets
namespace SegreComponent
theorem _root_.solution (h₁ : ChartDimBound.Statement.{u, v, w})
    (h₂ : ChartFiniteIrrel.Statement.{u, v, w}) : SegreComponent.Statement.{u, v, w} := by
  intro K _ ι _ F _ V n f hV hf
  by_contra hne
  have hirr : ∀ W ∈ (V ⊔ Ideal.span {f}).minimalPrimes, ¬ IsRelevant W :=
    fun W hW hrel => hne ⟨W, hW, hrel⟩
  obtain ⟨i, hi⟩ : ∃ i, IsChart V i :=
    ⟨fun k => (hV.1.2.2 k).choose, fun k => (hV.1.2.2 k).choose_spec⟩
  have := h₂ K ι F V f i hV.1.2.1 hf hirr
  have : IsArtinianRing (MRingOver F ι ⧸ chartIdeal V i) :=
    IsArtinianRing.of_finite F (MRingOver F ι ⧸ chartIdeal V i)
  have hA : ringKrullDim (MRingOver F ι ⧸ chartIdeal V i) ≤ ((0 : ℕ) : WithBot ℕ∞) :=
    Ring.krullDimLE_iff.mp inferInstance
  have hdim := h₁ K ι F V i hV.1 hi
  rw [hV.2] at hdim
  have h := hdim.trans (add_le_add hA le_rfl)
  rw [Nat.cast_zero, zero_add] at h
  have h' : n + 1 + Fintype.card K ≤ Fintype.card K := by exact_mod_cast h
  omega
end SegreComponent
end GroundTheory.Heights₂.Heights.Targets
