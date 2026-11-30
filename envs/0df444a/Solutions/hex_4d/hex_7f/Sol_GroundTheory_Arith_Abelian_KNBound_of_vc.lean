-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.KNBound.of_vc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:33:18.415887+00:00
-- url     : https://prove2.me/submissions/222cb7fd-9eee-4c2d-b36a-17a75efd644e

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
variable (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
namespace KNBound
theorem _root_.solution (C : VariableChange 𝒪) {n : ℕ} (h : KNBound K (C • W) n) :
    KNBound K W n := by
  have e := (quotientE0VariableChangeEquiv K W C).toEquiv
  haveI := h.1
  exact ⟨Finite.of_equiv _ e.symm, by rw [Nat.card_congr e]; exact h.2⟩
end KNBound
end GroundTheory.Arith.Abelian
