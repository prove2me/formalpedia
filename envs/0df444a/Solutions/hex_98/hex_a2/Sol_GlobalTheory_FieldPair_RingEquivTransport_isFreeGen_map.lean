-- Prove2me | solution 1 for GlobalTheory.FieldPair.RingEquivTransport.isFreeGen_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:54:54.767111+00:00
-- url     : https://prove2.me/submissions/abe0e43c-4aaf-49c4-aaec-50f768828653

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_51.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairData
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.RingEquivTransport
variable {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
namespace GlobalTheory.FieldPair.RingEquivTransport
theorem _root_.solution {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {σ : A →+* B} (hσ : Function.Bijective σ) (F : M →ₛₗ[σ] N) (hF : Function.Bijective F)
    {ω : M} (h : IsFreeGen A ω) : IsFreeGen B (F ω) := by
  refine ⟨fun b b' hb => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := hσ.2 b
    obtain ⟨a', rfl⟩ := hσ.2 b'
    have : F (a • ω) = F (a' • ω) := by
      rw [F.map_smulₛₗ, F.map_smulₛₗ]
      exact hb
    exact congrArg σ (h.1 (hF.1 this))
  · obtain ⟨x, rfl⟩ := hF.2 y
    obtain ⟨a, rfl⟩ := h.2 x
    exact ⟨σ a, (F.map_smulₛₗ a ω).symm⟩
end GlobalTheory.FieldPair.RingEquivTransport
