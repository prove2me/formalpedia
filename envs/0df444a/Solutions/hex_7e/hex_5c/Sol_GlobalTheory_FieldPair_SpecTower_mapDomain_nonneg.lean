-- Prove2me | solution 1 for GlobalTheory.FieldPair.SpecTower.mapDomain_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T22:34:12.328979+00:00
-- url     : https://prove2.me/submissions/a2584d79-c3d7-425a-b055-d9f4446b0bba

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Definitions.hex_61.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryEffectiveUpEtaleTowerNormalLocalStatement
import Definitions.hex_b9.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegrallyClosedOfIsEtaleTowerOverNormalLocalStatement
import Definitions.hex_82.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientLastCoordinateEtaleTowerNormalLocaStatement
import Definitions.hex_36.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleTowerTrBasisAppendCoordinatesStatement
import Definitions.hex_36.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrPlaceDiscKaehlerWedgePermNegStatement
import Definitions.hex_30.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KltOfKltRestrictStatement
import Definitions.hex_d8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingEquivTransportsVarietyPairDataStatement
import Definitions.hex_1a.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFractionRingOfIsLocModel
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.SpecTower
namespace GlobalTheory.FieldPair.SpecTower
theorem _root_.solution {α β : Type} (v : α →₀ ℚ) (hv : ∀ a ∈ v.support, 0 ≤ v a) (f : α → β)
    (b : β) : 0 ≤ Finsupp.mapDomain f v b := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finset.sum_nonneg fun a ha => ?_
  show 0 ≤ (Finsupp.single (f a) (v a)) b
  rw [Finsupp.single_apply]
  split_ifs
  · exact hv a ha
  · exact le_rfl
end GlobalTheory.FieldPair.SpecTower
