-- Prove2me | solution 1 for GlobalTheory.TorusExt.exists_nsmul_eq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:55:53.990157+00:00
-- url     : https://prove2.me/submissions/7fb848fe-3664-41e1-b7b9-a24a56fef8db

import Mathlib
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_4a.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_SectionDivision
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Theorems.hex_1d.hex_bb.Thm_GlobalTheory_TorusExt_exists_pow_eq_hom
import Theorems.hex_34.hex_e5.Thm_GlobalTheory_TorusExt_torusPt_b
import Theorems.hex_ee.hex_cd.Thm_GlobalTheory_TorusExt_exists_torusPt_eq
import Theorems.hex_16.hex_b8.Thm_GlobalTheory_TorusExt_exists_lift
import Theorems.hex_f1.hex_32.Thm_GlobalTheory_TorusExt_neg_b
import Theorems.hex_d7.hex_d2.Thm_GlobalTheory_TorusExt_nsmul_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorusExt
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup
variable [IsAlgClosed F] {n : ℕ}
namespace GlobalTheory.TorusExt
theorem _root_.solution (hn : n ≠ 0) (h : GtPtF D F) {b : TF (R := R) F ⟶ D.P.A} (hb : b ^ n = h.b) :
    ∃ g : GtPtF D F, g.b = b ∧ n • g = h := by
  obtain ⟨g₁, rfl⟩ := exists_lift b
  obtain ⟨t, ht⟩ := exists_torusPt_eq (g := h + -(n • g₁)) (by rw [add_b, neg_b, nsmul_b, hb, mul_inv_cancel])
  obtain ⟨s, rfl⟩ := exists_pow_eq_hom hn t
  refine ⟨g₁ + torusPt D F (Additive.ofMul s), by rw [add_b, torusPt_b, _root_.mul_one], ?_⟩
  rw [nsmul_add, ← map_nsmul, ← ofMul_pow, ← ht]
  abel
end GlobalTheory.TorusExt
