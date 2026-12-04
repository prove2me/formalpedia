-- Prove2me | solution 1 for GlobalTheory.IntegralCombination.sum_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:47:21.779694+00:00
-- url     : https://prove2.me/submissions/5223ff84-d40d-466c-b6e1-9816c0e891e8

import Mathlib
import Definitions.hex_d4.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExpandsPullOne
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_46.hex_50.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdFam
import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_46.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_QuadraticAlgebraValuation
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_bf.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsAtSub
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsPivot
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIntegralBasis
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SvalEqZeroOfExpandsAt
import Theorems.hex_5c.hex_6d.Thm_GlobalTheory_IntegralCombination_exists_denom
import Theorems.hex_5c.hex_06.Thm_GlobalTheory_IntegralCombination_toF_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IntegralCombination
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FieldBaseChange GlobalTheory.PullbackValuation
variable {V : Type} [CommRing V] [IsDomain V] {F : Type} [Field F] [Algebra (FractionRing V) F]
variable {MF : Type} [AddCommGroup MF] [Module F MF] {Ix : Type} {n : ℕ}
namespace GlobalTheory.IntegralCombination
theorem _root_.solution (w : Fin n → Ix → V) (x : Fin n → MF)
    (h0 : ∀ b : Fin n → V, (∀ i, ∑ p, b p * w p i = 0) → ∑ p, toF V F (b p) • x p = 0)
    (d : Fin n → F) (hd : ∀ i, ∑ p, d p * toF V F (w p i) = 0) : ∑ p, d p • x p = 0 := by
  classical
  let B := Module.Basis.ofVectorSpace (FractionRing V) F
  let S := Finset.univ.biUnion fun p => (B.repr (d p)).support
  have e : ∀ p, d p = ∑ β ∈ S, B β * algebraMap (FractionRing V) F (B.repr (d p) β) := fun p => by
    conv_lhs => rw [← B.linearCombination_repr (d p), Finsupp.linearCombination_apply]
    rw [Finsupp.sum_of_support_subset _ (s := S) (Finset.subset_biUnion_of_mem
      (fun p => (B.repr (d p)).support) (Finset.mem_univ p)) (fun i a => a • B i)
      (fun _ _ => zero_smul _ _)]
    exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
  have z : ∀ β, ∑ p, algebraMap (FractionRing V) F (B.repr (d p) β) • x p = 0 := fun β => by
    obtain ⟨r, b, hr, hb⟩ := exists_denom fun p => B.repr (d p) β
    have h1 := h0 b fun i => by
      apply IsFractionRing.injective V (FractionRing V)
      have h2 := congrArg (fun y => B.repr y β) (hd i)
      simp only [map_sum, map_zero, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_zero, Pi.zero_apply] at h2
      rw [map_sum, map_zero, ← mul_zero (algebraMap V (FractionRing V) r), ← h2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_mul, hb, mul_comm (d p), RingHom.comp_apply, ← Algebra.smul_def (A := F), map_smul,
        Finsupp.smul_apply, smul_eq_mul]
      ring
    refine (smul_eq_zero_iff_right (toF_ne_zero (F := F) hr)).1 ?_
    rw [Finset.smul_sum, ← h1]
    exact Finset.sum_congr rfl fun p _ => by
      rw [smul_smul, RingHom.comp_apply, RingHom.comp_apply, hb, map_mul]
  rw [Finset.sum_congr rfl fun p _ => congrArg (· • x p) (e p)]
  simp only [Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun β _ => by rw [← Finset.smul_sum, z, smul_zero]
end GlobalTheory.IntegralCombination
