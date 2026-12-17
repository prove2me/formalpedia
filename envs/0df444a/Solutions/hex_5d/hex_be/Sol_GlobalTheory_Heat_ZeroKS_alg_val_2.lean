-- Prove2me | solution 2 for GlobalTheory.Heat.ZeroKS.alg_val
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:28:26.062091+00:00
-- url     : https://prove2.me/submissions/890d0f9c-7592-47b2-b1c7-4e5d3f541098

import Mathlib
import Definitions.hex_23.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResV
import Definitions.hex_23.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVectorFieldExtendingAffineDerivation
import Definitions.hex_e4.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopLePreimageNonemptyOpenOfPointValueInjectiveStatement
import Definitions.hex_b2.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantLiftAddInvariantCombination
import Definitions.hex_d1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusInvariantHeatOperatorPreservesWeight
import Definitions.hex_7a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallField
import Definitions.hex_7c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorFieldFollowsDerivationOnSmallerOpenAtFieldStatement
import Definitions.hex_d2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPowerValueChartChangeByTransitionPowStatement
import Definitions.hex_b9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransitionUnitPointValueCocycleStatement
import Definitions.hex_5e.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerRelationZeroDerivationOfShifted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.RigChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Heat GlobalTheory.Heat.ZeroKS
theorem _root_.solution {F : Type} [Field F] {n : ℕ} (δ : Fin n → Derivation ℤ F F) (lam' : Fin n → Fin n → F) (k : ℕ)
    (hk : (k : F) ≠ 0) (G S : F) (hG : G ≠ 0) (hS : S ≠ 0) (y0 x : F) :
    y0 - (k : F)⁻¹ * ∑ a, ∑ e, lam' a e * (δ a (G ^ k * S) / (G ^ k * S)) * δ e x +
      ∑ e, ((k : F)⁻¹ * ∑ a, lam' a e * δ a S * S⁻¹) * δ e x =
    y0 - ∑ a, ∑ e, lam' a e * (δ a G / G) * δ e x := by
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hd : ∀ a, δ a (G ^ (k+1) * S) / (G ^ (k+1) * S) = ((k+1:ℕ):F) * (δ a G / G) + δ a S * S⁻¹ := by
    intro a
    rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hswap : ∑ e, (((k+1:ℕ):F)⁻¹ * ∑ a, lam' a e * δ a S * S⁻¹) * δ e x =
      ∑ a, ∑ e, ((k+1:ℕ):F)⁻¹ * (lam' a e * δ a S * S⁻¹) * δ e x := by
    rw [Finset.sum_comm]; simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hswap, Finset.mul_sum]
  have key : ∀ a, ((k+1:ℕ):F)⁻¹ * ∑ e, lam' a e * (δ a (G ^ (k+1) * S) / (G ^ (k+1) * S)) * δ e x -
      ∑ e, ((k+1:ℕ):F)⁻¹ * (lam' a e * δ a S * S⁻¹) * δ e x = ∑ e, lam' a e * (δ a G / G) * δ e x := by
    intro a
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hd]; field_simp; ring
  rw [← Finset.sum_congr rfl fun a _ => key a, Finset.sum_sub_distrib]; ring
