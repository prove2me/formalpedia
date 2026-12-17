-- Prove2me | solution 2 for GlobalTheory.Heat.ZeroKS.alg_diff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T01:21:13.495866+00:00
-- url     : https://prove2.me/submissions/4669f13a-b718-4477-9cea-ef4039c8767f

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
import Theorems.hex_fe.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hsym
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
theorem _root_.solution {F : Type} [Field F] {n : ℕ} (δ : Fin n → Derivation ℤ F F) (lam' : Fin n → Fin n → F)
    (hsym : ∀ a b, lam' a b = lam' b a) (G G' H : F) (hG : G ≠ 0) (hH : H ≠ 0) (e : G * H = G') (y0 x : F) :
    (y0 - ∑ a, ∑ e, lam' a e * (δ a G / G) * δ e x) - (y0 - ∑ a, ∑ e, lam' a e * (δ a G' / G') * δ e x) =
      ∑ a, ∑ b, lam' a b * (δ b H * H⁻¹) * δ a x := by
  have hd : ∀ a, δ a G' / G' = δ a G / G + δ a H * H⁻¹ := by
    intro a; rw [← e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]; field_simp; ring
  have hR : ∑ a, ∑ b, lam' a b * (δ b H * H⁻¹) * δ a x = ∑ a, ∑ e, lam' a e * (δ a H * H⁻¹) * δ e x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym]
  simp only [hd, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hR]; ring
