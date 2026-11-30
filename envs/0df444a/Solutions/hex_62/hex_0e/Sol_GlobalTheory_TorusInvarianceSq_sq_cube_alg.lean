-- Prove2me | solution 1 for GlobalTheory.TorusInvarianceSq.sq_cube_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:24:58.499322+00:00
-- url     : https://prove2.me/submissions/9d0d1891-dba8-4d92-922b-5cc06d9f0fc7

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_c3.hex_d5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleIdentityIso
import Definitions.hex_dc.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RigidifiedIsoRespectsCubeAndSymmetry
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_5c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationPolarisationsAgreeAtLevel
import Definitions.hex_30.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GmSqPullG
import Definitions.hex_04.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SquareComparisonTorusInvariant
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory
open GlobalTheory.TorusInvarianceSq
open TorusInvariance SqLevel
namespace GlobalTheory.TorusInvarianceSq
theorem _root_.solution {V K : Type} [CommGroup V] [Fintype K] (ε : K → ℤ) (W W' B a : K → V) (c c' : V)
    (hc : c ^ 2 = (∏ k, B k ^ ε k) * c' ^ 2) (h : ∀ k, a k * W' k ^ 2 = W k ^ 2 * B k) :
    ((∏ k, W k ^ ε k) * c) ^ 2 = (∏ k, a k ^ ε k) * ((∏ k, W' k ^ ε k) * c') ^ 2 := by
  have hk : ∏ k, ((W k ^ ε k) ^ 2 * B k ^ ε k) = ∏ k, (a k ^ ε k * (W' k ^ ε k) ^ 2) :=
    Finset.prod_congr rfl fun k _ => by
      have := congrArg (· ^ ε k) (h k)
      simp only [mul_zpow] at this
      have p : ∀ X : V, (X ^ ε k) ^ 2 = (X ^ 2) ^ ε k := fun X => by rw [sq, sq, mul_zpow]
      rw [p, p]
      exact this.symm
  calc ((∏ k, W k ^ ε k) * c) ^ 2 = (∏ k, (W k ^ ε k) ^ 2) * ((∏ k, B k ^ ε k) * c' ^ 2) := by
        rw [mul_pow, Finset.prod_pow, hc]
    _ = (∏ k, ((W k ^ ε k) ^ 2 * B k ^ ε k)) * c' ^ 2 := by
        rw [Finset.prod_mul_distrib, _root_.mul_assoc]
    _ = (∏ k, (a k ^ ε k * (W' k ^ ε k) ^ 2)) * c' ^ 2 := by rw [hk]
    _ = (∏ k, a k ^ ε k) * ((∏ k, W' k ^ ε k) * c') ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, _root_.mul_assoc]
end GlobalTheory.TorusInvarianceSq
