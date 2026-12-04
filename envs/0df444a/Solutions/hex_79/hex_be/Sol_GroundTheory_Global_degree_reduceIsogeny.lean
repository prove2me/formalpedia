-- Prove2me | solution 1 for GroundTheory.Global.degree_reduceIsogeny
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:41:04.27049+00:00
-- url     : https://prove2.me/submissions/9f70f59b-3272-40cd-828d-ccafb6cf2b32

import Mathlib
import Definitions.hex_bb.hex_00.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogenyMap
import Definitions.hex_ad.hex_cb.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionDegree
import Theorems.hex_c7.hex_19.Thm_GroundTheory_Global_degree_reduceIsogeny_le
import Theorems.hex_76.hex_c4.Thm_GroundTheory_Arith_Abelian_Isogeny_degree_comp
import Theorems.hex_ba.hex_11.Thm_GroundTheory_Arith_Abelian_degree_mulIsogeny
import Theorems.hex_fc.hex_1f.Thm_GroundTheory_Global_degree_dualOver
import Theorems.hex_36.hex_74.Thm_GroundTheory_Global_dualOver_comp
import Theorems.hex_5f.hex_57.Thm_GroundTheory_Global_reduceIsogeny_comp
import Theorems.hex_70.hex_0f.Thm_GroundTheory_Global_reduceIsogeny_mulIsogeny


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian IntermediateField
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W W' : WeierstrassCurve 𝒪)
variable [W.IsElliptic] [W'.IsElliptic] (φ : Isogeny (W.baseChange K) (W'.baseChange K))
namespace GroundTheory.Global
theorem _root_.solution : (reduceIsogeny K W W' φ).degree = φ.degree := by
  have h1 := degree_reduceIsogeny_le K W W' φ
  have h2 := degree_reduceIsogeny_le K W' W (dualOver φ)
  rw [degree_dualOver] at h2
  have hc := reduceIsogeny_comp K W W' W (dualOver φ) φ
  rw [dualOver_comp, reduceIsogeny_mulIsogeny] at hc
  have hdeg := congrArg Isogeny.degree hc
  rw [degree_mulIsogeny, Isogeny.degree_comp, Int.natAbs_natCast] at hdeg
  have hpos := φ.degree_pos
  have hpos' := (reduceIsogeny K W W' φ).degree_pos
  apply le_antisymm h1
  by_contra hlt
  push_neg at hlt
  have : (reduceIsogeny K W' W (dualOver φ)).degree * (reduceIsogeny K W W' φ).degree <
      φ.degree ^ 2 := by
    calc (reduceIsogeny K W' W (dualOver φ)).degree * (reduceIsogeny K W W' φ).degree
        ≤ φ.degree * (reduceIsogeny K W W' φ).degree := Nat.mul_le_mul_right _ h2
      _ < φ.degree * φ.degree := Nat.mul_lt_mul_of_pos_left hlt hpos
      _ = φ.degree ^ 2 := (sq _).symm
  omega
end GroundTheory.Global
