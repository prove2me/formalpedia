-- Prove2me | solution 1 for GroundTheory.Global.reducePoint_vcEquivK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T19:07:19.976774+00:00
-- url     : https://prove2.me/submissions/07efffc7-a82d-432c-8543-b5c5a83d47c7

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d4.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_FrobeniusAtPrimes
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_b0.hex_d8.Def_GroundTheory_GlobalFields_ComplexMultiplication_MainTheoremReduction
import Theorems.hex_4a.hex_22.Thm_GroundTheory_Global_vcX_notMem_range
import Theorems.hex_8b.hex_62.Thm_GroundTheory_Arith_Abelian_vcEquivK_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing WeierstrassCurve GroundTheory.Arith.Abelian
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  (C : VariableChange 𝒪) [W.IsElliptic] [DecidableEq K]
namespace GroundTheory.Global
theorem _root_.solution (P : (curveK K W).Point) :
    reducePoint K (C • W) (vcEquivK K W C P) =
      vcPoint (C.map (residue 𝒪)) (map_vc_eq_residue W C) (reducePoint K W P) := by
  rcases point_cases K W P with rfl | ⟨X, Y, h, rfl, hX⟩ | ⟨x, y, h, rfl⟩
  · rw [vcEquivK_zero, reducePoint_zero, reducePoint_zero]
    rfl
  · rw [vcEquivK_some K W C h (nonsingular_K_vc K W C h),
      reducePoint_some_notMem K (C • W) _ (vcX_notMem_range K C hX), reducePoint_some_notMem K W h hX]
    rfl
  · have n₁ := nonsingular_residue_of_isElliptic K W h.1
    have hx : vcX (C.map (algebraMap 𝒪 K)) (algebraMap 𝒪 K x) = algebraMap 𝒪 K (vcX C x) :=
      (map_vcX C (algebraMap 𝒪 K) x).symm
    have hy : vcY (C.map (algebraMap 𝒪 K)) (algebraMap 𝒪 K x) (algebraMap 𝒪 K y) =
        algebraMap 𝒪 K (vcY C x y) :=
      (map_vcY C (algebraMap 𝒪 K) x y).symm
    have h₂ : (curveK K (C • W)).Nonsingular (algebraMap 𝒪 K (vcX C x))
        (algebraMap 𝒪 K (vcY C x y)) := by
      have := nonsingular_K_vc K W C h
      rwa [hx, hy] at this
    have n₂ := nonsingular_residue_of_isElliptic K (C • W) h₂.1
    have e : vcEquivK K W C (.some _ _ h) = .some _ _ h₂ := by
      rw [vcEquivK_some K W C h (nonsingular_K_vc K W C h), Affine.Point.some.injEq]
      exact ⟨hx, hy⟩
    rw [e, reducePoint_some_integral K (C • W) h₂ n₂, reducePoint_some_integral K W h n₁, vcPoint_some,
      Affine.Point.some.injEq]
    exact ⟨map_vcX C (residue 𝒪) x, map_vcY C (residue 𝒪) x y⟩
end GroundTheory.Global
