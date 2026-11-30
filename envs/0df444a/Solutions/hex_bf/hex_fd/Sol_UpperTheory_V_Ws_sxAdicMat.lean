-- Prove2me | solution 1 for UpperTheory.V.Ws.sxAdicMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:44:37.372796+00:00
-- url     : https://prove2.me/submissions/6c38a7c4-abd7-490f-800c-4abc57004e07

import Definitions.hex_2e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicContMap
import Definitions.hex_2c.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_AdicExtensionMatrices_AdicMat
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom


section
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
private theorem lc_mat {Γ S ι : Type} [TopologicalSpace Γ] [Fintype ι] (f : Γ → Matrix ι ι S)
    (h : ∀ i j, IsLocallyConstant fun g => f g i j) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have : ∀ᶠ y in nhds x, ∀ i j, f y i j = f x i j := by
    simp only [Filter.eventually_all]
    intro i j
    exact (h i j).eventually_eq x
  exact this.mono fun y hy => Matrix.ext hy
end

set_option autoImplicit false
open IsLocalRing Polynomial UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws
namespace UpperTheory.V.Ws
theorem _root_.solution :
    ∀ {Γ R : Type} [TopologicalSpace Γ] [CommRing R] (I : Ideal R) (M : Γ → M4 R), (∀ i j, AdicCont I fun g => M g i j) → (∀ n, AdicCont I fun g => (M g).charpoly.coeff n) ∧ ∀ (U V : M4 R) i j, AdicCont I fun g => (U * M g * V) i j := by
  intro Γ R _ _ I M h
  have hl : ∀ N : ℕ, IsLocallyConstant fun g => (M g).map (Ideal.Quotient.mk (I ^ N)) :=
    fun N => lc_mat _ fun i j => h i j N
  refine ⟨fun n N => ?_, fun U V i j N => ?_⟩
  · have := (hl N).comp fun A => A.charpoly.coeff n
    convert this using 2 with g
    simp only [Function.comp, Matrix.charpoly_map, Polynomial.coeff_map]
  · have := (hl N).comp fun A =>
      (U.map (Ideal.Quotient.mk (I ^ N)) * A * V.map (Ideal.Quotient.mk (I ^ N))) i j
    convert this using 2 with g
    simp only [Function.comp, ← Matrix.map_mul, Matrix.map_apply]
end UpperTheory.V.Ws
