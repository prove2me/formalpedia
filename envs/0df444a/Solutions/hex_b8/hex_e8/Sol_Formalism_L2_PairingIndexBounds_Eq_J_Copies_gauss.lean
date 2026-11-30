-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.Copies.gauss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:19:32.8223+00:00
-- url     : https://prove2.me/submissions/883e11e1-8e44-4d07-81ad-61decd78c09c

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_3a.hex_92.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemImgLatIff
import Theorems.hex_99.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Eq_J_Copies_phi
import Theorems.hex_16.hex_fb.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_J_sqrt_pow__824a1545a747
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_24.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_prod_const
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.J
open Formalism.L2.Th1.H
variable {ι : Type} [Fintype ι] {V V₁ : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V₁] [Module ℂ V₁]
variable {e : V ≃ₗ[ℂ] (ι → V₁)} {H : Sesq V} {H₁ : Sesq V₁} {α : V → ℂ} {α₁ : V₁ → ℂ}
  {Λ : AddSubgroup V} {Λ₁ : AddSubgroup V₁} {δ Ae : V ≃ₗ[ℂ] V} {δ₁ Ae₁ : V₁ ≃ₗ[ℂ] V₁}
namespace Formalism.L2.PairingIndexBounds.Eq.J
namespace Copies
theorem _root_.solution (c : Copies e H H₁ α α₁ Λ Λ₁ δ Ae δ₁ Ae₁) {S₁ : Finset V₁} (hS : ∀ x ∈ S₁, x ∈ Λ₁) :
    gaussC H α Ae (prodReps e S₁) = gaussC H₁ α₁ Ae₁ S₁ ^ Fintype.card ι := by
  unfold gaussC
  have hcard : (prodReps e S₁).card = S₁.card ^ Fintype.card ι := by
    unfold prodReps
    rw [Finset.card_image_of_injective _ e.symm.injective, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]
  have hsum : ∑ x ∈ prodReps e S₁, phiC H α Ae x = (∑ x ∈ S₁, phiC H₁ α₁ Ae₁ x) ^ Fintype.card ι := by
    unfold prodReps
    rw [Finset.sum_image (fun x _ y _ h => e.symm.injective h), ← Finset.card_univ, ← Finset.prod_const,
      Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Fintype.mem_piFinset.mp hp
    rw [c.phi ((c.lat _).2 fun i => by rw [LinearEquiv.apply_symm_apply]; exact hS _ (hp' i))]
    simp only [LinearEquiv.apply_symm_apply]
  rw [hcard, hsum, mul_pow, Nat.cast_pow, sqrt_pow' _ (Nat.cast_nonneg _), Complex.ofReal_pow, inv_pow]
end Copies
end Formalism.L2.PairingIndexBounds.Eq.J
