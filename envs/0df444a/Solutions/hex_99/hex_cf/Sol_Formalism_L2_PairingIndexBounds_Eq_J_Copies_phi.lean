-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.J.Copies.phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:09:46.08408+00:00
-- url     : https://prove2.me/submissions/c1ab09f2-b124-4f76-b901-e8494a21e9c1

import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_3a.hex_92.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_IntegralSquareRoots_MemImgLatIff
import Theorems.hex_df.hex_e1.Thm_Formalism_L2_PairingIndexBounds_Eq_J_symm_coord
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
theorem _root_.solution (c : Copies e H H₁ α α₁ Λ Λ₁ δ Ae δ₁ Ae₁) {x : V} (hx : x ∈ Λ) :
    phiC H α Ae x = ∏ i, phiC H₁ α₁ Ae₁ (e x i) := by
  unfold phiC
  rw [Finset.prod_mul_distrib, c.char x hx, ← Complex.exp_sum, c.form, Finset.mul_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  unfold cayC
  rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, symm_coord e Ae Ae₁ c.cay]
end Copies
end Formalism.L2.PairingIndexBounds.Eq.J
