-- Prove2me | solution 1 for GlobalTheory.DetInv.proj_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:56:08.470973+00:00
-- url     : https://prove2.me/submissions/bdc2d844-99c2-42a5-889d-7367a2b0b6a9

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaProjection
import Theorems.hex_28.hex_62.Thm_GlobalTheory_DetInv_theta_map_smul_fontaine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C] (Λ : Type)
    [CommRing Λ] [Algebra ℤ_[p] Λ] (N h : ℕ) (σ : Λ →+* O) (f : RL p O Λ →+* O)
    (e : (Fin N → RL p O Λ) ≃ₗ[Ainf p O] (Fin h → Ainf p O)) :
    IsTheta σ f → ∃ π, IsProj C e f π := by
  intro hf
  let M : Matrix (Fin N) (Fin h) C := fun i j => algebraMap O C (f (e.symm (Pi.single j 1) i))
  refine ⟨Matrix.mulVecLin M, ?_⟩
  intro w
  have hw : w = ∑ j, e w j • e.symm (Pi.single j 1) := by
    apply e.injective
    rw [map_sum]
    simp only [map_smul, LinearEquiv.apply_symm_apply]
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  funext i
  conv_rhs => rw [hw]
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Finset.sum_apply, Pi.smul_apply,
    map_sum, theta_map_smul_fontaine σ f hf, map_mul]
  show (M *ᵥ _) i = _
  simp only [Matrix.mulVec, dotProduct, M]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _
end GlobalTheory.DetInv
