-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.supp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:26.222225+00:00
-- url     : https://prove2.me/submissions/1faabdd4-82d6-4af5-86cd-9165f09057cf

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Theorems.hex_4a.hex_a5.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_Pj_idem
import Theorems.hex_3a.hex_ce.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sum_Pj
import Theorems.hex_e4.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_off_comp
import Theorems.hex_03.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_Pj_idem
import Theorems.hex_12.hex_a8.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_sum_Pj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par}
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable (κ : (M.Ty P → ℂ) →ₐ[ℂ] A)
namespace Formalism.FourierDecayAlt.P.NFx4.SX
theorem _root_.solution {δ δ' : ℕ → ℤ} {X Y : A} (hX : Supp κ δ X) (hY : Supp κ δ' Y) : Supp κ (δ' + δ) (X * Y) := by
  intro ρ σ h
  have : Pj κ σ * (X * Y) * Pj κ ρ = ∑ τ, (Pj κ σ * X * Pj κ τ) * (Pj κ τ * Y * Pj κ ρ) := by
    have e : ∀ τ, (Pj κ σ * X * Pj κ τ) * (Pj κ τ * Y * Pj κ ρ) = Pj κ σ * (X * (Pj κ τ * (Y * Pj κ ρ))) := by
      intro τ; simp only [mul_assoc]; rw [← mul_assoc (Pj κ τ) (Pj κ τ), Pj_idem]
    rw [Finset.sum_congr rfl (fun τ _ => e τ), ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul, sum_Pj, one_mul]
    simp only [mul_assoc]
  rw [this]; refine Finset.sum_eq_zero fun τ _ => ?_
  by_cases h1 : Off δ' ρ τ
  · by_cases h2 : Off δ τ σ
    · exact absurd (off_comp h1 h2) h
    · rw [hX τ σ h2, zero_mul]
  · rw [hY ρ τ h1, mul_zero]
end Formalism.FourierDecayAlt.P.NFx4.SX
