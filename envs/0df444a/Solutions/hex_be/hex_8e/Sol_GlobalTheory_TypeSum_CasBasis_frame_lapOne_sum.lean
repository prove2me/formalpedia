-- Prove2me | solution 1 for GlobalTheory.TypeSum.CasBasis.frame_lapOne_sum
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:48:40.037802+00:00
-- url     : https://prove2.me/submissions/a6956f2e-1da9-45c9-8e46-a38a63472953

import Mathlib
import Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InvSqrtTwo
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WordsOnWeightedCasimirEigenvectorsBoundedFrame
import Theorems.hex_74.hex_2f.Thm_GlobalTheory_TypeSum_CasBasis_frame_dRep2_sum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
theorem solution (hσ : IsURepOn (UJset ε) σ) (hk : ∀ i, kB ε i ∈ lieSet ε) (hp : ∀ b, pB ε b ∈ lieSet ε)
    {q : ℕ} (c : Fin q → ℂ) {x : Fin q → H} (hx : ∀ i, Sm ε σ (x i)) :
    lapOne ε σ (∑ i, c i • x i) = ∑ i, c i • lapOne ε σ (x i) := by
  simp only [lapOne, onePlusCas, frame_dRep2_sum hσ (hk _) c hx, frame_dRep2_sum hσ (hp _) c hx,
    smul_sub, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (γ := Fin q), Finset.sum_comm (γ := Fin q)]
