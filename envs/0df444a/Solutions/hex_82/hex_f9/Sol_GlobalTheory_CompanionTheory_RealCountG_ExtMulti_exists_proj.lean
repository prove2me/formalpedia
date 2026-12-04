-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.ExtMulti.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:31:35.236218+00:00
-- url     : https://prove2.me/submissions/3790175d-cc1c-42ae-8c66-e0d3055b0c19

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_84.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieActionStatement
import Definitions.hex_48.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightTensorDecompositionStatement
import Definitions.hex_ab.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeUnitaryActionStatement
import Definitions.hex_7b.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtending
import Theorems.hex_b6.hex_09.Thm_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_lowS_low
import Theorems.hex_d9.hex_91.Thm_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_lowS_stable
import Theorems.hex_fb.hex_39.Thm_GlobalTheory_CompanionTheory_RealCountG_ExtMulti_lowS_orth
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9c.hex_78.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_comap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.ExtMulti
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace GlobalTheory.CompanionTheory.RealCountG.ExtMulti
theorem _root_.solution [FiniteDimensional ℂ H] {D : Fin n → Fin n → Module.End ℂ H} (hD : Formalism.REAL.GlRel D)
    (hU : ∀ a b (x y : H), ⟪D a b x, y⟫_ℂ = ⟪x, D b a y⟫_ℂ) {S : Submodule ℂ H} {μ : Fin n → ℝ}
    (hS : ∀ x ∈ S, Formalism.REAL.KHighest (fun _ => true) D μ x) :
    ∃ P : H →ₗ[ℂ] H, (∀ a b w, P (D a b w) = D a b (P w)) ∧ (∀ x ∈ S, P x = x) ∧
      ∀ ν, ν ≠ μ → ∀ y, Formalism.REAL.KHighest (fun _ => true) D ν y → P y = 0 := by
  set N : Submodule ℂ H := ⨆ k, lowS D S k with hN
  have hmem : ∀ k, lowS D S k ≤ N := fun k => le_iSup (lowS D S) k
  have hstab : ∀ a b, ∀ u ∈ N, D a b u ∈ N := by
    intro a b
    suffices h : N ≤ N.comap (D a b) from fun u hu => h hu
    refine iSup_le fun k u hu => ?_
    rcases lt_or_ge b a with h | h
    · exact hmem _ (lowS_low D S k h hu)
    · exact hmem _ (lowS_stable hD hS k a b h u hu)
  refine ⟨(N.starProjection : H →ₗ[ℂ] H), ?_, ?_, ?_⟩
  · intro a b w
    change N.starProjection (D a b w) = D a b (N.starProjection w)
    refine (Submodule.eq_starProjection_of_mem_orthogonal (hstab a b _ (Submodule.starProjection_apply_mem N w)) ?_)
    rw [← map_sub]
    have hw := Submodule.sub_starProjection_mem_orthogonal (K := N) w
    rw [Submodule.mem_orthogonal] at hw ⊢
    intro u hu
    rw [← hU, hw _ (hstab b a u hu)]
  · intro x hx
    exact Submodule.starProjection_eq_self_iff.2 (hmem 0 hx)
  · intro ν hne y hy
    refine Submodule.eq_starProjection_of_mem_orthogonal N.zero_mem ?_
    rw [sub_zero, Submodule.mem_orthogonal]
    intro u hu
    suffices h : N ≤ (ℂ ∙ y)ᗮ from Submodule.mem_orthogonal_singleton_iff_inner_left.1 (h hu)
    exact iSup_le fun k u hu => Submodule.mem_orthogonal_singleton_iff_inner_left.2 (lowS_orth hU hS hne hy k u hu)
end GlobalTheory.CompanionTheory.RealCountG.ExtMulti
