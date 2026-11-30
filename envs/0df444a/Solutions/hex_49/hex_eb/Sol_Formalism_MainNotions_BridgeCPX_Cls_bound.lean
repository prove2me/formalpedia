-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCPX.Cls_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:38:50.101358+00:00
-- url     : https://prove2.me/submissions/1b8b52d9-aae5-4afd-afc7-488e1f9de738

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
import Theorems.hex_a2.hex_f6.Thm_Formalism_MainNotions_BridgeCPX_Vsub_bound
import Theorems.hex_12.hex_72.Thm_Formalism_MainNotions_BridgeCPX_cj_mem
import Theorems.hex_d1.hex_57.Thm_Formalism_MainNotions_BridgeCPX_exists_UJ
import Theorems.hex_72.hex_29.Thm_Formalism_MainNotions_BridgeLemma_hs_unitary_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.BridgeLemma
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace Formalism.MainNotions.BridgeCPX
theorem _root_.solution (hP : IsCay ε Hm Pc) {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ)
    (w : H) {A C0 : ℝ} (hA : 0 ≤ A) (hC0 : 0 ≤ C0)
    (hdec : ∀ g : UJ ε, ‖⟪w, σ (umat g) w⟫_ℂ‖ ≤ C0 * Real.sqrt (hs (umat g)) ^ (-A))
    {F : Matrix (Fin n) (Fin n) ℂ → V} (hF : Cls Hm Pc hσ w F) :
    ∃ C : ℝ, ∀ g ∈ Formalism.QuantumDeterminants.UH Hm, ‖F g‖ ≤ C * Real.sqrt (hs g) ^ (-A) := by
  obtain ⟨ι, _, x', x, c, hx', hx, hF⟩ := hF
  choose C hC0' hC using fun i => Vsub_bound hσ w hA hC0 hdec (hx i) (hx' i)
  refine ⟨∑ i, C i * ‖c i‖, fun g hg => ?_⟩
  obtain ⟨γ, hγ⟩ := exists_UJ (cj_mem hP hg)
  have hhs : hs (umat γ) = hs g := by rw [hγ]; exact hs_unitary_conj Pc g hP.1
  rw [hF g hg, Finset.sum_mul]
  refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul, ← hγ]
  have := hC i γ
  rw [hhs] at this
  calc ‖⟪x' i, σ (umat γ) (x i)⟫_ℂ‖ * ‖c i‖ ≤ (C i * Real.sqrt (hs g) ^ (-A)) * ‖c i‖ :=
        mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = _ := by ring
end Formalism.MainNotions.BridgeCPX
