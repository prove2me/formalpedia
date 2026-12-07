-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementFE.Unif.seminorm_le_pS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:33:15.352032+00:00
-- url     : https://prove2.me/submissions/fb06ca96-be01-4cea-8eae-dab767b5b7eb

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE GlobalTheory.CompanionTheory.GodementFE.Unif
namespace GlobalTheory.CompanionTheory.GodementFE.Unif
theorem _root_.solution {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (f : Sp) :
    SchwartzMap.seminorm ℝ i j f ≤ pS N f := by
  unfold pS
  calc SchwartzMap.seminorm ℝ i j f
      ≤ ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j f :=
        Finset.single_le_sum (f := fun j => SchwartzMap.seminorm ℝ i j f)
          (fun _ _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega))
    _ ≤ _ :=
        Finset.single_le_sum
          (f := fun i => ∑ j ∈ Finset.range (N + 1), SchwartzMap.seminorm ℝ i j f)
          (fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
          (Finset.mem_range.2 (by omega))
end GlobalTheory.CompanionTheory.GodementFE.Unif
