-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HeckeEqv.period_map_equivariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:39:29.658392+00:00
-- url     : https://prove2.me/submissions/edc258d2-5df0-4026-ad68-c58f91e7c9cd

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_ae.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralChangeOfVariablesIntMatrixSlashStatement
import Definitions.hex_5b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PolyDegreeSlashActionMatrixMulStatement
import Definitions.hex_5f.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromIFinsetSumStatement
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTqRepresentativesRightMulPermutesCosetsStatement
import Definitions.hex_40.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeUlRepresentativesRightMulPermStatement
import Definitions.hex_60.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DiamondMatrixNormalizesGammaOneGammaZeroLevelStatement
import Definitions.hex_90.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PeriodMapEquivariant
import Theorems.hex_90.hex_1d.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_hecke_eqv
import Theorems.hex_56.hex_f1.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_tqFam_det
import Theorems.hex_a6.hex_e8.Thm_GlobalTheory_HeckeFamilyMatrices_HeckeEqv_ulFam_det
import Theorems.hex_0f.hex_10.Thm_GlobalTheory_T_diamondMatrix_normalizes_gammaOneGammaZeroLevel
import Theorems.hex_52.hex_40.Thm_GlobalTheory_T_heckeTqRepresentatives_right_mul_permutes_cosets
import Theorems.hex_d1.hex_c8.Thm_GlobalTheory_T_heckeUlRepresentatives_right_mul_perm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HeckeEqv
namespace GlobalTheory.HeckeFamilyMatrices.HeckeEqv
theorem _root_.solution : ∀ (N l k : ℕ), 5 ≤ N → l.Prime → ¬ l ∣ N → 3 ≤ k → ∀ f : ModularForm (Lev N l) (k : ℤ),
  (∀ (q : ℕ) (σ : SL(2, ℤ)), q.Prime → ¬ q ∣ N * l → IsDiam N l (q : ZMod N) σ →
    per (Lev N l) (k - 2) (TqF (k : ℤ) q σ ⇑f) - TqZ (Lev N l) (k - 2) q σ (per (Lev N l) (k - 2) ⇑f) ∈ B1 (Lev N l) (k - 2)) ∧
  per (Lev N l) (k - 2) (UlF (k : ℤ) l ⇑f) - UlZ (Lev N l) (k - 2) l (per (Lev N l) (k - 2) ⇑f) ∈ B1 (Lev N l) (k - 2) ∧
  (∀ (d : ZMod N) (σ : SL(2, ℤ)), IsDiam N l d σ →
    per (Lev N l) (k - 2) (DdF (k : ℤ) σ ⇑f) - DdZ (Lev N l) (k - 2) σ (per (Lev N l) (k - 2) ⇑f) ∈ B1 (Lev N l) (k - 2)) := by
  intro N l k hN hl hlN hk f
  refine ⟨fun q σ hq hqN hσ => ?_, ?_, fun d σ hσ => ?_⟩
  · exact hecke_eqv _ k (by omega) f (tqFam q σ) (tqFam_det q hq σ)
      (GlobalTheory.T.heckeTqRepresentatives_right_mul_permutes_cosets N l q hN hl hlN hq hqN σ hσ)
  · exact hecke_eqv _ k (by omega) f (ulFam l) (ulFam_det l hl) (GlobalTheory.T.heckeUlRepresentatives_right_mul_perm N l hN hl hlN)
  · exact hecke_eqv _ k (by omega) f (fun _ : Unit => mat σ) (fun _ => by simp [mat])
      (fun γ => ⟨Equiv.refl _, fun _ => GlobalTheory.T.diamondMatrix_normalizes_gammaOneGammaZeroLevel N l d σ hσ γ⟩)
end GlobalTheory.HeckeFamilyMatrices.HeckeEqv
