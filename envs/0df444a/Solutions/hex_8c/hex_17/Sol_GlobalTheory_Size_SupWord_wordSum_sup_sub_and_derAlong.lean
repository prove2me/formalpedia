-- Prove2me | solution 1 for GlobalTheory.Size.SupWord.wordSum_sup_sub_and_derAlong
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:00:41.06501+00:00
-- url     : https://prove2.me/submissions/be3ca3b8-7f4e-4bb9-a500-4551fc87f533

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_36.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DRhoSumAndSobOLe
import Definitions.hex_b0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SupNormWordSumSubLeAndDerivativeCost
import Theorems.hex_94.hex_4a.Thm_GlobalTheory_OrientedHeis_theta_dRho
import Theorems.hex_82.hex_47.Thm_GlobalTheory_OrientedHeis_theta_smul
import Theorems.hex_c3.hex_75.Thm_GlobalTheory_Size_SupWord_supN_add_le
import Theorems.hex_ba.hex_43.Thm_GlobalTheory_Size_SupWord_supN_smul
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_Size_SupWord_ws_add_le
import Theorems.hex_54.hex_c8.Thm_GlobalTheory_Size_SupWord_ws_dRho_le
import Theorems.hex_12.hex_36.Thm_GlobalTheory_Size_SupWord_ws_smul
import Theorems.hex_46.hex_9b.Thm_GlobalTheory_Size_SupWord_ws_sum_le
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped ENNReal
open GlobalTheory GlobalTheory.Size GlobalTheory.Size.SupWord
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OrientedHeis
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {f f' : WO V W → ℂ}
  {p : (WO V W → ℂ) → ℝ≥0∞}
theorem solution :
    ∀ (D : D7) (V W : HSp D) (ψ : AddChar (AF D.host.F) ℂ), IsStdChar D ψ (-1) → ∀ θ : InfFam D, IsInfFam θ → (∀ (G H : WO V W → ℂ) (c : ℂ) (k : ℕ), IsThetaFunO ψ V W G → IsThetaFunO ψ V W H → GlobalTheory.Size.wordSum (GlobalTheory.Size.heisDer ψ θ) (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) k (G - c • H) ≤ GlobalTheory.Size.wordSum (GlobalTheory.Size.heisDer ψ θ) (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) k G + ‖c‖ₑ * GlobalTheory.Size.wordSum (GlobalTheory.Size.heisDer ψ θ) (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) k H) ∧ ∀ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E) (x : Matrix (Fin W.rank) (Fin r) D.host.E), ∃ c : ℝ, 0 ≤ c ∧ ∀ G : WO V W → ℂ, IsThetaFunO ψ V W G → ∀ k : ℕ, GlobalTheory.Size.wordSum (GlobalTheory.Size.heisDer ψ θ) (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) k (derAlong ψ θ V W C x G) ≤ ENNReal.ofReal c * GlobalTheory.Size.wordSum (GlobalTheory.Size.heisDer ψ θ) (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) (k + 1) G := by
  intro D V W ψ hψ θ hθ
  have ha : ∀ g g' : WO V W → ℂ, (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) (g + g') ≤
      (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) g + (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) g' := supN_add_le
  have hs : ∀ (c : ℂ) (g : WO V W → ℂ), (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) (c • g) =
      ‖c‖ₑ * (fun φ : WO V W → ℂ => ⨆ w, ‖φ w‖ₑ) g := supN_smul
  refine ⟨fun G H c k hG hH => ?_, fun r C x => ?_⟩
  · rw [sub_eq_add_neg, ← neg_smul]
    refine (ws_add_le hψ hθ ha hG (theta_smul _ hH) k).trans ?_
    rw [ws_smul hs, enorm_neg]
  · refine ⟨∑ τ, ∑ i, ∑ j, (|(dirAt V W C τ (x.map (tauE D τ)) i j).re| +
      |(dirAt V W C τ (x.map (tauE D τ)) i j).im|), by positivity, fun G hG k => ?_⟩
    unfold derAlong
    refine (ws_sum_le hψ hθ ha hs _ (fun τ _ => theta_dRho hθ hψ τ _ hG) k).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun τ _ => by positivity), Finset.sum_mul]
    exact Finset.sum_le_sum fun τ _ => ws_dRho_le hψ hθ ha hs hG τ _ k
