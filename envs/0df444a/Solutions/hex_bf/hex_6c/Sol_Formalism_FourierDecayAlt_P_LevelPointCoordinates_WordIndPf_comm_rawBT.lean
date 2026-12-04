-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf.comm_rawBT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:49.875657+00:00
-- url     : https://prove2.me/submissions/0e094554-3cf0-4389-b09a-a2f11110f3f0

import Definitions.hex_89.hex_09.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordActionLetterSiteApply
import Definitions.hex_77.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_DzFamilySmooth
import Theorems.hex_d7.hex_39.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_row_family
import Theorems.hex_68.hex_3c.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_row_comm
import Theorems.hex_c8.hex_47.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_WordIndPf_row_congr
import Theorems.hex_fe.hex_f3.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {j : ℕ}
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
theorem _root_.solution {A : (Matrix (Fin j) (Fin j) ℂ → E) →ₗ[ℂ] (Matrix (Fin j) (Fin j) ℂ → E)} (hA : ParamComm A)
    {U : Set (ℂ × (Fin j → Fin j → ℂ))} (hU : IsOpen U) (hUd : U ⊆ {q | (Matrix.of q.2).det ≠ 0})
    (hU0 : U ⊆ {q | q.1 ≠ 0}) (κ : ℂ) (L : List (Wd.Letter ℂ S)) (h : Wd.Ix S → ℂ → Matrix (Fin j) (Fin j) ℂ → E)
    (hs : ∀ b, ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) => h b q.1 (Matrix.of q.2)) U) :
    (∀ e, ContDiffOn ℝ ∞ (fun q : ℂ × (Fin j → Fin j → ℂ) =>
        rawBT κ L (fun b τ => h b τ (Matrix.of q.2)) e q.1) U) ∧
      ∀ e, ∀ q ∈ U, A (fun Z => rawBT κ L (fun b τ => h b τ Z) e q.1) (Matrix.of q.2) =
        rawBT κ L (fun b τ => A (h b τ) (Matrix.of q.2)) e q.1 := by
  induction L with
  | nil => exact ⟨hs, fun _ _ _ => rfl⟩
  | cons l L ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro e
      exact row_family κ l.plus l.pt hU hU0 (Fa := fun τ Z => rawBT κ L (fun b τ => h b τ Z) _ τ)
        (Fb := fun τ Z => rawBT κ L (fun b τ => h b τ Z) _ τ) (ih1 _) (ih1 _) _
    · intro e q hq
      show A (fun Z => row κ l.plus l.pt _ _ _ q.1) (Matrix.of q.2) = row κ l.plus l.pt _ _ _ q.1
      rw [row_comm hA κ l.plus l.pt hU hUd (Fa := fun τ Z => rawBT κ L (fun b τ => h b τ Z) _ τ)
        (Fb := fun τ Z => rawBT κ L (fun b τ => h b τ Z) _ τ) (ih1 _) _ hq]
      have hV : IsOpen {τ : ℂ | (τ, q.2) ∈ U} :=
        hU.preimage (continuous_id.prodMk continuous_const)
      exact row_congr κ l.plus l.pt hV (fun τ hτ => ih2 _ (τ, q.2) hτ) (fun τ hτ => ih2 _ (τ, q.2) hτ) _ hq
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
