-- Prove2me | solution 1 for HeightCancellation.C4.log_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:50:11.588008+00:00
-- url     : https://prove2.me/submissions/7fb5adfd-8ef0-4c69-931b-825405618a3b

import Definitions.hex_14.hex_72.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_SingSt
import Definitions.hex_6c.hex_ae.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MinorIJConjTranspose
import Definitions.hex_fb.hex_9c.Def_Development_WeilBound_CoreStatements_JacobiBlockDeterminants_JacobiBlocks
import Theorems.hex_cd.hex_d6.Thm_HeightCancellation_C4_grN_rev
import Theorems.hex_78.hex_d0.Thm_HeightCancellation_C4_log_grN
import Theorems.hex_85.hex_47.Thm_GlobalTheory_CompanionTheory_Ar_PB_omEmb_strictMono
import Theorems.hex_03.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_PB_wEmb_strictMono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeightCancellation HeightCancellation.C4
open Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB SquareStatements.Sing
open scoped ComplexOrder
variable {p q : ℕ}
namespace HeightCancellation.C4
theorem _root_.solution {Γ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ} (hΓ : Γ.PosDef) (m : Fin (p + q)) :
    0 < mu p q Γ m ∧ Real.log (mu p q Γ m) = pot Γ (m + 1) - pot Γ m := by
  have hW : (wBlock Γ).PosDef := hΓ.submatrix (wEmb_strictMono p q).injective
  have hO : (omBlock Γ).PosDef := hΓ.submatrix (omEmb_strictMono p q).injective
  have hm := m.2
  unfold mu pot
  split_ifs with h
  · obtain ⟨a, b⟩ := log_grN hW h
    refine ⟨a, ?_⟩
    rw [b, min_eq_left (show (m : ℕ) + 1 ≤ p from h), min_eq_left h.le, show (m : ℕ) + 1 - p = 0 by omega,
      show (m : ℕ) - p = 0 by omega]
    ring
  · rw [grN_rev _ hO (k := m - p) (by omega)]
    obtain ⟨a, b⟩ := log_grN hO (k := m - p) (by omega)
    refine ⟨a, ?_⟩
    rw [b, min_eq_right (show p ≤ (m : ℕ) + 1 by omega), min_eq_right (show p ≤ (m : ℕ) by omega),
      show (m : ℕ) + 1 - p = m - p + 1 by omega]
    ring
end HeightCancellation.C4
