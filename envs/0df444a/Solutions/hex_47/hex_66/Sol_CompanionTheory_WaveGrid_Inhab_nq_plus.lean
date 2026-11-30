-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Inhab.nq_plus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:26:08.282128+00:00
-- url     : https://prove2.me/submissions/dbbbb16d-f307-4b00-a21a-259d26c21629

import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_fd.hex_42.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CfgTie
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Theorems.hex_88.hex_12.Thm_CompanionTheory_WaveGrid_Inhab_ok_plus
import Theorems.hex_ac.hex_67.Thm_CompanionTheory_WaveGrid_nq_text_moved


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.WaveGrid CompanionTheory.WaveGrid.Inhab
open Formalism.FourierDecayAlt Finset CompanionTheory.WaveGrid GroundTheory.BlockD.FourierDecayAlt.WaveGridLiftGrid
namespace CompanionTheory.WaveGrid.Inhab
theorem _root_.solution (k r : ℕ) (T T' : ℝ) (hT : 0 < T) (hT' : 0 < T') (lam : Fin (2 * r + k + 1) → ℝ) (u : ℕ → ℝ)
    (c g b : ℝ) (h : HypLam k r lam c g b) (hu : HypType k r lam u b) (l n₀ : ℕ) (hl1 : 1 ≤ l) (hlk : l < k)
    (hposition : (2 * n₀ + 1 : ℝ) ≤ u l - u (l + 1)) (Y : Finset ℝ)
    (hY : ∀ y ∈ Y, u (l + 1) + 2 ≤ -y ∧ -y ≤ u (l + 1) + n₀ - 2) :
    NQ ⟨k, r, T, T', u, uP u l n₀⟩ (PStar lam c) Y (nqΛ ⟨k, r, T, T', u, uP u l n₀⟩ b) := by
  have hk2 : 2 ≤ k := by omega
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  refine nq_text_moved ⟨k, r, T, T', u, uP u l n₀⟩
    (ok_plus k r T T' hT hT' lam u b h.hc hu l n₀ hl1 hlk hposition) (l + 1) (by omega)
    (show l + 1 ≤ k by omega) hk2 lam c g b h hu ?_ ?_ Y ?_
  · intro i hi
    show uP u l n₀ i = u i
    simp only [uP, if_neg hi]
  · have e1 : uP u l n₀ (l + 1) = u (l + 1) + n₀ := if_pos rfl
    show |uP u l n₀ (l + 1)| ≤ b
    rw [e1]
    have hul := hu.u_le l hl1 hlk.le
    have hul1 := hu.u_le (l + 1) (by omega) (by omega)
    rw [abs_le] at hul hul1 ⊢
    constructor <;> linarith [hul.1, hul.2, hul1.1, hul1.2]
  · intro y hy
    obtain ⟨h1, h2⟩ := hY y hy
    left
    have e1 : uP u l n₀ (l + 1) = u (l + 1) + n₀ := if_pos rfl
    show u (l + 1) + 2 ≤ -y ∧ -y ≤ uP u l n₀ (l + 1) - 2
    rw [e1]
    exact ⟨h1, by linarith⟩
end CompanionTheory.WaveGrid.Inhab
