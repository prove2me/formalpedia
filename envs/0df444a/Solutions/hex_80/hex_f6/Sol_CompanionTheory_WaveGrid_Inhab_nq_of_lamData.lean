-- Prove2me | solution 1 for CompanionTheory.WaveGrid.Inhab.nq_of_lamData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T07:08:36.264076+00:00
-- url     : https://prove2.me/submissions/859a7066-cf20-4024-96fc-6d2725da999d

import Definitions.hex_7f.hex_93.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_PStarTie
import Definitions.hex_fd.hex_42.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_CfgTie
import Definitions.hex_d8.hex_5b.Def_CompanionTheory_AutomorphicTheory_BesselWaveGrids_NqOfLamData
import Theorems.hex_0e.hex_c7.Thm_CompanionTheory_WaveGrid_Pst_lamN
import Theorems.hex_78.hex_e5.Thm_CompanionTheory_WaveGrid_nq_onCut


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
theorem _root_.solution (P : M.Par) (hOK : P.OK) (l : ℕ) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (hk : 2 ≤ P.k) (lam : ℕ → ℝ)
    (c g b : ℝ) (hL : LamData P lam c g b) (Y : Finset ℝ) (hY : ∀ y ∈ Y, I.OnCut P.u P.u' l y) :
    NQ P (PStar (fun s : Fin (2 * P.r + P.k + 1) => lam (s + 1)) c) Y (nqΛ P b) := by
  intro y hy
  obtain ⟨_, hle⟩ := nq_onCut P hOK l hl1 hlk hk lam c g b hL y (hY y hy)
  have e : ∀ z, PStar (fun s : Fin (2 * P.r + P.k + 1) => lam (s + 1)) c z = Pst P.k P.r lam c z := by
    intro z
    rw [← Pst_lamN P.k P.r]
    unfold Pst
    refine Finset.prod_congr rfl fun s hs => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hs
    simp only [lamN]
    rw [dif_pos (by omega)]
    simp only [Fin.val_mk, Nat.sub_add_cancel h1]
  have hb : (0 : ℝ) ≤ b ^ (8 * P.r + 20) / (P.T * P.T') :=
    div_nonneg (pow_nonneg (by linarith [hL.b_ge_three]) _) (mul_pos hOK.T_pos hOK.T'_pos).le
  rw [e, e, nqΛ, Real.sq_sqrt hb]
  exact hle
end CompanionTheory.WaveGrid.Inhab
