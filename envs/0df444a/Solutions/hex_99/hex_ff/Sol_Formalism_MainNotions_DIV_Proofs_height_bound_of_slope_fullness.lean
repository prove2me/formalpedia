-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Proofs.height_bound_of_slope_fullness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:23:55.719153+00:00
-- url     : https://prove2.me/submissions/ac1dcb8f-53e8-480e-b9cc-c6ebce416d40

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Theorems.hex_4f.hex_ba.Thm_Formalism_MainNotions_DIV_Proofs_height_bound_of_word_slopes
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_a1.hex_38.Thm_Formalism_MainNotions_DIV_Proofs_ScaledLatticeNorms_mu_le_muMax
import Theorems.hex_0a.hex_98.Thm_Formalism_MainNotions_LocalQuadraticParts_defs_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Proofs
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (CH : ℝ) (h4 : Formalism.MainNotions.LocalQuadraticParts.SlopeLemmaFamily Fm)
    (hrk : Formalism.MainNotions.J.MuRank Fm) (hfull : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, (Fm.D x i).NuFull)
    (hrest : HHRestB Fm CH) : Formalism.MainNotions.LocalQuadraticParts.FrameNumberBoundFamily Fm Fm.Csz CH := by
  obtain ⟨C, x4, h4⟩ := h4
  obtain ⟨xr, hrk⟩ := hrk
  obtain ⟨xf, hfull⟩ := hfull
  obtain ⟨xs, hrest⟩ := hrest C
  refine ⟨max (max x4 xr) (max xf xs), fun x hx hx1 i => ?_⟩
  have g4 : x4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have gr : xr ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have gf : xf ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have gs : xs ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hp := h4 x g4 i (Formalism.MainNotions.LocalQuadraticParts.defs_fam Fm hx1 i)
  refine height_bound_of_word_slopes _ _ _ _ _ (hrk x gr i) fun u => ?_
  have hmu : ((Fm.D x i).div.Nu u).mu ≤ ((Fm.D x i).div.Nu u).muMax := by
    have hne : ((Fm.D x i).div.Nu u).L ≠ ⊥ := by
      intro h0
      have hpos := hrk x gr i u
      unfold HLat.rank Formalism.HN.rkK at hpos
      have hb : Submodule.span (Fm.D x i).what₂.LL (((Fm.D x i).div.Nu u).L : Set ((Fm.D x i).div.Nu u).V) = ⊥ :=
        Submodule.span_eq_bot.mpr fun y hy => by
          rw [h0] at hy
          exact (Submodule.mem_bot _).1 hy
      rw [hb, finrank_bot] at hpos
      exact lt_irrefl 0 hpos
    exact Formalism.MainNotions.DIV.Proofs.ScaledLatticeNorms.mu_le_muMax _ _ ((Fm.D x i).div_good.2 u) _ (hfull x gf i u).1 hne
  linarith [(hp u).1, hrest x gs hx1 i u]
end Formalism.MainNotions.DIV.Proofs
