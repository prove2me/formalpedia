-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.countF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:35:46.410221+00:00
-- url     : https://prove2.me/submissions/06783660-110a-4d76-85f7-dbc9b515034d

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_15.hex_49.Thm_Formalism_MainNotions_GlobalTheoryTheory_count_at_of
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_9e.hex_df.Thm_Formalism_MainNotions_StandardLattice_factDstar_fam
import Theorems.hex_83.hex_5b.Thm_Formalism_MainNotions_StandardLattice_factDuStar_fam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C0 : ℝ) (h : StandardLattice.PartFiveFamilyBounds Fm)
    (hB : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
      ∃ Δ : ℝ, StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ (fun j ρ => wj (Fm.D x i) (j + 1) ρ))
    (hΓ : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ (i : Fm.Ix x) u,
      Real.log ((Fm.D x i).mem u).A.GamP / (((Fm.D x i).R.f : ℝ) * (Fm.D x i).R.k) ≤ 1) :
    Lnk.CountF Fm := by
  obtain ⟨C, x0, h⟩ := h C0
  obtain ⟨x1', hB⟩ := hB
  obtain ⟨x2, hΓ⟩ := hΓ
  refine ⟨max C 0 + 2, max (max x0 x1') (max x2 (Fm.x1 + 1)), by positivity, fun x hx i => ?_⟩
  have hxa : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : x1' ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxc : x2 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : Fm.x1 < x := by
    have := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
    linarith
  obtain ⟨Δ, hDB⟩ := hB x hxb hxd i
  obtain ⟨-, h5c, h5v⟩ := h x hxa hxd i
  exact count_at_of _ _ C0 C Δ h5c h5v hDB (StandardLattice.factDuStar_fam Fm x hxd i)
    (StandardLattice.factDstar_fam Fm x hxd i) (hΓ x hxc hxd i)
end Formalism.MainNotions.GlobalTheoryTheory
