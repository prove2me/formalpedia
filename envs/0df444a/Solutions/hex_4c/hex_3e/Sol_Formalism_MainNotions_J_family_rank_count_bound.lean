-- Prove2me | solution 1 for Formalism.MainNotions.J.family_rank_count_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:54:35.865659+00:00
-- url     : https://prove2.me/submissions/f9aa0ea3-7861-48a6-b71c-c4f82b4bda75

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_24.hex_fe.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLe
import Theorems.hex_75.hex_f5.Thm_Formalism_MainNotions_J_rank_count_bound_of_data

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.BasicNotions.DV
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C0 : ℝ)
    (h4 : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), StandardLattice.Conclusion4f (Fm.D x i) (Fm.ex x hx i).lev)
    (h5 : StandardLattice.PartFiveFamilyBounds Fm)
    (hE : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, Formalism.MainNotions.SizeWords (Fm.L x i) ∧ RankHyp (Fm.D x i) ∧
      ∃ Δ : ℝ, StandardLattice.DataB (Fm.D x i) (Fm.L x i).sc C0 Δ (fun j ρ => wSz (Fm.D x i) (j + 1) ρ)) :
    LocalQuadraticParts.CountFamily Fm := by
  obtain ⟨C, x5, hP⟩ := h5 C0
  obtain ⟨x0, hE⟩ := hE
  unfold LocalQuadraticParts.CountFamily
  refine ⟨max C (Real.exp C), max (max x0 x5) (Fm.x1 + 1), fun x hx i => ?_⟩
  have hx0 : x0 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx5 : x5 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx1 : Fm.x1 < x := by
    have := le_trans (le_max_right _ _) hx
    linarith
  obtain ⟨hWs, hR, Δ, hB⟩ := hE x hx0 i
  obtain ⟨-, h5c, h5v⟩ := hP x hx5 hx1 i
  exact rank_count_bound_of_data (Fm.D x i) (Fm.L x i) (Fm.ex x hx1 i).lev C0 C Δ (h4 x hx1 i) h5c h5v hB hR
    ⟨(Fm.ex x hx1 i).duStar_def, (Fm.ex x hx1 i).Dstar_def⟩ hWs
end Formalism.MainNotions.J
