-- Prove2me | solution 1 for Formalism.MainNotions.J.family_column_row_ranks_splitting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:41.469743+00:00
-- url     : https://prove2.me/submissions/c39c0973-462b-4388-98df-1db074cf345c

import Mathlib
import Definitions.hex_7b.hex_66.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLq
import Definitions.hex_f0.hex_f2.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLt
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Theorems.hex_f1.hex_45.Thm_Formalism_MainNotions_J_idxColTie_holds
import Theorems.hex_b4.hex_82.Thm_Formalism_MainNotions_J_idxRowTie_holds
import Theorems.hex_3a.hex_98.Thm_Formalism_MainNotions_J_colHyp_of
import Theorems.hex_81.hex_0f.Thm_Formalism_MainNotions_J_gBig_of_sizes
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_d0.hex_cc.Thm_Formalism_MainNotions_J_family_column_row_ranks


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
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (C0 Cg cb Cu cT CT : ℝ)
    (h : S.OwnEv Fm fun C' Cl x i => LocalBesselAndTopKernel.hyp (Fm.D x i) (Fm.L x i) C0 C' Cl Cg cb Cu cT CT →
      (∃ Lv : LevelData (Fm.D x i), StandardLattice.Conclusion4f (Fm.D x i) Lv) ∧ StandardLattice.VolumeEqMass₂ (Fm.D x i) ∧
        ∀ u : (Fm.D x i).what₂.Word, StandardLattice.SplitsF (Fm.D x i) ((Fm.D x i).mem u).A.T ∧ StandardLattice.Mu0Tie (Fm.D x i) u) :
    LocalBesselAndTopKernel.FamilyRanksHypothesis Fm C0 Cg cb Cu cT CT := by
  obtain ⟨x0, hx0⟩ := h
  apply family_column_row_ranks Fm C0 Cg cb Cu cT CT
  refine ⟨max x0 (Fm.x1 + 1), fun x hx i hyp => ?_⟩
  have hx1 : Fm.x1 < x := by
    have := le_max_right x0 (Fm.x1 + 1)
    linarith
  have hxx : x ≥ x0 := le_trans (le_max_left _ _) hx
  obtain ⟨hLv, h2, hs⟩ := hx0 x hxx i hyp

  exact ⟨hLv, h2, (Fm.ex x hx1 i).Dstar_def,
    colHyp_of _ ⟨gBig_of_sizes (Fm.L x i) (Fm.sizes x hx1 i), hs⟩,
    idxColTie_holds _, idxRowTie_holds _⟩
end Formalism.MainNotions.J
