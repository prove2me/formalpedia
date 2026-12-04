-- Prove2me | solution 1 for Formalism.MainNotions.Ext.Lw.rankTiesF_of_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:59:59.241734+00:00
-- url     : https://prove2.me/submissions/ae9f046d-a9f0-4f7c-87cd-f26d9b9533fc

import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Definitions.hex_8c.hex_77.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CountHypothesesIffText
import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_2c.hex_48.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLz
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Theorems.hex_ad.hex_8a.Thm_Formalism_MainNotions_Ext_Lw_rank_conditions_of_lowest_space
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_37.hex_11.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_gBig_fam
import Theorems.hex_38.hex_2e.Thm_Formalism_MainNotions_StandardLattice_mu0Tie_of_col


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.Ext.Lw
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x (hx : Fm.x1 < x), x0 ≤ x → ∀ i : Fm.Ix x,
      StandardLattice.adm17 (Fm.D x i) (Fm.ex x hx i).lev ∧ StandardLattice.Conclusion4p (Fm.D x i) (Fm.ex x hx i).lev ∧ StandardLattice.AdmittedWeylDimension (Fm.D x i) ∧
        ∀ u : (Fm.D x i).what₂.Word, ∃ X : StandardLattice.ColRep (Fm.D x i) (Fm.ex x hx i).lev u,
          StandardLattice.BaseWeightColumnCondition (Fm.D x i) (Fm.ex x hx i).lev u X) :
    RankTiesF Fm := by
  obtain ⟨x0, h⟩ := h
  refine rank_conditions_of_lowest_space Fm ⟨max x0 (max 3 (Fm.x1 + 1)), fun x hx i u => ?_⟩
  have e0 : x0 ≤ x := (le_max_left _ _).trans hx
  have e3 : 3 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have e1 : Fm.x1 < x := by
    have := ((le_max_right 3 (Fm.x1 + 1)).trans (le_max_right x0 _)).trans hx
    linarith
  obtain ⟨h17, hp, hW, hX⟩ := h x e1 e0 i
  obtain ⟨X, hX⟩ := hX u
  exact StandardLattice.mu0Tie_of_col (Fm.D x i) (Fm.ex x e1 i).lev h17 hp (GlobalTheoryTheory.JDB.gBig_fam Fm x e3 e1 i) hW u X hX
end Formalism.MainNotions.Ext.Lw
