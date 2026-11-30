-- Prove2me | solution 1 for Formalism.MainNotions.chosenProviso_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:41:07.944567+00:00
-- url     : https://prove2.me/submissions/4da95e27-6878-4f20-89e9-4fd25dddb027

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Theorems.hex_3a.hex_21.Thm_Formalism_MainNotions_proviso_e
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_61.hex_c8.Thm_Formalism_MainNotions_LinkB_rank_formula_of_part_four
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_9e.hex_df.Thm_Formalism_MainNotions_StandardLattice_factDstar_fam
import Theorems.hex_83.hex_5b.Thm_Formalism_MainNotions_StandardLattice_factDuStar_fam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C3 C0 : ℝ) (hC0 : Real.exp 1 ≤ C0) (h4 : StandardLattice.FamilyPartFour Fm C3)
    (hR : LinkB.RankHypF Fm) : ChosenProviso Fm C0 := by
  unfold StandardLattice.FamilyPartFour at h4
  obtain ⟨x0, hR⟩ := hR
  unfold ChosenProviso
  refine ⟨max x0 (Fm.x1 + 1), fun x hx i => ?_⟩
  have h0 : x0 ≤ x := le_trans (le_max_left _ _) hx
  have h1 : Fm.x1 < x := by linarith [le_max_right x0 (Fm.x1 + 1)]
  have hP := h4 x h1 i
  unfold StandardLattice.StandardLatticeProperties at hP
  have hM : LinkB.RankM (Fm.D x i) := LinkB.rank_formula_of_part_four _ hP.2.2.2.2.2.2.2.1 (hR x h0 i)
  have he := proviso_e (Fm.L x i) hM (StandardLattice.factDuStar_fam Fm x h1 i) (StandardLattice.factDstar_fam Fm x h1 i)
  unfold ChProviso_at at he ⊢
  intro u
  obtain ⟨ha, hb⟩ := he u
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hinv : C0⁻¹ ≤ (Real.exp 1)⁻¹ := by
    first
    | exact inv_anti₀ hepos hC0
    | exact inv_le_inv_of_le hepos hC0
  exact ⟨le_trans hinv ha, le_trans hb hC0⟩
end Formalism.MainNotions
