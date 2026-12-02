-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.theoremMFree0_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T09:44:22.421566+00:00
-- url     : https://prove2.me/submissions/6f3713ff-6009-48d4-a4e8-0c834f493eed

import Definitions.hex_24.hex_09.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementH
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Definitions.hex_85.hex_2e.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Vanish
import Definitions.hex_71.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundPosOfProjSat
import Theorems.hex_c6.hex_17.Thm_Formalism_InvariantFactorPaths_L4_gram_bound_pos_of_proj_sat
import Theorems.hex_20.hex_8e.Thm_Formalism_InvariantFactorPaths_L4_grid_le
import Theorems.hex_dc.hex_ba.Thm_Formalism_InvariantFactorPaths_L4_pos_num
import Theorems.hex_79.hex_bf.Thm_Formalism_InvariantFactorPaths_L4_takeD_total_le
import Theorems.hex_b5.hex_c9.Thm_Formalism_InvariantFactorPaths_L4_takeD_vec_last
import Theorems.hex_f0.hex_b7.Thm_Formalism_InvariantFactorPaths_PW_Top_lattice_theorem_height_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (hX : HighestVectorProjectionPos) (hS : ResSatLThm) : TheoremMFree0 := by
  obtain ⟨C₀, hC₀, hM⟩ := Formalism.InvariantFactorPaths.PW.Top.lattice_theorem_height_bound
  refine ⟨C₀, hC₀, ?_⟩
  intro p _ N r _ _ LL T a E κ Yl n₀ dd ρ hp hr hρ hadm hE hY hS' hdeg hz hκ hineq
  refine hM p N r LL T a E κ Yl n₀ dd ρ hp hr hρ hadm hE hY hS' hdeg hz hκ hineq ?_
  intro n hn i
  exact gram_bound_pos_of_proj_sat hX hS p (T.pos i) r _ T.J (T.thrUpTo i) ρ a κ hr hρ (takeD_vec_last LL T hadm n i)
    (takeD_total_le LL T hadm a Yl n₀ dd hS' hdeg n (grid_le T Yl n₀ dd n hn) i)
    ((pos_num LL T hadm p a r i).trans hκ)
end Formalism.InvariantFactorPaths.L4
