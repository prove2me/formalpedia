-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.generator_bound_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:18:57.289637+00:00
-- url     : https://prove2.me/submissions/5a287e87-c077-4cd9-9a81-1875cf352120

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_a3.hex_f5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GeneratorBoundOfHypotheses
import Theorems.hex_75.hex_4e.Thm_Formalism_MainNotions_N_Ln34_GenPf_gen_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (CA CB CK : ℝ) (hA : Adm1 D HW F Cm CA CB CK) : genR D := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h7, h8, -, -⟩ := hA
  intro l _ hl K LL hg T₁ T₂ F' r S η m h up b hH
  exact GenPf.gen_core D.loc h7 h8 l hl K LL hg T₂ r hH.2.1 hH.2.2.2.1
end Formalism.MainNotions.N.Ln34
