-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.lattice_bounds_of_four_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:36:22.975851+00:00
-- url     : https://prove2.me/submissions/5f31ddba-dc05-48f9-870a-c1a057f2eb2b

import Mathlib
import Definitions.hex_86.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeFiniteCohomologyGeneratorBound
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_25.hex_69.Def_Formalism_SharpRestriction_LevelLetterCocycles_LatticeBoundsOfThreeParts
import Theorems.hex_eb.hex_96.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lattice_bound_three_six_of
import Theorems.hex_2a.hex_c4.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_lattice_bounds_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h12 : cocyclesToWachVectorsBoundAtGoodExtensions D HW F) (h345 : wachVectorLiftingBoundAtGoodExtensions D HW F) (h6 : steps6 D HW F) (hR : rhoLift D HW F) :
    localLiftingConditionsGlobal D HW F := by
  intro l _ K LL hg _
  exact lattice_bounds_of_local _ (h12 l K LL hg) (lattice_bound_three_six_of _ (h345 l K LL hg) (h6 l K LL hg)) (hR l K LL hg)
end Formalism.MainNotions.RamifiedCoefficientChains.S9
