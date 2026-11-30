-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.level_tools_of_admitted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:40:19.080908+00:00
-- url     : https://prove2.me/submissions/cbe30f10-85b7-4533-b760-2b8a246aa67f

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_7b.hex_32.Def_Formalism_SharpRestriction_LevelLetterCocycles_GammaSemisimpleLocalOfConsequences
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) {C CA CB CK : ℝ} (h : Formalism.MainNotions.LiftingTheory.aux₃ D HW F C CA CB CK) : adm7 D HW F C :=
  ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
end Formalism.MainNotions.RamifiedCoefficientChains
