-- Prove2me | solution 1 for UpperTheory.Top.hypV_of_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:41:09.452895+00:00
-- url     : https://prove2.me/submissions/cf23c714-3879-45c1-aabb-5ec437227cc3

import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
import Definitions.hex_c7.hex_27.Def_Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_23.hex_04.Def_Development_AutomorphicArithmetic_CharacterBoxes_ZeroFreeAllOfTopG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX
namespace UpperTheory.Top
theorem _root_.solution (ψ : PChar) (la : ℝ) {eps : ℝ} (Fm : FamP eps) (h : (GChi ψ).cls la Fm) : HypV Fm.toFamCore :=
  ⟨Fm.x1 + 1, fun x hx i => (h.2 x (by linarith) i).2⟩
end UpperTheory.Top
