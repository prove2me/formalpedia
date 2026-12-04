-- Prove2me | solution 1 for GlobalTheory.DefiniteDecompObj.doubleCosets_mass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:34:12.553362+00:00
-- url     : https://prove2.me/submissions/b3eff8a1-4f30-41db-a790-48b559e127c6

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefClassDecompIff
import Definitions.hex_6a.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteAndMass
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoubleCosetsMassLevel
import Theorems.hex_ab.hex_34.Thm_GlobalTheory_DefiniteDecomp_defClassDecomp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.DefiniteDecompObj
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
namespace GlobalTheory.DefiniteDecompObj
theorem _root_.solution : ∀ D : D7, DefClassDecomp D :=
  GlobalTheory.DefiniteDecomp.defClassDecomp
end GlobalTheory.DefiniteDecompObj
