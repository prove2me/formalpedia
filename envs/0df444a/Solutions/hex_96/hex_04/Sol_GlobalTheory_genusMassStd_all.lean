-- Prove2me | solution 1 for GlobalTheory.genusMassStd_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:42:28.117683+00:00
-- url     : https://prove2.me/submissions/34517a5d-0034-4686-9b76-8f2f31260824

import Mathlib
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_a3.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LandherrHasse
import Definitions.hex_d3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdOfLandherrHasse
import Definitions.hex_5c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenusMassStdAll
import Theorems.hex_c5.hex_f6.Thm_GlobalTheory_DefiniteOrthonormal_landherrHasse
import Theorems.hex_f9.hex_d6.Thm_GlobalTheory_genusMassStd_of_landherrHasse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory
theorem solution : ∀ D : D7, GenusMassStd D := by
  exact genusMassStd_of_landherrHasse DefiniteOrthonormal.landherrHasse
