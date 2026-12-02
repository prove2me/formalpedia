-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0.diamond_mul_of_diamond_elements
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:44:59.150077+00:00
-- url     : https://prove2.me/submissions/c781ecd6-3a52-4845-93b1-8a88245a0f9f

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_ad.hex_13.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_AdelicFunctionRightTranslateDiamond
import Theorems.hex_89.hex_a5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_mul_of_elements_prime_to_bad
import Theorems.hex_4c.hex_17.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_level_places_not_bad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hE : DiamondElementsExist Tf) : DiaMul0 D u :=
  diamond_mul_of_elements_prime_to_bad Tf hE (level_places_not_bad Tf.atT)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
