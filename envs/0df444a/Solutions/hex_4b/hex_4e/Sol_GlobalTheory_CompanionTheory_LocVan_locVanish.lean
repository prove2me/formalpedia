-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.locVanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:10:19.105832+00:00
-- url     : https://prove2.me/submissions/8e47ae14-5374-414c-8b3b-5428b1d466af

import Mathlib
import Definitions.hex_6f.hex_a2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_OnlyIsotropic
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_43.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NilradicalChangeOfVariablesStatement
import Definitions.hex_ab.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishingStatement
import Definitions.hex_ed.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocVanishOf
import Theorems.hex_2d.hex_99.Thm_GlobalTheory_CompanionTheory_LocVan_locVanish_of
import Theorems.hex_52.hex_6f.Thm_GlobalTheory_T_nilradical_change_of_variables
import Theorems.hex_3d.hex_c5.Thm_GlobalTheory_T_quotient_vanishing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LocVan
theorem _root_.solution : LocVanish := locVanish_of GlobalTheory.T.nilradical_change_of_variables GlobalTheory.T.quotient_vanishing
end GlobalTheory.CompanionTheory.LocVan
