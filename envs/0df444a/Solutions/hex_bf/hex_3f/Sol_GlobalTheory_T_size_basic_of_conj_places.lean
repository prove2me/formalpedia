-- Prove2me | solution 1 for GlobalTheory.T.size_basic_of_conj_places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T20:55:45.100384+00:00
-- url     : https://prove2.me/submissions/3eeb6037-2865-441a-b10b-38f0cd945afe

import Mathlib
import Definitions.hex_50.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlaces
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_08.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeBasicOfConjPlacesStatement
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_CompanionTheory_Size_sizeBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
set_option maxHeartbeats 1000000
theorem solution : SzFin → ConjPlaces → SizeBasic := by
  exact GlobalTheory.CompanionTheory.Size.sizeBasic
