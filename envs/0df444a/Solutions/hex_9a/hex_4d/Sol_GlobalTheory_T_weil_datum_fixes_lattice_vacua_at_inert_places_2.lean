-- Prove2me | solution 2 for GlobalTheory.T.weil_datum_fixes_lattice_vacua_at_inert_places
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:11:08.094692+00:00
-- url     : https://prove2.me/submissions/68e0fb39-ca11-49ce-9a4a-07fddf18e1d5

import Mathlib
import Definitions.hex_f9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDatumFixesLatticeVacuaAtInertPlaces
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_d6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilDatumFixesLatticeVacuaAtInertPlacesStatement
import Theorems.hex_f8.hex_81.Thm_GlobalTheory_InertAll_inertAllO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, Formalism.IndefR.WeilFull.InertAllO D := by
  first | exact @GlobalTheory.InertAll.inertAllO | exact GlobalTheory.InertAll.inertAllO | (intros; apply GlobalTheory.InertAll.inertAllO <;> assumption)
