-- Prove2me | solution 1 for Formalism.MainNotions.BridgeRowsGenus.rows_one_genus_of_local_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T02:35:25.258401+00:00
-- url     : https://prove2.me/submissions/e62f4b2e-aa8a-4d8d-bcf9-f032c29930e9

import Definitions.hex_d2.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfCyclic
import Definitions.hex_9c.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RowsOneGenusOfLocalDiscriminant
import Theorems.hex_b7.hex_6f.Thm_Formalism_MainNotions_BridgeRowsGenus_rows_one_genus_of_cyclic
import Theorems.hex_bd.hex_66.Thm_Formalism_MainNotions_BridgeRowsGenus_cycGenus_of
import Theorems.hex_84.hex_25.Thm_Formalism_MainNotions_BridgeRowsGenus_cycSplitAt_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeRowsGenus
open NumberField Formalism.HermitianLatticesTheory
open Formalism.BasicNotions Formalism.MainNotions.BridgeLemma₂
theorem solution (hL : CycLocType) (hU : LocUnimod) (hS : LocSplitType) (D : D7) (u : D.what₂.Word) :
    OrthLatticesOneGenus D u := by
  exact Formalism.MainNotions.BridgeRowsGenus.rows_one_genus_of_cyclic (Formalism.MainNotions.BridgeRowsGenus.cycGenus_of (Formalism.MainNotions.BridgeRowsGenus.cycSplitAt_of (hL)) (hU) (hS)) (D) (u)
