-- Prove2me | solution 1 for GlobalTheory.HalfAdjLattice.sR_sR
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T13:42:58.536802+00:00
-- url     : https://prove2.me/submissions/fb424312-6cb8-4473-a39d-2b200767a7ff

import Mathlib
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IdempotentSumSelfDualFramesBound
import Theorems.hex_cb.hex_47.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_sR_sR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.HalfAdjLattice
open Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas.Lat
variable {D : D7}
theorem solution (x : EAf D) : sR D (sR D x) = x := by
  exact Formalism.IndefR.Fin.LevelGroupLemmas.Lat.sR_sR x
