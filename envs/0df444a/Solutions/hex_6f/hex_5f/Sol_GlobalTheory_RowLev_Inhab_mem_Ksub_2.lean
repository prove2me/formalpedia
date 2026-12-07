-- Prove2me | solution 2 for GlobalTheory.RowLev.Inhab.mem_Ksub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:01:09.82667+00:00
-- url     : https://prove2.me/submissions/35ae4a2e-5d9c-4862-9b3c-d960121df1b4

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowLev
open Formalism.MainNotions.S MeasureTheory NumberField IsDedekindDomain Matrix
open Formalism.UG Formalism.UG.P
open scoped TensorProduct
open GlobalTheory.RowLev.Inhab
theorem solution (I : AutInst) (x : I.Gf) : x ∈ Ksub I ↔ x ∈ I.Kset := by 
  exact Iff.rfl
