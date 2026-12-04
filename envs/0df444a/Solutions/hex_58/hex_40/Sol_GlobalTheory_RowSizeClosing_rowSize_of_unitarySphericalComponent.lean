-- Prove2me | solution 1 for GlobalTheory.RowSizeClosing.rowSize_of_unitarySphericalComponent
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:47:27.852947+00:00
-- url     : https://prove2.me/submissions/3d2f9f94-3731-457f-82a7-4faaac3091d5

import Mathlib
import Definitions.hex_6a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsobaricDiscreteSelfDualStrongMultiplicityOne
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowSizeOfUnitarySphericalComponent
import Theorems.hex_ee.hex_2f.Thm_GlobalTheory_RowSatakeBound_rowSize_of_component
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.RowSizeClosing
theorem solution :
    ∀ (D : D7), GlobalTheory.RowSatakeBound.UnitarySphericalComponent D.nd D.naut → GlobalTheory.RowCopy.RowSize D := by
  exact fun D h => GlobalTheory.RowSatakeBound.rowSize_of_component D.nd D.naut h
