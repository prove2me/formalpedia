-- Prove2me | solution 1 for GlobalTheory.SmithValued.vNN_integers
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:01:01.047806+00:00
-- url     : https://prove2.me/submissions/fdc548ba-b377-42d8-8ccb-5c962320318b

import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_aa.hex_66.Def_ReciprocityTheory_DualLattices_BlockOneMulMulBlockOne
import Definitions.hex_cc.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormDiscreteValuationField
import Theorems.hex_d2.hex_5c.Thm_GlobalTheory_SmithValued_vNN_le_one_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.SmithValued
variable (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))]
theorem solution : (vNN L).Integers ↥(Formalism.UG.intL L) := by
  exact {
    hom_inj := Subtype.val_injective
    map_le_one := fun x => (vNN_le_one_iff L _).2 x.2
    exists_of_le_one := fun r hr => ⟨⟨r, (vNN_le_one_iff L _).1 hr⟩, rfl⟩ }
