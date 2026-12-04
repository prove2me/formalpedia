-- Prove2me | solution 1 for GlobalTheory.DesignBC.sqrtMinusD_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:37:21.832933+00:00
-- url     : https://prove2.me/submissions/1dce41b4-6b65-402b-a816-17e8a18a8638

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_8d.hex_37.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_IrreducibilityOfTheoremThree
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JointCondOfDefinite
import Theorems.hex_55.hex_e3.Thm_Formalism_L2_Host_Frame_sqrtMinusD
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.DesignBC
open Formalism.FrobeniusOrbits
variable (D : D7)
namespace GlobalTheory.DesignBC
theorem _root_.solution : D.host.sqrtMinusD * D.host.sqrtMinusD = -((D.host.d : ℕ) : D.host.E) := by
  rw [← sq]
  exact D.host.sqd_sq
end GlobalTheory.DesignBC
