-- Prove2me | solution 2 for GlobalTheory.HeightCounting.LabConjModel.coe_conjInt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:11:46.800488+00:00
-- url     : https://prove2.me/submissions/a6b6fa77-bd4c-4cf7-8975-7642922bee76

import Mathlib
import Definitions.hex_a5.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LabConj
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_a7.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeNonempty
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LpUnrNegOneSpec
import Definitions.hex_f6.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemPlacesOverOfIsConjPl
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.LabConjModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host NumberField IsDedekindDomain Polynomial
open GlobalTheory.WeilDeligne Pointwise
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
theorem solution (x : 𝓞 H.E) : ((conjInt H x : 𝓞 H.E) : H.E) = H.conj (x : H.E) := by 
  rfl
