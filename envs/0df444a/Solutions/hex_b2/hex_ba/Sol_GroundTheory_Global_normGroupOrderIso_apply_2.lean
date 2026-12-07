-- Prove2me | solution 2 for GroundTheory.Global.normGroupOrderIso_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:39:49.511029+00:00
-- url     : https://prove2.me/submissions/cbf7476e-226f-4bb3-a97c-b48742ff6e65

import Mathlib
import Definitions.hex_53.hex_b2.Def_GroundTheory_GlobalFields_ExistenceTheorem_Kummer
import Definitions.hex_ef.hex_fd.Def_GroundTheory_GlobalFields_ExistenceTheorem_NormLimitation
import Definitions.hex_02.hex_1e.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles
import Definitions.hex_43.hex_9c.Def_GroundTheory_GlobalFields_ExistenceTheorem_ExistsIsAbelianGaloisRangeIdeleClassNormEqOfFini
import Theorems.hex_e9.hex_9b.Thm_GroundTheory_LocalField_normGroupOrderIso_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField IdeleGroup
noncomputable section
universe u
variable {K : Type u} [Field K] [NumberField K] {Ω : Type u} [Field Ω] [Algebra K Ω]
variable [IsAlgClosed Ω]
theorem solution (L : FiniteAbelianSubfield K Ω) :
    OrderDual.ofDual (normGroupOrderIso K Ω L) = normGroup L := by 
  rfl
