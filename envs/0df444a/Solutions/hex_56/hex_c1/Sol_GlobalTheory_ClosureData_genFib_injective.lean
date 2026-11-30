-- Prove2me | solution 1 for GlobalTheory.ClosureData.genFib_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:11:27.026822+00:00
-- url     : https://prove2.me/submissions/dbbbc3a1-f98d-46bb-90f3-728242dbe53f

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_31.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFreeOver
import Definitions.hex_74.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveTraceGaloisData
import Definitions.hex_fd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureOverGenericFibreHartogsStatement
import Definitions.hex_11.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulMemIntegralClosureOverGenericFibreStatement
import Definitions.hex_fc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralClosureZmodTorsorGenericFibreData
import Theorems.hex_f6.hex_63.Thm_GlobalTheory_ClosureData_algebraMap_mem_nonZeroDivisors

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ClosureData
open GlobalTheory.LocAcyc GlobalTheory.KeyOriginNoeth
variable (A R : Type) [CommRing A] [IsDomain A] [CommRing R] [Algebra A R]
namespace GlobalTheory.ClosureData
theorem _root_.solution [Module.Flat A R] : Function.Injective (algebraMap R (GenFib A R)) := by
  apply IsLocalization.injective (M := Algebra.algebraMapSubmonoid R (nonZeroDivisors A))
  rintro _ ⟨a, ha, rfl⟩
  exact algebraMap_mem_nonZeroDivisors A R (nonZeroDivisors.ne_zero ha)
end GlobalTheory.ClosureData
