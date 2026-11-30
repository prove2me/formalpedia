-- Prove2me | solution 1 for GlobalTheory.T.isAlgebraicHeckeCharOfWeight_of_integer_expo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:40:24.437955+00:00
-- url     : https://prove2.me/submissions/81577a46-1e4d-4e1e-8b1e-3d5d9886f96a

import Mathlib
import Definitions.hex_d8.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpo
import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_cf.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgebraicHeckeCharOfWeightOfIntegerExpoStatement
import Theorems.hex_7c.hex_32.Thm_GlobalTheory_CuspRep_AlgExpo_isAlgPos_of_expo


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Host GlobalTheory.HeckeGal GlobalTheory.CuspRep
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (χ : HChar E) (n : (E →+* ℂ) → ℤ), (∀ τ, expo χ τ = n τ) → IsAlgPos χ n := by
  first | exact @GlobalTheory.CuspRep.AlgExpo.isAlgPos_of_expo | exact GlobalTheory.CuspRep.AlgExpo.isAlgPos_of_expo | (intros; apply GlobalTheory.CuspRep.AlgExpo.isAlgPos_of_expo <;> assumption)
end _root_.GlobalTheory.T
