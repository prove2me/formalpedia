-- Prove2me | solution 1 for GlobalTheory.T.constantTermAlongFlag_eq_zero_of_cuspidal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:59:04.580614+00:00
-- url     : https://prove2.me/submissions/4db79a77-5f74-4d69-b0c4-13a3db6149c8

import Mathlib
import Definitions.hex_c5.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstantTermAlongFlagEqZeroOfCuspidal
import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_3b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstantTermAlongFlagEqZeroOfCuspidalStatement
import Theorems.hex_ce.hex_62.Thm_GlobalTheory_Cusp_constTerm_eq_zero_of_mem_cuspCont


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (φ : GA D V → ℂ), φ ∈ cuspCont V → ∀ 𝔉 : IsoFlag V, 𝔉.Proper → constTerm 𝔉 φ = 0 := by
  first | exact @GlobalTheory.Cusp.constTerm_eq_zero_of_mem_cuspCont | exact GlobalTheory.Cusp.constTerm_eq_zero_of_mem_cuspCont | (intros; apply GlobalTheory.Cusp.constTerm_eq_zero_of_mem_cuspCont <;> assumption)
end _root_.GlobalTheory.T
