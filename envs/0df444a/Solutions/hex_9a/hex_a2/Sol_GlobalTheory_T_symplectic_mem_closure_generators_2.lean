-- Prove2me | solution 2 for GlobalTheory.T.symplectic_mem_closure_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:19:05.745042+00:00
-- url     : https://prove2.me/submissions/f22841b2-2da1-474b-9fdc-c5a5d6e6c3d8

import Mathlib
import Definitions.hex_db.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGenerators
import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
import Definitions.hex_e3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGeneratorsStatement
import Theorems.hex_e9.hex_29.Thm_GlobalTheory_sympGen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] (κ : Type) [Fintype κ] [DecidableEq κ] (g : Matrix (κ ⊕ κ) (κ ⊕ κ) F),
  gᵀ * Matrix.fromBlocks 0 1 (-1) 0 * g = Matrix.fromBlocks 0 1 (-1) 0 → g ∈ Submonoid.closure (GlobalTheory.AdelicSvN.gens F κ) := by
  first | exact @GlobalTheory.sympGen | exact GlobalTheory.sympGen | (intros; apply GlobalTheory.sympGen <;> assumption)
end _root_.GlobalTheory.T
