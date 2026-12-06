-- Prove2me | solution 2 for GlobalTheory.SympGen.mul_sInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:56:29.672938+00:00
-- url     : https://prove2.me/submissions/b1fff7c0-b66d-465e-aa43-59e6b26a7813

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
import Definitions.hex_db.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGenerators
import Theorems.hex_3b.hex_48.Thm_GlobalTheory_SympGen_sInv_mul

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
open GlobalTheory GlobalTheory.SympGen
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.SympGen
theorem _root_.solution {g : Matrix (κ ⊕ κ) (κ ⊕ κ) F} (hg : Sp g) : g * sInv g = 1 :=
  mul_eq_one_comm.mp (sInv_mul hg)
end GlobalTheory.SympGen
