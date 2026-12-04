-- Prove2me | solution 1 for GlobalTheory.InertBigCell.at_fromBlocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:03:18.477487+00:00
-- url     : https://prove2.me/submissions/7368511d-c4b4-4ef0-9a1e-44befe6313a0

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertBigCell
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {n : Type} [Fintype n] {v : Pl F}
namespace GlobalTheory.InertBigCell
theorem _root_.solution {A B C D : Matrix n n (AE F E)} (hA : At (evFin F v) A) (hB : At (evFin F v) B)
    (hC : At (evFin F v) C) (hD : At (evFin F v) D) : At (evFin F v) (Matrix.fromBlocks A B C D) :=
  fun u hu => by rw [fromBlocks_smul, hA u hu, hB u hu, hC u hu, hD u hu, fromBlocks_zero]
end GlobalTheory.InertBigCell
