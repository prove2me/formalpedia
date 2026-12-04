-- Prove2me | solution 1 for GlobalTheory.InertBigCell.fromBlocks_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:04:23.459416+00:00
-- url     : https://prove2.me/submissions/c07517ce-c7ee-42da-85ea-b8b62fd52daf

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_62.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToDoubledFirstFactorBigCellInertPlace
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
variable {d : ℕ} {W : Spc F E d} {v : Pl F}
namespace GlobalTheory.InertBigCell
theorem _root_.solution {A B C D : Matrix (Fin d) (Fin d) (AE F E)} (hA : Keeps W v A) (hB : Keeps W v B)
    (hC : Keeps W v C) (hD : Keeps W v D) :
    ∀ z ∈ GlobalTheory.InertDbl.latAtD W v, Matrix.fromBlocks A B C D *ᵥ z ∈ GlobalTheory.InertDbl.latAtD W v := by
  rintro z ⟨h1, h2⟩
  rw [fromBlocks_mulVec]
  exact ⟨add_mem (hA _ h1) (hB _ h2), add_mem (hC _ h1) (hD _ h2)⟩
end GlobalTheory.InertBigCell
