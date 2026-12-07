-- Prove2me | solution 1 for GlobalTheory.LeviGramDual.levi_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:27.644026+00:00
-- url     : https://prove2.me/submissions/6dc18e6d-4656-4be8-aefc-e2920876dc6b

import Mathlib
import Definitions.hex_52.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitHomVal
import Definitions.hex_84.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingGammaStabilizerUnique
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open Matrix GlobalTheory.SmGL GlobalTheory.IndLineGL GlobalTheory.SplitCoord
open GlobalTheory GlobalTheory.LeviGramDual
variable {R : Type} [CommRing R]
namespace GlobalTheory.LeviGramDual
theorem _root_.solution {R : Type} [CommRing R] {m n : ℕ} (e : Ix m ≃ Fin n)
    (g : Levi R (fun i : Fin 3 => Fin (blk3 m i))) :
    (leviEmb R e g : Matrix (Fin n) (Fin n) R).submatrix e e = blockDiagonal' fun a => (g a : Matrix _ _ R) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  rw [submatrix_apply]
  by_cases h : a = b
  · subst h; rw [leviEmb_apply_same, blockDiagonal'_apply_eq]
  · rw [leviEmb_apply_ne R e g h, blockDiagonal'_apply_ne _ _ _ h]
end GlobalTheory.LeviGramDual
