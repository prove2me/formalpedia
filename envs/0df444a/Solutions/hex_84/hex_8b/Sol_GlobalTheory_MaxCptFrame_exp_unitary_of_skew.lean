-- Prove2me | solution 1 for GlobalTheory.MaxCptFrame.exp_unitary_of_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:41.424717+00:00
-- url     : https://prove2.me/submissions/ffdb5157-6ae0-4cfa-829d-48b77cae7ba7

import Mathlib
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_fe.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureBasisMaxCompact
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_cd.hex_16.Thm_GlobalTheory_FinWeil_IsHeis_neg_left
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxCptFrame
namespace GlobalTheory.MaxCptFrame
theorem _root_.solution {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ = -X) (s : ℝ) :
    (NormedSpace.exp (s • X))ᴴ * NormedSpace.exp (s • X) = 1 := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_smul, hX, star_trivial, smul_neg,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (s • X)).neg_left, neg_add_cancel, NormedSpace.exp_zero]
end GlobalTheory.MaxCptFrame
