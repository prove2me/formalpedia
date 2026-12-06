-- Prove2me | solution 1 for GlobalTheory.ThKTorus.FrameCoords.mulVec_eq_tAd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:18.135424+00:00
-- url     : https://prove2.me/submissions/2bdcd977-892a-4e6b-a4de-af7250d63bd9

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_5b.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DualRestrictSurjectiveOfIsTorsionFreeQuotient
import Definitions.hex_d6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticBlockBasisOrthogonal
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThKTorus GlobalTheory.ThKTorus.FrameCoords
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.ThKTorus.FrameCoords
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) (AE F E)) (v : Fin n → AE F E) (s : ℝ)
    (h : (A - 1) *ᵥ v = realAd F (s - 1) • v) : A *ᵥ v = tAd F s • v := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add] at h
  rw [h, tAd, add_smul, one_smul, add_comm]
end GlobalTheory.ThKTorus.FrameCoords
