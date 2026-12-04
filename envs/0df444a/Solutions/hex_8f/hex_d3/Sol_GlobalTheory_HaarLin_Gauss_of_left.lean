-- Prove2me | solution 1 for GlobalTheory.HaarLin.Gauss.of_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:33.153238+00:00
-- url     : https://prove2.me/submissions/ffa594f6-0911-4149-85dd-e7a6941a19b3

import Mathlib
import Definitions.hex_c7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapMulVecOfMemTD
import Definitions.hex_c4.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableRangeOneDetUnitElementary
import Theorems.hex_7f.hex_9c.Thm_GlobalTheory_HaarLin_Gauss_exists_inv
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_b5.hex_55.Thm_GlobalTheory_LFun_UnrAt_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_24.hex_f8.Thm_GlobalTheory_SplitFlip_CondLE_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HaarLin
open GlobalTheory GlobalTheory.HaarLin GlobalTheory.HaarLin.Gauss
open Matrix
variable {R : Type} [CommRing R]
namespace GlobalTheory.HaarLin.Gauss
theorem _root_.solution {κ : Type} [Fintype κ] [DecidableEq κ] {E M : Matrix κ κ R} (hE : E ∈ TD R κ)
    (hM : IsUnit M.det) (h : IsUnit (E * M).det → E * M ∈ TD R κ) : M ∈ TD R κ := by
  obtain ⟨B, hB, h1, h2⟩ := exists_inv hE
  have hd : IsUnit E.det := IsUnit.of_mul_eq_one B.det (by rw [← det_mul, h2, det_one])
  have := mul_mem hB (h (by rw [det_mul]; exact hd.mul hM))
  rwa [← mul_assoc, h1, one_mul] at this
end GlobalTheory.HaarLin.Gauss
