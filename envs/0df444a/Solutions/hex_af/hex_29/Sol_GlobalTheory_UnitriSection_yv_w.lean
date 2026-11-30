-- Prove2me | solution 1 for GlobalTheory.UnitriSection.yv_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:11:43.063144+00:00
-- url     : https://prove2.me/submissions/c41c06ac-575f-4fc3-81ea-a3b161fc6777

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_32.hex_ae.Thm_GlobalTheory_UnitriSection_hf_smul_r
import Theorems.hex_99.hex_79.Thm_GlobalTheory_UnitriSection_hf_sum_l
import Theorems.hex_69.hex_a8.Thm_GlobalTheory_UnitriSection_h_rat
import Theorems.hex_55.hex_b3.Thm_GlobalTheory_UnitriSection_coef_last
import Theorems.hex_64.hex_6d.Thm_GlobalTheory_UnitriSection_frameInitialVectors_castSucc
import Theorems.hex_15.hex_c2.Thm_GlobalTheory_UnitriSection_frameInitialVectors_last
import Theorems.hex_12.hex_9e.Thm_GlobalTheory_UnitriSection_yv_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.UnitriSection
open Matrix
variable {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (P : Frame E n r) (T : F)
variable {R σ J P T}
local notation "hA" => Formalism.UG.hform (sigR R σ) (JR R J)
variable (x : {p : Fin (r + 1) × Fin (r + 1) // p.1 < p.2} → R ⊗[F] E)
namespace GlobalTheory.UnitriSection
theorem _root_.solution (hP : P.IsStd σ J T) (b : Fin (r + 1)) : hA (yv R P x b) (wv R P T b) = 0 := by
  induction b using Fin.lastCases with
  | last =>
    simp only [wv, Fin.lastCases_last]
    rw [hf_smul_r, ← frameInitialVectors_last (P := P), yv_perp x hP, mul_zero]
  | cast j =>
    simp only [wv, Fin.lastCases_castSucc]
    rw [hf_smul_r]
    unfold yv
    rw [hf_sum_l, Finset.sum_eq_zero, mul_zero]
    intro a _
    induction a using Fin.lastCases with
    | last => rw [coef_last, map_zero, zero_mul]
    | cast i =>
      by_cases hij : Fin.castSucc i < Fin.castSucc j
      · rw [frameInitialVectors_castSucc, h_rat, hP.2.2.1 i j, if_neg (ne_of_lt (Fin.castSucc_lt_castSucc_iff.1 hij)),
          map_zero, mul_zero]
      · simp [coef, hij]
end GlobalTheory.UnitriSection
