-- Prove2me | solution 1 for GlobalTheory.UnitriSection.cc_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:29:44.947556+00:00
-- url     : https://prove2.me/submissions/b41e7032-1eb6-4e03-b085-21500100f560

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContinuousUnitriangularSection
import Theorems.hex_c5.hex_09.Thm_GlobalTheory_UnitriSection_hf_smul_l
import Theorems.hex_32.hex_ae.Thm_GlobalTheory_UnitriSection_hf_smul_r
import Theorems.hex_a6.hex_9c.Thm_GlobalTheory_UnitriSection_sigR_inclR
import Theorems.hex_69.hex_a8.Thm_GlobalTheory_UnitriSection_h_rat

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
theorem _root_.solution (hσ : ∀ e, σ (σ e) = e) (hJ : IsHermND σ J) (hP : P.IsStd σ J T) (b : Fin (r + 1)) :
    cc R T b + sigR R σ (cc R T b) + hA (wv R P T b) (wv R P T b) = 0 := by
  induction b using Fin.lastCases with
  | last =>
    simp only [wv, cc, Fin.lastCases_last]
    rw [hf_smul_l, hf_smul_r, h_rat, hP.2.2.2.2.2.1]
    simp only [sigR_inclR, AlgHom.commutes]
    have hT := hP.2.2.2.2.2.2
    have h0 : (2 * T)⁻¹ + (2 * T)⁻¹ + T⁻¹ * (T⁻¹ * -T) = 0 := by
      field_simp
      ring
    have h1 := congrArg (fun t => inclR (F := F) R (algebraMap F E t)) h0
    simp only [map_add, map_mul, map_neg, map_zero] at h1 ⊢
    linear_combination h1
  | cast j =>
    simp only [wv, cc, Fin.lastCases_castSucc]
    rw [hf_smul_l, hf_smul_r, h_rat, hP.2.1 j j]
    simp
end GlobalTheory.UnitriSection
