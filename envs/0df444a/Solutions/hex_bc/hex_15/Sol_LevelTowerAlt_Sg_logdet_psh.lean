-- Prove2me | solution 1 for LevelTowerAlt.Sg.logdet_psh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:23:48.987063+00:00
-- url     : https://prove2.me/submissions/b0255d06-10f1-4688-bc42-8f831cb236cc

import Mathlib
import Definitions.hex_f7.hex_db.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExtB
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_7f.hex_8e.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_IsPshOfTangent
import Theorems.hex_9d.hex_f7.Thm_LevelTowerAlt_Sg_isPsh_of_tangent
import Theorems.hex_61.hex_f8.Thm_LevelTowerAlt_Sg_MS_const
import Theorems.hex_b1.hex_28.Thm_LevelTowerAlt_Sg_MS_mono
import Theorems.hex_72.hex_7c.Thm_LevelTowerAlt_Sg_MS_real
import Theorems.hex_b3.hex_99.Thm_LevelTowerAlt_Sg_MS_ct
import Theorems.hex_60.hex_10.Thm_LevelTowerAlt_Sg_sandwich
import Theorems.hex_d2.hex_e9.Thm_LevelTowerAlt_Sg_herm_smooth
import Theorems.hex_5b.hex_3a.Thm_LevelTowerAlt_Sg_local_frame
import Theorems.hex_2b.hex_cd.Thm_Formalism_DivisionValues_det_le_det_add
import Theorems.hex_de.hex_9b.Thm_Formalism_DivisionValues_determinant_cauchy_schwarz


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Real Filter Topology Matrix ReciprocityTheory.AnForm.A ReciprocityTheory.AnForm.A.PlurisubharmonicExtension
open scoped ComplexOrder
noncomputable section
open LevelTowerAlt LevelTowerAlt.Sg
variable {n : ℕ} {U : Set (Fin n → ℂ)} {l m : Type}
variable {g : ℕ}
variable {P : (Fin n → ℂ) → Matrix (Fin g ⊕ Fin g) (Fin g) ℂ} {H : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ}
  {K : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℂ}
namespace LevelTowerAlt.Sg
theorem _root_.solution (hU : IsOpen U) (hP : MS ℂ U P) (hK : K.det ≠ 0) (hH : ∀ t ∈ U, (H t).PosDef)
    (he : ∀ t ∈ U, P t * H t * (P t)ᴴ - (P t * H t * (P t)ᴴ)ᵀ = K) {k : ℕ}
    {u : (Fin n → ℂ) → Matrix (Fin k) (Fin g) ℂ} (hu : MS ℂ U u)
    (hli : ∀ t ∈ U, LinearIndependent ℂ (u t).row) :
    IsPsh U fun t => log (u t * H t * (u t)ᴴ).det.re := by
  have hpos : ∀ t ∈ U, 0 < (u t * H t * (u t)ᴴ).det := fun t ht =>
    ((hH t ht).mul_mul_conjTranspose_same (Matrix.vecMul_injective_iff.2 (hli t ht))).det_pos
  have hre : ∀ t ∈ U, 0 < (u t * H t * (u t)ᴴ).det.re := fun t ht => (Complex.pos_iff.1 (hpos t ht)).1
  refine isPsh_of_tangent ?_ fun t0 ht0 => ?_
  · have := ((hu.real.mul (herm_smooth hP hK he)).mul hu.real.ct).det.continuousOn
    exact (Complex.continuous_re.comp_continuousOn this).log fun t ht => (hre t ht).ne'
  obtain ⟨V, G, C, hVo, htV, hVU, hG, hG0, hGC, hC⟩ := local_frame hU hP hK he ht0
  have hF : MS ℂ V (fun t => u t * G t * H t0 * (u t0)ᴴ) :=
    ((((hu.mono hVU).mul hG).mul (MS.const _))).mul (MS.const _)
  have hW : IsOpen (V ∩ (fun t => (u t * G t * H t0 * (u t0)ᴴ).det) ⁻¹' {0}ᶜ) :=
    hF.det.continuousOn.isOpen_inter_preimage hVo isOpen_compl_singleton
  have hd0 := hre t0 ht0
  refine ⟨_, fun t => (u t * G t * H t0 * (u t0)ᴴ).det, -log (u t0 * H t0 * (u t0)ᴴ).det.re, hW, ⟨htV, ?_⟩,
    (hF.det.differentiableOn (by simp)).mono Set.inter_subset_left, fun t ht => ht.2, fun t ht => ?_, ?_⟩
  · simpa [hG0] using (hpos t0 ht0).ne'
  · have htU := hVU ht.1
    have h1 := Formalism.DivisionValues.determinant_cauchy_schwarz g k (H t0) (hH t0 ht0) (u t * G t) (u t0)
    have h2 := sandwich (P t) (H t) (u t * G t * C)
    have h3 : u t * G t * C * P t = u t := by
      rw [Matrix.mul_assoc (u t), Matrix.mul_assoc (u t), hGC t ht.1, Matrix.mul_one]
    have h4 : u t * G t * C * K * (u t * G t * C)ᴴ = u t * G t * H t0 * (u t * G t)ᴴ := by
      rw [← hC, conjTranspose_mul (u t * G t) C]
      simp only [Matrix.mul_assoc]
    rw [he t htU, h3, h4] at h2
    have h5 := Formalism.DivisionValues.det_le_det_add ((hH t0 ht0).posSemidef.mul_mul_conjTranspose_same (u t * G t))
      ((hH t htU).posSemidef.transpose.mul_mul_conjTranspose_same (u t * G t * C * (P t)ᴴᵀ))
    rw [h2, sub_add_cancel, ← h2] at h5
    have h6 := (Complex.le_def.1 h5).1
    have hn : 0 < ‖(u t * G t * H t0 * (u t0)ᴴ).det‖ := norm_pos_iff.2 ht.2
    have h7 := log_le_log (by positivity) (h1.trans (mul_le_mul_of_nonneg_right h6 hd0.le))
    rw [log_pow, log_mul (hre t htU).ne' hd0.ne'] at h7
    push_cast at h7
    linarith
  · have h1 : ‖(u t0 * H t0 * (u t0)ᴴ).det‖ = (u t0 * H t0 * (u t0)ᴴ).det.re :=
      (Complex.re_eq_norm.2 (hpos t0 ht0).le).symm
    simp only [hG0, Matrix.mul_one, h1]
    linarith
end LevelTowerAlt.Sg
