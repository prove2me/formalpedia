-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.QuotUniq.isQuotM_map_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:04:50.319665+00:00
-- url     : https://prove2.me/submissions/127955fa-7765-4f84-9291-314fb3d26212

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_07.hex_16.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuotientInvariantMeasurability_MeasurableAvgS
import Definitions.hex_10.hex_fd.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_QuotUniq
import Theorems.hex_ca.hex_9c.Thm_PI_QuotInvW_inv_mul_of
import Theorems.hex_f3.hex_99.Thm_PI_QuotInvW_measurable_avgS
import Theorems.hex_c0.hex_62.Thm_PI_QuotInvW_measurable_mm_left
import Theorems.hex_54.hex_41.Thm_PI_QuotInvW_measurable_mm_right
import Theorems.hex_c7.hex_87.Thm_PI_QuotInvW_weil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped ENNReal NNReal
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.QuotUniq
open Formalism.QuantumDeterminants Formalism.MainNotions.S
open PI PI.QuotInvW
variable {m : ℕ} {G S : Set (Matrix (Fin m) (Fin m) ℂ)} {μG μS ν ν' : Measure (MtM m)}
namespace Formalism.MainNotions.S.Pv.QuotUniq
theorem _root_.solution (h : QuotientSetting G S μG μS ν) {t : Matrix (Fin m) (Fin m) ℂ} (ht : t ∈ G)
    (hμ : μS.map (fun x : MtM m => fun i j => (t * Matrix.of x * t⁻¹) i j) = μS) :
    IsQuotM μG μS (ν.map (fun x : MtM m => fun i j => (t * Matrix.of x) i j)) := by
  intro f hf
  have : SigmaFinite μS := h.2.2.2.2.1.1
  set L : MtM m → MtM m := fun x => fun i j => (t * Matrix.of x) i j with hLdef
  set C : MtM m → MtM m := fun x => fun i j => (t * Matrix.of x * t⁻¹) i j with hCdef
  have hL : Measurable L := measurable_mm_right (m := m) t
  have hC : Measurable C :=
    (measurable_mm_left (m := m) (t⁻¹ : Matrix (Fin m) (Fin m) ℂ)).comp (measurable_mm_right (m := m) t)
  have hG' : μG.map L = μG := h.2.2.2.1.2.2.2 t ht
  have hinv : t⁻¹ * t = 1 := inv_mul_of h.1 ht
  have hA : Measurable (fun y : MtM m => ∫⁻ s, f (mm s y) ∂μS) := measurable_avgS hf
  have key : ∀ s x : MtM m, L (mm s x) = mm (C s) (L x) := by
    intro s x
    have e : t * Matrix.of s * t⁻¹ * (t * Matrix.of x) = t * (Matrix.of s * Matrix.of x) := by
      rw [Matrix.mul_assoc (t * Matrix.of s) t⁻¹, ← Matrix.mul_assoc t⁻¹ t, hinv, Matrix.one_mul,
        Matrix.mul_assoc]
    funext i j
    change (t * (Matrix.of s * Matrix.of x)) i j = (t * Matrix.of s * t⁻¹ * (t * Matrix.of x)) i j
    rw [e]
  calc ∫⁻ x, f x ∂μG = ∫⁻ x, f x ∂(μG.map L) := by rw [hG']
    _ = ∫⁻ x, f (L x) ∂μG := lintegral_map hf hL
    _ = ∫⁻ x, (∫⁻ s, f (L (mm s x)) ∂μS) ∂ν := weil h (hf.comp hL)
    _ = ∫⁻ x, (∫⁻ s, f (mm s (L x)) ∂μS) ∂ν := by
        refine lintegral_congr fun x => ?_
        calc ∫⁻ s, f (L (mm s x)) ∂μS = ∫⁻ s, f (mm (C s) (L x)) ∂μS := by
              refine lintegral_congr fun s => ?_
              rw [key s x]
          _ = ∫⁻ s, f (mm s (L x)) ∂(μS.map C) :=
              (lintegral_map (hf.comp (measurable_mm_left (L x))) hC).symm
          _ = ∫⁻ s, f (mm s (L x)) ∂μS := by rw [hμ]
    _ = ∫⁻ y, (∫⁻ s, f (mm s y) ∂μS) ∂(ν.map L) := (lintegral_map hA hL).symm
end Formalism.MainNotions.S.Pv.QuotUniq
