-- Prove2me | solution 1 for Formalism.MainNotions.S.integral_coefOn_sq_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:57:50.581134+00:00
-- url     : https://prove2.me/submissions/38394745-baf6-4ba9-872a-f20d7f40b9b3

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_99.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_DvPosC
import Theorems.hex_2d.hex_8c.Thm_Formalism_MainNotions_S_continuous_coefOn_of
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open Formalism Formalism.MainNotions Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.MainNotions.S
theorem _root_.solution {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hU : IsURepOn (UJset ε) σ)
    {w : H} (hw : w ≠ 0) (μ : Measure (Formalism.REAL.UJ ε)) (hμ : μ.IsOpenPosMeasure)
    (hI : Integrable (fun g => ‖coefOn (ε := ε) σ w w g‖ ^ 2) μ) :
    0 < ∫ g, ‖coefOn (ε := ε) σ w w g‖ ^ 2 ∂μ := by
  have hc : Continuous (coefOn (ε := ε) σ w w) := continuous_coefOn_of hU w w
  have hf : Continuous fun g => ‖coefOn (ε := ε) σ w w g‖ ^ 2 := (continuous_norm.comp hc).pow 2
  have h1 : coefOn (ε := ε) σ w w 1 = ⟪w, w⟫_ℂ := by
    show ⟪w, σ (umat (1 : Formalism.REAL.UJ ε)) w⟫_ℂ = ⟪w, w⟫_ℂ
    have hu : umat (1 : Formalism.REAL.UJ ε) = 1 := rfl
    rw [hu, hU.1.1, ContinuousLinearMap.one_apply]
  have hne : (1 : Formalism.REAL.UJ ε) ∈ Function.support fun g => ‖coefOn (ε := ε) σ w w g‖ ^ 2 := by
    rw [Function.mem_support]
    show ‖coefOn (ε := ε) σ w w 1‖ ^ 2 ≠ 0
    rw [h1]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (inner_self_ne_zero.2 hw))
  have hopen : IsOpen (Function.support fun g => ‖coefOn (ε := ε) σ w w g‖ ^ 2) :=
    isOpen_ne_fun hf continuous_const
  rw [integral_pos_iff_support_of_nonneg (fun g => sq_nonneg _) hI]
  exact hopen.measure_pos μ ⟨1, hne⟩
end Formalism.MainNotions.S
