-- Prove2me | solution 1 for PI.HwFix.Line.spec_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:36.124144+00:00
-- url     : https://prove2.me/submissions/620513a4-d342-462c-883c-5dd922b15d2d

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_5e.hex_b2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwIrred
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Theorems.hex_1a.hex_77.Thm_PI_HwFix_Line_spec_mem
import Theorems.hex_0a.hex_37.Thm_PI_HwFix_Line_spec_blockAct
import Theorems.hex_65.hex_7a.Thm_PI_HwFix_Line_detTwK_uni
import Theorems.hex_0c.hex_b0.Thm_PI_HwFix_Line_rhoK_val
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_95.hex_a3.Thm_PI_WGB_det_unitri_A
import Theorems.hex_81.hex_c3.Thm_highest_weight_irreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open PI PI.HwFix PI.HwFix.Line
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix
variable {ι : Type} [Fintype ι] {n : ℕ}
namespace PI.HwFix.Line
theorem _root_.solution [DecidableEq ι] (lam : ι → DomWeight n) (v : VV ℂ lam)
    (hv : ∀ g : ι → GL (Fin n) ℂ, MtwUni g → rhoK lam g v = v) (τ : ι) (y : ι × Fin n × Fin n → ℂ) :
    ∃ c : ℂ, spec τ y v.1 = c • extremal ℂ n (lam τ) := by
  apply (highest_weight_irreducible n (lam τ)).2.2 _ (spec_mem lam τ y v)
  intro h hl hd
  let g : ι → GL (Fin n) ℂ := Function.update 1 τ h
  have hg : MtwUni g := by
    intro σ
    by_cases hσ : σ = τ
    · subst hσ
      simp only [g, Function.update_self]
      exact ⟨hl, hd⟩
    · simp only [g, Function.update_of_ne hσ, Pi.one_apply, Units.val_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij).symm, fun i => Matrix.one_apply_eq i⟩
  have h1 := congrArg Subtype.val (hv g hg)
  rw [rhoK_val, detTwK_uni lam g hg, one_smul] at h1
  unfold sqAct
  rw [detPow, PI.WGB.det_unitri_A n h hl hd, one_zpow, Units.val_one, one_smul]
  conv_rhs => rw [← h1]
  unfold trAct
  rw [spec_blockAct τ y _ (fun σ hσ => by simp [g, Function.update_of_ne hσ])]
  simp [g]
end PI.HwFix.Line
