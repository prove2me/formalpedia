-- Prove2me | solution 1 for highest_weight_fixed_line
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:00:09.736531+00:00
-- url     : https://prove2.me/submissions/1387f975-556e-4d45-85d5-0cf76202da91

import Mathlib
import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_a4.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedLine_HwFixedLineMain
import Definitions.hex_41.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HwFixLine
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_65.hex_7a.Thm_PI_HwFix_Line_detTwK_uni
import Theorems.hex_0c.hex_b0.Thm_PI_HwFix_Line_rhoK_val
import Theorems.hex_0a.hex_37.Thm_PI_HwFix_Line_spec_blockAct
import Theorems.hex_1a.hex_77.Thm_PI_HwFix_Line_spec_mem
import Theorems.hex_d3.hex_b4.Thm_PI_HwFix_Line_spec_ten
import Theorems.hex_91.hex_6e.Thm_PI_HwFix_Line_vanish_of
import Theorems.hex_95.hex_a3.Thm_PI_WGB_det_unitri_A
import Theorems.hex_81.hex_c3.Thm_highest_weight_irreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.HwFix PI.HwFix.Line Formalism.BasicNotions Formalism.L2.DIV MvPolynomial
open scoped Matrix

theorem solution : PI.HwFix.HwFixedLine := by
  have spec_fixed {ι : Type} [Fintype ι] {n : ℕ} [DecidableEq ι] (lam : ι → DomWeight n) (v : VV ℂ lam)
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
  intro ι _ n lam v hv
  classical
  let e : ι → MvPolynomial (Fin n × Fin n) ℂ := fun τ => extremal ℂ n (lam τ)
  have hne : ∀ τ, ∃ z, eval z (e τ) ≠ 0 := by
    intro τ
    by_contra hc0
    have hc : ∀ z, eval z (e τ) = 0 := fun z => by
      by_contra h
      exact hc0 ⟨z, h⟩
    exact Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl (lam τ).natW (MvPolynomial.funext fun z => by simpa [e, extremal] using hc z)
  choose p hp using hne
  have hten : eval (fun v => p v.1 v.2) (ten e) = ∏ τ, eval (p τ) (e τ) := by
    unfold ten
    rw [map_prod]
    refine Finset.prod_congr rfl fun τ _ => ?_
    unfold Formalism.GradedWeylDivisibility.blockEmb
    rw [eval_rename]
    rfl
  have hten0 : eval (fun v => p v.1 v.2) (ten e) ≠ 0 := by
    rw [hten]
    exact Finset.prod_ne_zero_iff.mpr fun τ _ => hp τ
  let c : ℂ := eval (fun v => p v.1 v.2) v.1 / eval (fun v => p v.1 v.2) (ten e)
  refine ⟨c, ?_⟩
  have hQ : v.1 - c • ten e = 0 := by
    apply vanish_of e p hp
    · intro τ y
      obtain ⟨c1, h1⟩ := spec_fixed lam v hv τ y
      obtain ⟨c2, h2⟩ := spec_ten τ y e
      refine ⟨c1 - c * c2, ?_⟩
      rw [map_sub, map_smul, h1, h2, smul_smul, sub_smul]
    · rw [map_sub, MvPolynomial.smul_eval]
      simp only [c]
      rw [div_mul_cancel₀ _ hten0, sub_self]
  apply Subtype.ext
  rw [Submodule.coe_smul]
  exact sub_eq_zero.mp hQ
