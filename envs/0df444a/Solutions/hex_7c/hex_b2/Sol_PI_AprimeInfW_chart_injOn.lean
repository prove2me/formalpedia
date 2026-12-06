-- Prove2me | solution 1 for PI.AprimeInfW.chart_injOn
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:54.606693+00:00
-- url     : https://prove2.me/submissions/8426ad32-3590-47f3-9ea0-7887ad6e2488

import Mathlib
import Definitions.hex_75.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceCh
import Definitions.hex_09.hex_ee.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PsiInv
import Definitions.hex_5e.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PlaceV
import Theorems.hex_31.hex_14.Thm_P2M_PI_AprimeInfW_exp_neg_mul_exp__8d02173b66db
import Theorems.hex_40.hex_a9.Thm_PI_AprimeInfW_expU_val
import Theorems.hex_3e.hex_34.Thm_PI_AprimeInfW_exp_blk_mul_proj
import Theorems.hex_7d.hex_c3.Thm_PI_AprimeInfW_exp_mul_injOn
import Theorems.hex_e9.hex_38.Thm_PI_AprimeInfW_exp_neg_mul_exp
import Theorems.hex_50.hex_8d.Thm_PI_AprimeInfW_lie_zero_of_cols

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Topology Filter Metric Set Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
open scoped Matrix
variable {n : ℕ}
theorem solution {α β : Type} [Fintype α] [Fintype β] (ε : Fin n → Bool) (S : Finset (Fin n))
    (L₀ : EuclideanSpace ℝ α →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ) (L₁ : EuclideanSpace ℝ β →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)
    (h3 : ∀ z, InCompl ε S (L₀ z)) (h4 : ∀ z, frob (L₀ z) = ‖z‖ ^ 2)
    (h7 : ∀ z, InBlock ε S (L₁ z)) (h8 : ∀ z, frob (L₁ z) = ‖z‖ ^ 2) :
    ∃ r : ℝ, 0 < r ∧ Set.InjOn (fun z : EuclideanSpace ℝ α × EuclideanSpace ℝ β =>
      expU ε (L₀ z.1) * expU ε (L₁ z.2)) (ball 0 r) := by
  set P := Matrix.diagonal (fun k => if k ∈ S then (0 : ℂ) else 1) with hP
  have hz : ∀ {γ : Type} [Fintype γ] (L' : EuclideanSpace ℝ γ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ),
      (∀ z, frob (L' z) = ‖z‖ ^ 2) → ∀ x, L' x = 0 → x = 0 := by
    intro γ _ L' hn x hx
    have := hn x
    rw [hx] at this
    simp only [frob, Matrix.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this.symm)
  obtain ⟨r1, hr1, hi1⟩ := exp_mul_injOn (V := Unit) (LinearMap.pi fun _ => L₀) (fun _ => P) fun x hx =>
    hz L₀ h4 x (lie_zero_of_cols ε S _ (h3 x).1 (h3 x).2 (hx ()))
  obtain ⟨r2, hr2, hi2⟩ := exp_mul_injOn (V := Unit) (LinearMap.pi fun _ => L₁) (fun _ => 1) fun x hx =>
    hz L₁ h8 x (by simpa using hx ())
  refine ⟨min r1 r2, lt_min hr1 hr2, fun z hz' z' hz'' he => ?_⟩
  have hb1 : ∀ p : EuclideanSpace ℝ α × EuclideanSpace ℝ β, p ∈ ball 0 (min r1 r2) → p.1 ∈ ball 0 r1 ∧ p.2 ∈ ball 0 r2 := by
    intro p hp
    rw [mem_ball_zero_iff, Prod.norm_def] at hp
    exact ⟨mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt (hp.trans_le (min_le_left _ _))),
      mem_ball_zero_iff.2 ((le_max_right _ _).trans_lt (hp.trans_le (min_le_right _ _)))⟩

  have hm : NormedSpace.exp (L₀ z.1) * NormedSpace.exp (L₁ z.2) =
      NormedSpace.exp (L₀ z'.1) * NormedSpace.exp (L₁ z'.2) := by
    have := congrArg (fun g : Formalism.REAL.UJ ε => ((g : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) he
    simp only [Subgroup.coe_mul, Units.val_mul] at this
    rwa [expU_val _ _ (h3 z.1).1, expU_val _ _ (h7 z.2).1, expU_val _ _ (h3 z'.1).1,
      expU_val _ _ (h7 z'.2).1] at this
  have hblk : ∀ y, ∀ i j, (i ∉ S ∨ j ∉ S) → (-L₁ y) i j = 0 := fun y i j hij => by
    simp [(h7 y).2 i j hij]
  have hx : z.1 = z'.1 := by
    apply hi1 (hb1 z hz').1 (hb1 z' hz'').1
    funext u
    show NormedSpace.exp (L₀ z.1) * P = NormedSpace.exp (L₀ z'.1) * P
    have e1 : NormedSpace.exp (L₀ z.1) =
        NormedSpace.exp (L₀ z'.1) * NormedSpace.exp (L₁ z'.2) * NormedSpace.exp (-L₁ z.2) := by
      rw [← hm, Matrix.mul_assoc, exp_neg_mul_exp, Matrix.mul_one]
    rw [e1, Matrix.mul_assoc, Matrix.mul_assoc, exp_blk_mul_proj S _ (hblk z.2), exp_blk_mul_proj S _ (h7 z'.2).2]
  have hy : z.2 = z'.2 := by
    apply hi2 (hb1 z hz').2 (hb1 z' hz'').2
    funext u
    show NormedSpace.exp (L₁ z.2) * 1 = NormedSpace.exp (L₁ z'.2) * 1
    rw [hx] at hm
    have := congrArg (fun A => NormedSpace.exp (-L₀ z'.1) * A) hm
    simp only [← Matrix.mul_assoc, exp_neg_mul_exp', Matrix.one_mul] at this
    rw [this]
  exact Prod.ext hx hy
