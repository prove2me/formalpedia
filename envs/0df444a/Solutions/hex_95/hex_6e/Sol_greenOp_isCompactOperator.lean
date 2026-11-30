-- Prove2me | solution 1 for greenOp_isCompactOperator
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:21:23.416642+00:00
-- url     : https://prove2.me/submissions/1b0b87a5-9494-4abb-bcde-5c60fdaf6a56

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_56.hex_7c.Thm_greenPotD_equicont
public import Theorems.hex_ff.hex_d2.Thm_weightMapLin_bound
public import Theorems.hex_e5.hex_fa.Thm_greenOp_apply


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution (ha : Measurable a) (hA : ∀ η ∈ ball (0 : ℂ) 1, |a η| ≤ A) :
    IsCompactOperator (greenOp ha hA) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 (mem_ball_self one_pos))
  set h : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) → ℂ → ℝ := fun f η => a η * f η
  have hh : ∀ f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)), MemLp (h f) 2 (volume.restrict (ball (0 : ℂ) 1)) := fun f => memLp_mul_weight ha hA (Lp.memLp f)
  have hhB : ∀ f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)), ‖f‖ ≤ 1 → ∫ η in ball (0 : ℂ) 1, h f η ^ 2 ≤ A ^ 2 := by
    intro f hf
    refine (integral_sq_mul_weight_le hA (Lp.memLp f)).trans ?_
    rw [← norm_Lp_sq_eq]
    have : ‖f‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f]
    nlinarith [sq_nonneg A]
  -- the Green potentials as continuous functions on the closed disk
  have hcont : ∀ f : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)),
      Continuous fun x : closedBall (0 : ℂ) 1 => greenPotD (h f) x := by
    intro f
    rw [Metric.continuous_iff]
    intro x₀ ε hε
    obtain ⟨δ, hδ, H⟩ := greenPotD_equicont (mem_closedBall_zero_iff.1 x₀.2) hε
      (Real.sqrt_nonneg (∫ η in ball (0 : ℂ) 1, h f η ^ 2))
    refine ⟨δ, hδ, fun x hx => ?_⟩
    rw [Real.dist_eq]
    have hx' : ‖(x : ℂ) - (x₀ : ℂ)‖ < δ := by
      simpa only [Subtype.dist_eq, dist_eq_norm] using hx
    exact H x (mem_closedBall_zero_iff.1 x.2) hx' (h f) (hh f)
      (Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)).ge
  set P : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1)) → BoundedContinuousFunction (closedBall (0 : ℂ) 1) ℝ := fun f =>
    BoundedContinuousFunction.mkOfCompact ⟨_, hcont f⟩
  have hP : ∀ f x, P f x = greenPotD (h f) x := fun _ _ => rfl
  set S := P '' closedBall (0 : Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 1))) 1
  have hS : IsCompact (closure S) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 (√greenL2Const * A))
      (isCompact_closedBall _ _) S ?_ ?_
    · rintro _ x ⟨f, hf, rfl⟩
      rw [mem_closedBall_zero_iff, hP, Real.norm_eq_abs]
      refine (abs_greenPotD_le (hh f) (mem_closedBall_zero_iff.1 x.2)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      rw [show A = √(A ^ 2) by rw [Real.sqrt_sq hA0]]
      exact Real.sqrt_le_sqrt (hhB f (mem_closedBall_zero_iff.1 hf))
    · intro x₀
      rw [Metric.equicontinuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, H⟩ := greenPotD_equicont (mem_closedBall_zero_iff.1 x₀.2) hε hA0
      refine ⟨δ, hδ, fun x hx i => ?_⟩
      obtain ⟨_, ⟨f, hf, rfl⟩⟩ := i
      rw [Real.dist_eq, abs_sub_comm]
      have hx' : ‖(x : ℂ) - (x₀ : ℂ)‖ < δ := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using hx
      exact H x (mem_closedBall_zero_iff.1 x.2) hx' (h f) (hh f)
        (hhB f (mem_closedBall_zero_iff.1 hf))
  set Q := weightMapLin ha hA
  have hQc : Continuous Q := by
    dsimp [Q]
    refine Continuous.congr
      ((weightMapLin ha hA).mkContinuous _ (weightMapLin_bound ha hA)).continuous ?_
    intro x
    rfl
  have hTQP : ∀ f, greenOp ha hA f = Q (P f) := by
    intro f
    refine Lp.ext ?_
    filter_upwards [greenOp_apply ha hA f, (memLp_weight_extDisk ha hA (P f)).coeFn_toLp,
      ae_restrict_mem measurableSet_ball] with z h1 h2 h3
    change _ = ((memLp_weight_extDisk ha hA (P f)).toLp _ : ℂ → ℝ) z
    rw [h1, h2]
    simp [greenOpFun, extDisk, ball_subset_closedBall h3, hP, h]
  rw [isCompactOperator_iff_exists_mem_nhds_image_subset_compact]
  refine ⟨closedBall 0 1, closedBall_mem_nhds 0 one_pos, Q '' closure S, hS.image hQc, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨P f, subset_closure ⟨f, hf, rfl⟩, (hTQP f).symm⟩
