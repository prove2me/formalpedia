-- Prove2me | solution 1 for holR_scale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:27:09.051747+00:00
-- url     : https://prove2.me/submissions/8b567486-9766-43da-a7dd-05532cec0aac

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_23.hex_14.Thm_coefRad_scale
public import Theorems.hex_64.hex_29.Thm_differentiableOn_scale
public import Theorems.hex_ee.hex_b7.Thm_IsBesselSol_mono
public import Theorems.hex_b6.hex_aa.Thm_IsHelmholtzOn_mono
public import Theorems.hex_6b.hex_c7.Thm_continuousOn_coefRad
public import Theorems.hex_cf.hex_4e.Thm_eqOn_of_linear_ode_Icc
public import Theorems.hex_c7.hex_76.Thm_holR_spec
public import Theorems.hex_0f.hex_d0.Thm_seg_mem_ball


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    holR (fun z => G ((s : ℂ) * z)) k r = holR G k (s * r) := by
  have hGs := differentiableOn_scale hG hs0 hs1
  obtain ⟨h0s, hds⟩ := holR_spec k isOpen_ball hGs seg_mem_ball
  obtain ⟨h0, hd⟩ := holR_spec k isOpen_ball hG seg_mem_ball
  have hmaps : MapsTo (fun t : ℝ => s * t) (Ico (0 : ℝ) 1) (Ico (0 : ℝ) 1) := fun t ht =>
    ⟨mul_nonneg hs0 ht.1, lt_of_le_of_lt (mul_le_of_le_one_left ht.1 hs1) ht.2⟩
  have hV : ∀ t ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t => holR G k (s * t))
      (coefRad (fun z => G ((s : ℂ) * z)) k t * holR G k (s * t)) (Ico 0 1) t := by
    intro t ht
    have h1 := (hd (s * t) (hmaps ht)).scomp t
      ((hasDerivWithinAt_id t (Ico 0 1)).const_mul s) hmaps
    refine (fun {f₁ f₂ d₁ d₂ s' x} (ef : f₁ = f₂) (ed : d₁ = d₂) (h : HasDerivWithinAt f₂ d₂ s' x) =>
      (by subst ef; subst ed; exact h : HasDerivWithinAt f₁ d₁ s' x)) ?_ ?_ h1
    · funext x; rfl
    · rw [coefRad_scale]
      apply ContinuousLinearMap.ext
      intro x
      simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, mul_one]
      exact (RCLike.real_smul_eq_coe_smul (K := ℂ) (E := L2N) s _).symm
  have hsub : Icc 0 r ⊆ Ico (0 : ℝ) 1 := Icc_subset_Ico_right hr.2
  have heq := eqOn_of_linear_ode_Icc
    ((continuousOn_coefRad k isOpen_ball hGs seg_mem_ball).mono hsub)
    (fun t ht => (hds t (hsub ht)).mono hsub) (fun t ht => (hV t (hsub ht)).mono hsub)
    (by simp [h0s, h0]) (⟨hr.1, le_rfl⟩ : r ∈ Icc 0 r)
  exact heq
