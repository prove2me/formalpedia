-- Prove2me | solution 1 for Moise.sphere1_homeomorph_extends_plane
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T12:49:22.115006+00:00
-- url     : https://prove2.me/submissions/4a68190d-5f81-4e8d-8b15-f5f649b930f4

import Mathlib
set_option autoImplicit false
namespace Moise

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev S1 := Metric.sphere (0 : E2) 1

noncomputable def coneExt (f : S1 → S1) (v : E2) : E2 :=
  if hv : v = 0 then 0 else ‖v‖ • (f ⟨‖v‖⁻¹ • v, by
    have : ‖v‖ ≠ 0 := by
      intro h; exact hv (norm_eq_zero.mp h)
    simp [norm_smul, this]⟩).1

theorem coneExt_norm (f : S1 → S1) (v : E2) : ‖coneExt f v‖ = ‖v‖ := by
  unfold coneExt
  split_ifs with h
  · simp [h]
  · have := (f ⟨‖v‖⁻¹ • v, by
      have : ‖v‖ ≠ 0 := fun h' => h (norm_eq_zero.mp h')
      simp [norm_smul, this]⟩).2
    rw [norm_smul]; simp at this; simp [this]

theorem coneExt_cont (f : S1 → S1) (hf : Continuous f) : Continuous (coneExt f) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : v = 0
  · subst hv
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0:E2) hε] with w hw
    have := coneExt_norm f w
    have h0 : coneExt f 0 = 0 := by simp [coneExt]
    rw [h0, dist_zero_right, this]
    simpa using hw
  · have hopen : IsOpen {w : E2 | w ≠ 0} := isOpen_ne
    apply ContinuousOn.continuousAt _ (hopen.mem_nhds hv)
    rw [continuousOn_iff_continuous_restrict]
    have key : (Set.domRestrict {w : E2 | w ≠ 0} (coneExt f)) =
        fun w : {w : E2 | w ≠ 0} => ‖(w:E2)‖ • (f ⟨‖(w:E2)‖⁻¹ • (w:E2), by
          have : ‖(w:E2)‖ ≠ 0 := fun h' => w.2 (norm_eq_zero.mp h')
          simp [norm_smul, this]⟩).1 := by
      funext w
      have hw2 : (w:E2) ≠ 0 := w.2
      simp [Set.domRestrict, coneExt, hw2]
    rw [key]
    have hne : ∀ w : {w : E2 | w ≠ 0}, ‖(w:E2)‖ ≠ 0 := fun w h' => w.2 (norm_eq_zero.mp h')
    have c1 : Continuous fun w : {w : E2 | w ≠ 0} => (⟨‖(w:E2)‖⁻¹ • (w:E2), by
          simp [norm_smul, hne w]⟩ : S1) := by
      apply Continuous.subtype_mk
      exact (continuous_norm.comp continuous_subtype_val).inv₀ hne |>.smul continuous_subtype_val
    exact (continuous_norm.comp continuous_subtype_val).smul
      (continuous_subtype_val.comp (hf.comp c1))

theorem coneExt_comp (f g : S1 → S1) (h : ∀ x, g (f x) = x) (v : E2) :
    coneExt g (coneExt f v) = v := by
  by_cases hv : v = 0
  · subst hv; simp [coneExt]
  · have hn : ‖v‖ ≠ 0 := fun h' => hv (norm_eq_zero.mp h')
    have hw : coneExt f v ≠ 0 := by
      intro h0; have := coneExt_norm f v; rw [h0] at this; simp at this; exact hn this.symm
    have e1 : coneExt f v = ‖v‖ • (f ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn]⟩).1 := by
      simp [coneExt, hv]
    have e2 : ‖(coneExt f v)‖⁻¹ • coneExt f v = (f ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn]⟩).1 := by
      rw [coneExt_norm, e1, smul_smul]; simp [hn]
    have e3 : coneExt g (coneExt f v) = ‖coneExt f v‖ • (g ⟨‖coneExt f v‖⁻¹ • coneExt f v, by
        simp [norm_smul, coneExt_norm, hn]⟩).1 := by
      exact dif_neg hw
    have e4 : (⟨‖coneExt f v‖⁻¹ • coneExt f v, by simp [norm_smul, coneExt_norm, hn]⟩ : S1)
        = f ⟨‖v‖⁻¹ • v, by simp [norm_smul, hn]⟩ := Subtype.ext e2
    rw [e3, e4, h, coneExt_norm, smul_smul]
    simp [hn]

theorem main (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
         Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h x.1 = (ψ x).1 := by
  refine ⟨{ toFun := coneExt ψ
            invFun := coneExt ψ.symm
            left_inv := fun v => coneExt_comp ψ ψ.symm (fun x => ψ.symm_apply_apply x) v
            right_inv := fun v => coneExt_comp ψ.symm ψ (fun x => ψ.apply_symm_apply x) v
            continuous_toFun := coneExt_cont ψ ψ.continuous
            continuous_invFun := coneExt_cont ψ.symm ψ.symm.continuous }, ?_⟩
  intro x
  have hx : x.1 ≠ 0 := by
    intro h; have := x.2; simp [h] at this
  have hn : ‖x.1‖ = 1 := by simpa using x.2
  show coneExt ψ x.1 = _
  unfold coneExt
  rw [dif_neg hx]
  have : (⟨‖x.1‖⁻¹ • x.1, by simp [hn]⟩ : S1) = x := Subtype.ext (by simp [hn])
  rw [this, hn]; simp

end Moise

theorem solution
    (ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ
         Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
      ∀ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h x.1 = (ψ x).1 :=
  Moise.main ψ
