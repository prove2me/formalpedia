-- Prove2me | solution 1 for RoughSurfaceScattering.upper_lp_trace_rep
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T04:30:08.474796+00:00
-- url     : https://prove2.me/submissions/a8cf9442-f76d-4f70-a87f-324ee6532538
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_0b.hex_5b.Thm_RoughSurfaceScattering_Gimp_upper_halfplane_rep
import Theorems.hex_ee.hex_75.Thm_RoughSurfaceScattering_upper_lp_fubini_integrable

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace LTRF

lemma swap_rep (A : ℝ → ℂ) (L : ℝ → ℝ → ℂ) (B : ℝ → ℂ)
    (hK : ∀ s, B s = 2 * ∫ t, A t * L t s)
    (hI : Integrable (fun p : ℝ × ℝ => A p.2 * L p.2 p.1) (volume.prod volume)) :
    ∫ s, B s = 2 * ∫ t, A t * ∫ s, L t s ∧
      Integrable (fun t => A t * ∫ s, L t s) := by
  have hI' : Integrable (Function.uncurry fun s t => A t * L t s) (volume.prod volume) := hI
  have e : (fun t => A t * ∫ s, L t s) = fun t => ∫ s, A t * L t s := by
    funext t; exact (integral_const_mul _ _).symm
  refine ⟨?_, ?_⟩
  · calc ∫ s, B s = ∫ s, 2 * ∫ t, A t * L t s := by simp_rw [hK]
      _ = 2 * ∫ s, ∫ t, A t * L t s := integral_const_mul _ _
      _ = 2 * ∫ t, ∫ s, A t * L t s := by rw [integral_integral_swap hI']
      _ = 2 * ∫ t, A t * ∫ s, L t s := by rw [e]
  · rw [e]; exact hI.integral_prod_right

end LTRF

theorem solution (f : ℝ → ℝ) (hf : IsBC1Alpha 1 f) (kp : ℝ) (hkp : 0 < kp)
    (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hm : ℝ) (hhm : hm < finf f) (φ ψ : ℝ → ℂ)
    (hφ : IsBC1AlphaGam f α φ) (hψ : IsBC0AlphaGam f α ψ) (h : ℝ) (hh : fsup f < h) :
    ∀ x ∈ Uplus h, doubleLayer f kp hm 1 φ x + singleLayer f kp hm 1 ψ x =
      2 * ∫ t, dPhi_dy2 kp x (pt t h) *
        (doubleLayer f kp hm 1 φ (pt t h) + singleLayer f kp hm 1 ψ (pt t h)) := by
  intro x hx
  have hx' : h < x 1 := hx
  have hfs : ∀ s, hm < (gpt f s) 1 ∧ (gpt f s) 1 < h := by
    intro s
    obtain ⟨-, -, ⟨C, hC⟩, -, -⟩ := hf
    have h1 : finf f ≤ f s :=
      ciInf_le ⟨-C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ s
    have h2 : f s ≤ fsup f :=
      le_ciSup ⟨C, by rintro _ ⟨s, rfl⟩; have := hC s; rw [abs_le] at this; linarith⟩ s
    have e : (gpt f s) 1 = f s := by simp [gpt, pt]
    rw [e]; constructor <;> linarith
  obtain ⟨iS, iD⟩ := upper_lp_fubini_integrable f hf kp hkp α hα0 hα1 hm hhm φ ψ hφ hψ h hh x hx'
  have KS := LTRF.swap_rep (fun t => dPhi_dy2 kp x (pt t h))
    (fun t s => Gimp kp hm 1 (pt t h) (gpt f s) * ψ s * (arcDen f s : ℂ))
    (fun s => Gimp kp hm 1 x (gpt f s) * ψ s * (arcDen f s : ℂ)) (fun s => by
      obtain ⟨r1, -⟩ := Gimp_upper_halfplane_rep kp hkp hm h (gpt f s) (hfs s).1 (hfs s).2 x hx'
      show _ = 2 * ∫ t, dPhi_dy2 kp x (pt t h) * (Gimp kp hm 1 (pt t h) (gpt f s) * ψ s * (arcDen f s : ℂ))
      rw [r1, mul_assoc, mul_assoc, ← integral_mul_const]
      congr 2; funext t; ring) iS
  have KD := LTRF.swap_rep (fun t => dPhi_dy2 kp x (pt t h))
    (fun t s => fderiv ℝ (fun y => Gimp kp hm 1 (pt t h) y) (gpt f s) (normalUp f s) * φ s *
      (arcDen f s : ℂ))
    (fun s => fderiv ℝ (fun y => Gimp kp hm 1 x y) (gpt f s) (normalUp f s) * φ s *
      (arcDen f s : ℂ)) (fun s => by
      obtain ⟨-, r2⟩ := Gimp_upper_halfplane_rep kp hkp hm h (gpt f s) (hfs s).1 (hfs s).2 x hx'
      show _ = 2 * ∫ t, dPhi_dy2 kp x (pt t h) * (fderiv ℝ (fun y => Gimp kp hm 1 (pt t h) y) (gpt f s) (normalUp f s) * φ s * (arcDen f s : ℂ))
      rw [r2, mul_assoc, mul_assoc, ← integral_mul_const]
      congr 2; funext t; ring) iD
  unfold doubleLayer singleLayer
  rw [KD.1, KS.1, ← mul_add, ← integral_add KD.2 KS.2]
  congr 2; funext t; ring
