-- Prove2me | solution 1 for LiCriterion.XiGrowth.norm_mellin_f_modif_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:10:15.199738+00:00
-- url     : https://prove2.me/submissions/e7a963d8-303d-42a1-b0ad-56836c7f3c57

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_c5.hex_7c.Thm_LiCriterion_XiGrowth_integrand_le_of_mem_Ioc
import Theorems.hex_56.hex_f6.Thm_LiCriterion_XiGrowth_integrand_le_of_mem_Ioi
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution {C p : ℝ} (hC : 0 < C) (hp : 0 < p)
    (hker : ∀ x : ℝ, 1 ≤ x → |evenKernel 0 x - 1| ≤ C * rexp (-(p * x))) (w : ℂ) :
    ‖mellin PR.f_modif w‖ ≤
      C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p))
      + C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) * (2/p) := by
  have hp2 : (0:ℝ) < p/2 := by positivity
  set K₁ := C * rexp (max (3/2 - w.re) 0 * Real.log (max (3/2 - w.re) 0 / p)) with hK1
  set K₂ := C * rexp (max (w.re - 1) 0 * Real.log (max (w.re - 1) 0 / (p/2))) with hK2
  have hK1nn : 0 ≤ K₁ := by rw [hK1]; positivity
  have hK2nn : 0 ≤ K₂ := by rw [hK2]; positivity
  -- integrability of the Mellin integrand, for free from the FE-pair machinery
  have hint : IntegrableOn (fun t : ℝ => (t:ℂ) ^ (w - 1) • PR.f_modif t) (Ioi 0) :=
    (PR.isStrongFEPair_toStrongFEPair.hasMellin w).1
  set F : ℝ → ℝ := fun x => ‖(x:ℂ) ^ (w - 1) • PR.f_modif x‖ with hFdef
  have hFint : IntegrableOn F (Ioi 0) := hint.norm
  have hFint1 : IntegrableOn F (Ioc 0 1) := hFint.mono_set Ioc_subset_Ioi_self
  have hFint2 : IntegrableOn F (Ioi 1) := hFint.mono_set (Ioi_subset_Ioi zero_le_one)
  -- ‖∫‖ ≤ ∫ ‖·‖, then split at 1
  have hstep1 : ‖mellin PR.f_modif w‖ ≤ ∫ x in Ioi (0:ℝ), F x :=
    norm_integral_le_integral_norm _
  have hdisj : Disjoint (Ioc (0:ℝ) 1) (Ioi (1:ℝ)) := by
    rw [Set.disjoint_left]
    intro a ha ha'
    exact absurd (mem_Ioi.1 ha') (not_lt.2 ha.2)
  have hsplit : ∫ x in Ioi (0:ℝ), F x = (∫ x in Ioc (0:ℝ) 1, F x) + ∫ x in Ioi (1:ℝ), F x := by
    rw [← setIntegral_union hdisj measurableSet_Ioi hFint1 hFint2,
      Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  -- the piece over `(0, 1]`
  have hb1 : (∫ x in Ioc (0:ℝ) 1, F x) ≤ K₁ := by
    have hconst : IntegrableOn (fun _ : ℝ => K₁) (Ioc (0:ℝ) 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hmono : (∫ x in Ioc (0:ℝ) 1, F x) ≤ ∫ _x in Ioc (0:ℝ) 1, K₁ :=
      setIntegral_mono_on hFint1 hconst measurableSet_Ioc
        (fun x hx => integrand_le_of_mem_Ioc hC hp hker w hx)
    simpa using hmono
  -- the piece over `(1, ∞)`
  have hb2 : (∫ x in Ioi (1:ℝ), F x) ≤ K₂ * (2/p) := by
    have hexpint : IntegrableOn (fun x : ℝ => rexp (-(p/2 * x))) (Ioi 1) := by
      have := (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => rexp (-u)) 1 hp2).2
        (integrableOn_exp_neg_Ioi (p/2 * 1))
      simpa using this
    have hgint : IntegrableOn (fun x : ℝ => K₂ * rexp (-(p/2 * x))) (Ioi 1) :=
      hexpint.const_mul K₂
    have hmono : (∫ x in Ioi (1:ℝ), F x) ≤ ∫ x in Ioi (1:ℝ), K₂ * rexp (-(p/2 * x)) :=
      setIntegral_mono_on hFint2 hgint measurableSet_Ioi
        (fun x hx => integrand_le_of_mem_Ioi hC hp hker w hx)
    have hcomp : (∫ x in Ioi (1:ℝ), K₂ * rexp (-(p/2 * x))) = K₂ * ((p/2)⁻¹ * rexp (-(p/2))) := by
      rw [integral_const_mul]
      congr 1
      have h := integral_comp_mul_left_Ioi (fun u : ℝ => rexp (-u)) 1 hp2
      rw [mul_one, integral_exp_neg_Ioi, smul_eq_mul] at h
      exact h
    rw [hcomp] at hmono
    refine le_trans hmono ?_
    have hfac : (p/2)⁻¹ * rexp (-(p/2)) ≤ 2/p := by
      have h1 : rexp (-(p/2)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : (0:ℝ) < (p/2)⁻¹ := by positivity
      have h3 : (p/2)⁻¹ * rexp (-(p/2)) ≤ (p/2)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h1 h2.le
      have h4 : (p/2)⁻¹ = 2/p := by field_simp
      linarith [h3, h4 ▸ h3]
    exact mul_le_mul_of_nonneg_left hfac hK2nn
  calc ‖mellin PR.f_modif w‖ ≤ ∫ x in Ioi (0:ℝ), F x := hstep1
    _ = (∫ x in Ioc (0:ℝ) 1, F x) + ∫ x in Ioi (1:ℝ), F x := hsplit
    _ ≤ K₁ + K₂ * (2/p) := add_le_add hb1 hb2
end LiCriterion.XiGrowth
