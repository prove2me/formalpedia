-- Prove2me | solution 1 for DedekindZeta.ConeRadialReduction.mapsTo_radialMap_closure_normEqOneSurface
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:40:46.60257+00:00
-- url     : https://prove2.me/submissions/a69494ce-604f-43db-9f6a-7220b37746f6

import Mathlib
import Definitions.hex_08.hex_b6.Def_DedekindZeta_Statements
import Definitions.hex_1f.hex_46.Def_DedekindZeta_MellinPrinciple
import Definitions.hex_7d.hex_01.Def_DedekindZeta_GammaIntegral
import Definitions.hex_9b.hex_ac.Def_DedekindZeta_ConeRadialReduction
import Theorems.hex_e5.hex_79.Thm_DedekindZeta_ConeRadialReduction_mem_normEqOneSurface
import Theorems.hex_e1.hex_f8.Thm_DedekindZeta_ConeRadialReduction_norm_radialMap
import Theorems.hex_29.hex_ac.Thm_DedekindZeta_ConeRadialReduction_closure_normEqOneSurface_subset
import Theorems.hex_f1.hex_5f.Thm_DedekindZeta_Theta_gaussVSchwartz_apply
import Theorems.hex_3d.hex_97.Thm_DedekindZeta_Theta_mixedGaussianSchwartz_apply
attribute [local simp] DedekindZeta.Theta.gaussVSchwartz_apply
attribute [local simp] DedekindZeta.Theta.mixedGaussianSchwartz_apply


attribute [local simp] DedekindZeta.ConeRadialReduction.mem_normEqOneSurface

set_option autoImplicit true
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory Module
open scoped Real ENNReal nonZeroDivisors
open DedekindZeta DedekindZeta.ConeRadialReduction
variable (K : Type*) [Field K] [NumberField K]
variable {K}
variable (K)
namespace DedekindZeta.ConeRadialReduction
theorem _root_.solution (r : ℝ) (hr : 0 < r) :
    Set.MapsTo (radialMap K r) (closure (normEqOneSurface K))
      {x : mixedSpace K | mixedEmbedding.norm x ≠ 0} := by
  intro x hx
  have hx1 : mixedEmbedding.norm x = 1 := closure_normEqOneSurface_subset K hx
  simp only [Set.mem_setOf_eq, norm_radialMap r hr x, hx1, mul_one]
  exact hr.ne'
end DedekindZeta.ConeRadialReduction
