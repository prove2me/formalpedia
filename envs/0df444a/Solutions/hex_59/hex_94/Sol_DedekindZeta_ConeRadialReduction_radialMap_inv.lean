-- Prove2me | solution 1 for DedekindZeta.ConeRadialReduction.radialMap_inv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:43:24.197436+00:00
-- url     : https://prove2.me/submissions/a3af0f81-c4e5-4277-83b5-04f6cd950790

import Mathlib
import Definitions.hex_08.hex_b6.Def_DedekindZeta_Statements
import Definitions.hex_1f.hex_46.Def_DedekindZeta_MellinPrinciple
import Definitions.hex_7d.hex_01.Def_DedekindZeta_GammaIntegral
import Definitions.hex_9b.hex_ac.Def_DedekindZeta_ConeRadialReduction
import Theorems.hex_e5.hex_79.Thm_DedekindZeta_ConeRadialReduction_mem_normEqOneSurface
import Theorems.hex_81.hex_14.Thm_DedekindZeta_ConeRadialReduction_smul_inv_mixedSpace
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
namespace DedekindZeta.ConeRadialReduction
theorem _root_.solution (r : ℝ) (hr : 0 < r) (x : mixedSpace K) :
    radialMap K (1 / r) x⁻¹ = (radialMap K r x)⁻¹ := by
  simp only [radialMap, one_div, Real.inv_rpow hr.le, smul_inv_mixedSpace]
end DedekindZeta.ConeRadialReduction
