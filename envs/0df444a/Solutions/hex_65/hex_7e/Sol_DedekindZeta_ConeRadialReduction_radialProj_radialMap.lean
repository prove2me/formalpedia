-- Prove2me | solution 1 for DedekindZeta.ConeRadialReduction.radialProj_radialMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-23T01:42:29.907395+00:00
-- url     : https://prove2.me/submissions/d163514d-a814-44d3-961c-36047942430f

import Mathlib
import Definitions.hex_08.hex_b6.Def_DedekindZeta_Statements
import Definitions.hex_1f.hex_46.Def_DedekindZeta_MellinPrinciple
import Definitions.hex_7d.hex_01.Def_DedekindZeta_GammaIntegral
import Definitions.hex_9b.hex_ac.Def_DedekindZeta_ConeRadialReduction
import Theorems.hex_e1.hex_f8.Thm_DedekindZeta_ConeRadialReduction_norm_radialMap
import Theorems.hex_8c.hex_50.Thm_DedekindZeta_ConeRadialReduction_radialMap_radialMap

set_option autoImplicit true
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory Module
open scoped Real ENNReal nonZeroDivisors
open DedekindZeta DedekindZeta.ConeRadialReduction
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace DedekindZeta.ConeRadialReduction
theorem _root_.solution {t : ℝ} (ht : 0 < t) (x : mixedSpace K) :
    radialProj K (radialMap K t x) = radialProj K x := by
  rw [radialProj, norm_radialMap t ht x,
    radialMap_radialMap _ t
      (inv_nonneg.mpr (mul_nonneg ht.le (mixedEmbedding.norm_nonneg x))) ht.le,
    radialProj]
  congr 1
  rw [mul_comm ((t * mixedEmbedding.norm x)⁻¹) t, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ ht.ne', one_mul]
end DedekindZeta.ConeRadialReduction
