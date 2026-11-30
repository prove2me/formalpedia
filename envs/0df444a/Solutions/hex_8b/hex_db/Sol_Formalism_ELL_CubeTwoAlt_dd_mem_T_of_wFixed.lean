-- Prove2me | solution 1 for Formalism.ELL.CubeTwoAlt.dd_mem_T_of_wFixed
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T18:41:05.751283+00:00
-- url     : https://prove2.me/submissions/0ed77e1e-1db3-4dbb-9754-348542f7cafd

import Definitions.hex_c3.hex_cd.Def_Formalism_EllipticTorsion_CoeffRing
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
import Definitions.hex_95.hex_41.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_ExistsUnitFactor
import Definitions.hex_9d.hex_27.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSubst
import Definitions.hex_c6.hex_d5.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WSeries
import Definitions.hex_5f.hex_22.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WPoint
import Definitions.hex_fb.hex_92.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_FormalGroupPointsHomDef
import Definitions.hex_e6.hex_64.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_JetsTwo
import Definitions.hex_92.hex_86.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_CubeTwo
import Theorems.hex_30.hex_11.Thm_Formalism_ELL_WeierstrassChordSeries_X_mem_T
import Theorems.hex_42.hex_d6.Thm_Formalism_ELL_WeierstrassChordSeries_constSeries_mem_integralSeries
import Theorems.hex_78.hex_e7.Thm_Formalism_ELL_WeierstrassChordSeries_constantCoeff_chordCoeffCubic
import Theorems.hex_3d.hex_55.Thm_Formalism_ELL_WeierstrassChordSeries_intercept_mem_integralSeries
import Theorems.hex_4f.hex_7e.Thm_Formalism_ELL_WeierstrassChordSeries_inv_mem_integralSeries
import Theorems.hex_1e.hex_62.Thm_Formalism_ELL_WeierstrassChordSeries_lineCoeffCubic_mem
import Theorems.hex_bf.hex_38.Thm_Formalism_ELL_WeierstrassChordSeries_lineCoeffQuadratic_mem
import Theorems.hex_5c.hex_22.Thm_Formalism_ELL_WeierstrassChordSeries_slope_mem_integralSeries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.CubeTwoAlt
open WeierstrassChordSeries
variable {K : Type u} [Field K] {W : WeierstrassCurve K} {w : PowerSeries K}
local notation "cc" => MvPowerSeries.constantCoeff
namespace Formalism.ELL.CubeTwoAlt
theorem _root_.solution (hw : WFixed W w) : dd W w ∈ T W := by
  have h1 : ca W.a₁ ∈ T W := constSeries_mem_integralSeries (by simp)
  have h2 : ca W.a₂ ∈ T W := constSeries_mem_integralSeries (by simp)
  have h3 : ca W.a₃ ∈ T W := constSeries_mem_integralSeries (by simp)
  have h4 : ca W.a₄ ∈ T W := constSeries_mem_integralSeries (by simp)
  have h6 : ca W.a₆ ∈ T W := constSeries_mem_integralSeries (by simp)
  have hl := slope_mem_integralSeries hw
  have hn := intercept_mem_integralSeries hw
  have hC3 : C3 W w ∈ T W := lineCoeffCubic_mem _ h2 h4 h6 hl
  have hC2 : C2 W w ∈ T W := lineCoeffQuadratic_mem _ h1 h2 h3 h4 h6 hl hn
  have hC3i : (C3 W w)⁻¹ ∈ T W :=
    inv_mem_integralSeries hC3 (by rw [constantCoeff_chordCoeffCubic hw]; exact one_ne_zero)
      (by rw [constantCoeff_chordCoeffCubic hw, inv_one]; exact Subalgebra.one_mem _)
  have hz3 : z3 W w ∈ T W :=
    (T W).sub_mem ((T W).sub_mem ((T W).neg_mem (X_mem_T 0)) (X_mem_T 1)) ((T W).mul_mem hC2 hC3i)
  have hw3 : w3 W w ∈ T W := (T W).add_mem ((T W).mul_mem hl hz3) hn
  exact (T W).add_mem ((T W).add_mem ((T W).neg_mem (T W).one_mem) ((T W).mul_mem h1 hz3))
      ((T W).mul_mem h3 hw3)
end Formalism.ELL.CubeTwoAlt
