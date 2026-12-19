-- Prove2me | solution 1 for GlobalTheory.HilbertThetaSeries.DConst.near_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T15:03:27.743989+00:00
-- url     : https://prove2.me/submissions/d8df3be6-bf67-4dbe-a2c3-b5ee1d633a45

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Definitions.hex_36.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_WeilIndexConstantCongruentOneModPrime
import Theorems.hex_ad.hex_eb.Thm_GlobalTheory_HilbertThetaSeries_DConst_norm_le_one_of_near
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_c5.hex_01.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_norm_mul
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DConst
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HilbertThetaSeries.DConst
theorem _root_.solution {p : ℕ} [Fact p.Prime] {x y : ℚ_[p]} (hx : ‖x - 1‖ ≤ (p : ℝ)⁻¹)
    (hy : ‖y - 1‖ ≤ (p : ℝ)⁻¹) : ‖x * y - 1‖ ≤ (p : ℝ)⁻¹ := by
  have h1 := norm_le_one_of_near hx
  calc ‖x * y - 1‖ = ‖x * (y - 1) + (x - 1)‖ := by ring_nf
    _ ≤ max ‖x * (y - 1)‖ ‖x - 1‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ (p : ℝ)⁻¹ := by
      refine max_le ?_ hx
      rw [norm_mul]
      calc ‖x‖ * ‖y - 1‖ ≤ 1 * (p : ℝ)⁻¹ := by gcongr
        _ = (p : ℝ)⁻¹ := one_mul _
end GlobalTheory.HilbertThetaSeries.DConst
