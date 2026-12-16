-- Prove2me | solution 2 for GlobalTheory.TwTopLaw.fin_alg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T18:25:58.538519+00:00
-- url     : https://prove2.me/submissions/d44f8927-0afd-4e2a-9220-2daa1c061733

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_e5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopLevelDatumTransformAtTwistPrimeUnderLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwTopLaw
open Matrix
variable {k K : Type} [CommRing k] [Field K]
theorem _root_.solution {K : Type} [Field K] (a bb x y s1 s2 XA XB c d : K) (hS : s1 * s2 * (XA * XB) = x⁻¹ * y) (k1 : x * a = 1)
    (k2 : y * bb = 1) : a⁻¹ * (XA * XB * c * d) * s1 * s2 = bb⁻¹ * (c * d) := by
  have hx : x ≠ 0 := left_ne_zero_of_mul_eq_one k1
  have hy : y ≠ 0 := left_ne_zero_of_mul_eq_one k2
  have ha : a⁻¹ = x := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one k1)]; exact k1
  have hb : bb⁻¹ = y := by rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ (right_ne_zero_of_mul_eq_one k2)]; exact k2
  rw [ha, hb]
  calc x * (XA * XB * c * d) * s1 * s2 = x * (s1 * s2 * (XA * XB)) * (c * d) := by ring
    _ = y * (c * d) := by rw [hS]; field_simp
