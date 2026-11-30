-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_EV_3b4c7e1ea6b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:05.443251+00:00
-- url     : https://prove2.me/submissions/945addf6-dfd8-40ac-bd20-87d40a916d0a

import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Definitions.hex_3c.hex_93.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevI
import Theorems.hex_99.hex_55.Thm_P2M_Formalism_BasicNotions_Examples__NZ_EV_isWH_6cc4cc28691c
import Theorems.hex_39.hex_b8.Thm_P2M_Formalism_BasicNotions_Examples__NZ_coeff_aeval_scale_856f22d3a4d1
import Theorems.hex_4d.hex_54.Thm_P2M_Formalism_BasicNotions_Examples__NZ_prod_tor_ef0e9ff73653
import Theorems.hex_dc.hex_17.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_Gtor_3322a410ac23


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v0 a0) :
    P.subst (Gtor P v0 a0) (EV P) = ((2 : Kf)⁻¹ ^ (LamTot P (v0, a0))) • EV P := by
  ext m
  rw [subst_Gtor, coeff_aeval_scale, prod_tor, coeff_smul, smul_eq_mul]
  by_cases hm : coeff m (EV P) = 0
  · rw [hm, mul_zero, mul_zero]
  · rw [EV_isWH P hm]
end Formalism.BasicNotions.Examples₂.NZ
