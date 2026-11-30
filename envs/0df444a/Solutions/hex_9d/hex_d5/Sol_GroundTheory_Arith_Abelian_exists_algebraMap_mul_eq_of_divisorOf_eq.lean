-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_algebraMap_mul_eq_of_divisorOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:13:02.679158+00:00
-- url     : https://prove2.me/submissions/ff4c07c1-476b-42ee-a80d-ecb5646e35df

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_0d.hex_d2.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KernelCard
import Definitions.hex_e4.hex_fc.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisionPoints
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Theorems.hex_a8.hex_e6.Thm_GroundTheory_Arith_Abelian_exists_algebraMap_eq_of_divisorOf_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IsDedekindDomain WithZero
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
local notation "ι" => algebraMap F W.toAffine.FunctionField
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {f g : W.toAffine.FunctionField} (hf : f ≠ 0)
    (hg : g ≠ 0) (h : divisorOf W f = divisorOf W g) : ∃ c : F, c ≠ 0 ∧ ι c * f = g := by
  have hq : g / f ≠ 0 := div_ne_zero hg hf
  have hd : divisorOf W (g / f) = 0 := by
    have := divisorOf_mul W hq hf
    rw [div_mul_cancel₀ g hf, h] at this
    exact add_eq_right.mp this.symm
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_divisorOf_eq_zero W hq hd
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    rw [map_zero] at hc
    exact hq hc.symm
  · rw [hc, div_mul_cancel₀ g hf]
end GroundTheory.Arith.Abelian
