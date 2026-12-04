-- Prove2me | solution 1 for GlobalTheory.KS.Model.matEnd_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:54:39.042489+00:00
-- url     : https://prove2.me/submissions/10819278-2cf5-4919-b5a2-a8ba195e799e

import Mathlib
import Definitions.hex_27.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CircleAsphGNontrivial
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Definitions.hex_2f.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NontrivialOfArtinQE
import Theorems.hex_57.hex_aa.Thm_GlobalTheory_KS_Model_act_zero
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.KS
open GlobalTheory.KS.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.EtC GlobalTheory.UPel.HT
open scoped TensorProduct
variable {S : Scheme.{0}} {O : Type} [Ring O]
namespace GlobalTheory.KS.Model
theorem _root_.solution {A : Over S} [GrpObj A] (act : OActN O A) (m : ℕ) :
    matEnd act (1 : Matrix (Fin m) (Fin m) O) = 𝟙 _ := by
  classical
  unfold matEnd
  refine Pi.hom_ext _ _ fun i => ?_
  rw [Pi.lift_π, Category.id_comp, List.ofFn_eq_map]
  rw [List.prod_map_eq_pow_single i]
  · rw [List.count_finRange, pow_one, Matrix.one_apply_eq, act.one, Category.comp_id]
  · intro j hj _
    rw [Matrix.one_apply_ne' hj, act_zero, comp_one]
end GlobalTheory.KS.Model
