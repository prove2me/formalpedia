-- Prove2me | solution 1 for GlobalTheory.LBObs.Model.exists_isObU_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:07:02.695492+00:00
-- url     : https://prove2.me/submissions/d99b3aaf-7829-4fa3-899a-a6e597382776

import Mathlib
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
import Definitions.hex_4b.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsOb1NeZero
import Definitions.hex_55.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsObUNeZero
import Theorems.hex_80.hex_12.Thm_GlobalTheory_LBObs_Model_lift_of_isObU_zero
import Theorems.hex_e8.hex_6c.Thm_GlobalTheory_LBObs_Model_exists_isObU
import Theorems.hex_cf.hex_c7.Thm_GlobalTheory_LBObs_Model_red_sq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.Obs.Model
open GlobalTheory GlobalTheory.LBObs GlobalTheory.LBObs.Model
namespace GlobalTheory.LBObs.Model
theorem _root_.solution {R₁ : Type} [CommRing R₁] [Algebra (ZMod 8) R₁] (α : Aug (RingHom.ker red) red R₁) :
    ∃ c, c ≠ 0 ∧ IsObU (cstPre (ZMod.ringHom_surjective red) (SingleObj (ZMod 8)ˣ)) α (fun _ _ a ↦ a) c := by
  obtain ⟨c, hc⟩ := exists_isObU red_sq (ZMod.ringHom_surjective red)
    (cstPre (ZMod.ringHom_surjective red) (SingleObj (ZMod 8)ˣ)) (fun _ _ _ _ _ _ ↦ rfl) α (u := fun _ _ a ↦ a)
    (fun _ _ _ a b ↦ mul_comm (G := ZMod 8) _ _)
  refine ⟨c, ?_, hc⟩
  rintro rfl
  obtain ⟨v, h1, h2⟩ := lift_of_isObU_zero red_sq _ α hc
  let o := SingleObj.star (ZMod 8)ˣ
  let five : (ZMod 8)ˣ := ⟨5, 5, by decide, by decide⟩
  have k : ∀ x y : ZMod 16, red x = 5 → red y = 1 → x * x = y → y * y = y → False := by decide
  have e : five * five = 1 := by decide
  refine k (v o o five) (v o o (1 : (ZMod 8)ˣ)) (h1 o o five) (h1 o o (1 : (ZMod 8)ˣ)) ?_ ?_
  · exact (h2 o o o five five).trans (congrArg (v o o) e)
  · exact (h2 o o o (1 : (ZMod 8)ˣ) (1 : (ZMod 8)ˣ)).trans (congrArg (v o o) (mul_one (1 : (ZMod 8)ˣ)))
end GlobalTheory.LBObs.Model
