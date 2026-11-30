-- Prove2me | solution 1 for GlobalTheory.AmpleLocal.reg_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:23:33.622077+00:00
-- url     : https://prove2.me/submissions/0dc4b147-61ba-47aa-8512-ae535e19e3e6

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOneAddKill
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open GlobalTheory GlobalTheory.AmpleLocal
variable {Z : Scheme.{0}}
namespace GlobalTheory.AmpleLocal
theorem _root_.solution {V : Z.Opens} {F : Fn Z} (hF : F ∈ Reg V) (hu : ∀ z ∈ V, IsUnit (F z)) : inv F ∈ Reg V := by
  obtain ⟨a, ha⟩ := hF
  have : IsUnit a := Z.toRingedSpace.isUnit_of_isUnit_germ _ _ fun z hz => by
    have := hu z hz
    rw [← ha z hz] at this
    exact this
  obtain ⟨b, hb⟩ := this.exists_right_inv
  refine ⟨b, fun z hz => ?_⟩
  have e := congrArg (Z.presheaf.germ V z hz).hom hb
  rw [map_mul, map_one, ha] at e
  exact ((Ring.eq_mul_inverse_iff_mul_eq _ _ _ (hu z hz)).2 (by rw [mul_comm, e])).trans (one_mul _)
end GlobalTheory.AmpleLocal
