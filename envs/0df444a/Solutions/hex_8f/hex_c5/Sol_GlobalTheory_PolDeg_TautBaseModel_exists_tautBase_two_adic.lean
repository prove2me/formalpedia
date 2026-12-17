-- Prove2me | solution 1 for GlobalTheory.PolDeg.TautBaseModel.exists_tautBase_two_adic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:07:54.650536+00:00
-- url     : https://prove2.me/submissions/2656a6e5-85b6-4d8e-b210-5246123315c4

import Mathlib
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_06.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerFactor
import Definitions.hex_f6.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotExistsDataOfNotSymm
import Theorems.hex_c6.hex_be.Thm_GlobalTheory_PolDeg_TautBaseModel_exists_tautBase_curve

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg GlobalTheory.PolDeg.TautBaseModel
namespace GlobalTheory.PolDeg.TautBaseModel
theorem _root_.solution : ∃ T : TautBase ℤ ℤ_[2], T.g = 1 ∧ T.r = 1 ∧ (∀ t : T.M.L.Gen, ¬ t.IsGen) ∧
    ∃ a, T.c₀ a ≠ 1 := by
  have h : IsUnit (37 : ℤ_[2]) := by
    have := (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 37)).2 (by norm_num)
    exact PadicInt.isUnit_iff.2 (by exact_mod_cast this)
  obtain ⟨T, -, h⟩ := exists_tautBase_curve (Int.castRingHom ℤ_[2]) h
  exact ⟨T, h⟩
end GlobalTheory.PolDeg.TautBaseModel
