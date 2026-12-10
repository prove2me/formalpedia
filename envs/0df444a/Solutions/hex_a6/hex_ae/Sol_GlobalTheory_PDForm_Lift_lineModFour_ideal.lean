-- Prove2me | solution 1 for GlobalTheory.PDForm.Lift.lineModFour_ideal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T08:48:44.080186+00:00
-- url     : https://prove2.me/submissions/0f190b08-46b4-41d2-acaa-cb283ea34144

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA
open GlobalTheory GlobalTheory.PDForm
open GlobalTheory.SmoothLift
open Polynomial
namespace GlobalTheory.PDForm
namespace Lift
theorem _root_.solution : (Lift.lineModFour.L.obj Inhab.wholeLine).J ≠ ⊥ ∧
    (Lift.lineModFour.L.obj Inhab.wholeLine).J ≠ ⊤ := by
  have h2 : algebraMap Data.lineModFour.R (Sec Data.lineModFour.s Inhab.wholeLine.unop.1) 2 ≠ 0 := by
    intro h0
    rw [map_ofNat] at h0
    have h1 : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ZMod 4)))).hom.hom 2 =
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (ZMod 4)))).hom.hom 0 := congrArg _ h0
    rw [map_ofNat, map_zero] at h1
    have h3 : (2 : Polynomial (ZMod 4)) ≠ 0 := by
      rw [← map_ofNat Polynomial.C 2, Ne, Polynomial.C_eq_zero]
      decide
    exact h3 h1
  have hJ : (Lift.lineModFour.L.obj Inhab.wholeLine).J =
      Ideal.span {algebraMap Data.lineModFour.R (Sec Data.lineModFour.s Inhab.wholeLine.unop.1) 2} := by
    show Ideal.map (algebraMap Data.lineModFour.R _) Data.lineModFour.I = _
    rw [show Data.lineModFour.I = Ideal.span {(2 : Data.lineModFour.R)} from rfl, Ideal.map_span,
      Set.image_singleton]
  have h4 : algebraMap Data.lineModFour.R (Sec Data.lineModFour.s Inhab.wholeLine.unop.1) 2 *
      algebraMap Data.lineModFour.R (Sec Data.lineModFour.s Inhab.wholeLine.unop.1) 2 = 0 := by
    rw [← map_mul, show (2 : Data.lineModFour.R) * 2 = 0 from (by decide : (2 : ZMod 4) * 2 = 0),
      map_zero]
  rw [hJ]
  exact ⟨fun hb ↦ h2 (Ideal.span_singleton_eq_bot.mp hb),
    fun ht ↦ h2 ((Ideal.span_singleton_eq_top.mp ht).mul_left_eq_zero.mp h4)⟩
end Lift
end GlobalTheory.PDForm
