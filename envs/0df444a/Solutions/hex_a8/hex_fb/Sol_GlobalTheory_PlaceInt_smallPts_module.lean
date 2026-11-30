-- Prove2me | solution 1 for GlobalTheory.PlaceInt.smallPts_module
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:03:58.444132+00:00
-- url     : https://prove2.me/submissions/d2313d41-c5ed-4eca-ae20-4a1a7b9cae39

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_5a.hex_22.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AddCharMemValuationSubring
import Definitions.hex_84.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeTrans
import Definitions.hex_24.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MaximalIdealFormalPointsFormModule
import Theorems.hex_ec.hex_c3.Thm_GlobalTheory_PlaceInt_FormalPts_small_one
import Theorems.hex_da.hex_39.Thm_GlobalTheory_PlaceInt_FormalPts_small_two
import Theorems.hex_70.hex_93.Thm_GlobalTheory_PlaceInt_FormalPts_small_evV
import Theorems.hex_0e.hex_38.Thm_GlobalTheory_PlaceInt_FormalPts_addV_comm
import Theorems.hex_2d.hex_a1.Thm_GlobalTheory_PlaceInt_FormalPts_addV_assoc
import Theorems.hex_a0.hex_30.Thm_GlobalTheory_PlaceInt_FormalPts_addV_zero
import Theorems.hex_0e.hex_11.Thm_GlobalTheory_PlaceInt_FormalPts_act_addV
import Theorems.hex_9a.hex_3e.Thm_GlobalTheory_PlaceInt_FormalPts_add_actV
import Theorems.hex_39.hex_f7.Thm_GlobalTheory_PlaceInt_FormalPts_mul_actV
import Theorems.hex_ab.hex_3c.Thm_GlobalTheory_PlaceInt_FormalPts_one_actV
import Theorems.hex_87.hex_e1.Thm_GlobalTheory_PlaceInt_FormalPts_zero_actV
import Theorems.hex_a1.hex_96.Thm_GlobalTheory_PlaceInt_FormalPts_addV_neg_actV
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const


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
open IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
open GlobalTheory GlobalTheory.PlaceInt
open FormalPts
namespace GlobalTheory.PlaceInt
theorem _root_.solution : ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [IsAdicComplete (maximalIdeal V) V] [CharZero V] (d : ℕ) (O : Type) [CommRing O] [StarRing O] (B : FB V d O) (n : ℕ) (x y z : Pt V n d), (∀ i, MvPowerSeries.constantCoeff (x i) ∈ maximalIdeal V) → (∀ i, MvPowerSeries.constantCoeff (y i) ∈ maximalIdeal V) → (∀ i, MvPowerSeries.constantCoeff (z i) ∈ maximalIdeal V) → (∀ i, MvPowerSeries.constantCoeff (addV B.G.F x y i) ∈ maximalIdeal V) ∧ addV B.G.F x y = addV B.G.F y x ∧ addV B.G.F (addV B.G.F x y) z = addV B.G.F x (addV B.G.F y z) ∧ addV B.G.F x 0 = x ∧ addV B.G.F x (compV (B.A.act (-1)) x) = 0 ∧ compV (B.A.act 1) x = x ∧ compV (B.A.act 0) x = 0 ∧ ∀ a b : O, (∀ i, MvPowerSeries.constantCoeff (compV (B.A.act a) x i) ∈ maximalIdeal V) ∧ compV (B.A.act a) (addV B.G.F x y) = addV B.G.F (compV (B.A.act a) x) (compV (B.A.act a) y) ∧ compV (B.A.act (a + b)) x = addV B.G.F (compV (B.A.act a) x) (compV (B.A.act b) x) ∧ compV (B.A.act (a * b)) x = compV (B.A.act a) (compV (B.A.act b) x) := by
  intro V _ _ _ _ _ d O _ _ B n x y z hx hy hz
  refine ⟨fun i => small_evV ![x, y] (small_two hx hy) (B.G.F i) (B.G.const i), addV_comm B.G hx hy,
    addV_assoc B.G hx hy hz, addV_zero B.G hx, addV_neg_actV B.A hx, one_actV B.A hx, zero_actV B.A hx,
    fun a b => ⟨fun i => small_evV ![x] (small_one hx) (B.A.act a i) (B.A.const a i), act_addV B.A a hx hy,
      add_actV B.A a b hx, mul_actV B.A a b hx⟩⟩
end GlobalTheory.PlaceInt
