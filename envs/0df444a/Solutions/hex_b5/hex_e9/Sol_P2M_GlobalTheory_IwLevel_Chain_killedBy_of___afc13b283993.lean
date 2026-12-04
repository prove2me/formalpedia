-- Prove2me | solution 1 for P2M_GlobalTheory_IwLevel_Chain_killedBy_of___afc13b283993
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T06:05:25.826479+00:00
-- url     : https://prove2.me/submissions/4db3bfdc-1a00-422c-9055-7b3cf00cd159

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_d0.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_TangentLinearity_ConstPullback
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_ff.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulAFiniteFlatSurjectiveEtale
import Definitions.hex_1d.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_QuotientIsAbelianSchemeOfQuotientScheme
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqMulOfRankAtStalk
import Definitions.hex_e9.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CompEqOneIffPush
import Theorems.hex_c1.hex_cb.Thm_GlobalTheory_IwLevel_IsIsogDeg_epi
import Theorems.hex_93.hex_7c.Thm_P2M_GlobalTheory_IwLevel_Chain___lin_be960f735599
import Theorems.hex_9e.hex_62.Thm_P2M_GlobalTheory_IwLevel_Chain_killedBy_of___781ddf10a57e
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (RingAct)
open scoped CategoryTheory.Obj NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IwLevel
variable {S S' : Scheme.{0}} {O : Type} [Ring O]
variable {A : Over S} [GrpObj A] [IsCommMonObj A]
attribute [instance] Chain.grp Chain.comm
open GlobalTheory.IwLevel.Chain
variable {ρ : RingAct A O} {𝔴 : Ideal O} {d n : ℕ} (C : Chain ρ 𝔴 d n)
namespace GlobalTheory.IwLevel.Chain
theorem _root_.solution (i : Fin n) {T : Over S} (y : T ⟶ C.B i.castSucc) (h : y ≫ C.φ i = 1) :
    KilledBy (C.act _) 𝔴 y := by
  intro a ha
  have hp := (C.π_deg i.castSucc).of_isPullback
    ((IsPullback.of_hasPullback (C.π i.castSucc) y).map (Over.forget S))
  have := hp.epi
  have := (C.π_lin i.castSucc).hom
  have h1 : pullback.fst (C.π i.castSucc) y ≫ C.π i.succ = 1 := by
    rw [C.π_succ, ← Category.assoc, pullback.condition, Category.assoc, h, MonObj.comp_one]
  rw [← cancel_epi (pullback.snd (C.π i.castSucc) y), ← Category.assoc, ← pullback.condition, Category.assoc,
    ← (C.π_lin i.castSucc).comm, ← Category.assoc, C.killedBy_of_π _ h1 a ha, MonObj.one_comp, MonObj.comp_one]
end GlobalTheory.IwLevel.Chain
