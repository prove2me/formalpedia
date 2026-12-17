-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Gen.HeckeRestrict.ev_mul_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:59:47.886822+00:00
-- url     : https://prove2.me/submissions/e29aeffa-8a49-4266-8ead-205549b6376e

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeckeMap
import Definitions.hex_31.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTateSimilitudeHeckeTranslateGeometric
import Definitions.hex_41.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPairingHeckeTranslateEqZeta
import Definitions.hex_ae.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilCommutatorPairingTorsionGeometricPoint
import Definitions.hex_70.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateSimilitudePrimeToPPullbackSquare
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_48.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectPullbackComp
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
import Theorems.hex_b8.hex_9f.Thm_GlobalTheory_UPel_HT_Gen_HeckeRestrict_ev_nsmul
import Theorems.hex_50.hex_47.Thm_GlobalTheory_Degen_FormalEmb_tower
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_c8.hex_15.Thm_GlobalTheory_Ex_AllLevels_ev_nsmul
import Theorems.hex_64.hex_85.Thm_GlobalTheory_HeckeTate_ev_nsmul
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_87.hex_7c.Thm_GlobalTheory_UPel_HT_Hecke_TateTransl_ev_nsmul
import Theorems.hex_91.hex_fc.Thm_GlobalTheory_Unif_PolyStep_tower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.Gen.HeckeRestrict
variable {G : GDatum} {κ : Type} [Field κ] {Q : Type} [Group Q] {act : G.O → Q → Q}
  {e : ℕ → Q → Q → κˣ → Prop} (I : GTateIso G κ Q act e)
namespace GlobalTheory.UPel.HT.Gen.HeckeRestrict
theorem _root_.solution (n j : ℕ) (hn : 0 < n) (hj : 0 < j) (w : G.La) :
    I.ev (n * j) (n • w) = I.ev j w := by
  rw [ev_nsmul, mul_comm n j, I.tower j n hj hn]
end GlobalTheory.UPel.HT.Gen.HeckeRestrict
