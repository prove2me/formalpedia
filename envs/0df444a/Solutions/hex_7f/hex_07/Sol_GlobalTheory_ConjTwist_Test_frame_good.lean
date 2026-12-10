-- Prove2me | solution 1 for GlobalTheory.ConjTwist.Test.frame_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T06:07:06.547489+00:00
-- url     : https://prove2.me/submissions/1d58401e-1044-4f24-a1db-892c08fc40bf

import Mathlib
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCcIsEquivAtSerOfOneMapRowOfCore
import Definitions.hex_e4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaLiftInfinityTypesAtRealPlace
import Definitions.hex_03.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SqEqOneOfFixDat
import Theorems.hex_55.hex_8c.Thm_GlobalTheory_AdTh_RecPair_coe_eq_of_frame
import Theorems.hex_9c.hex_7d.Thm_GlobalTheory_AdTh_RecPair_selfDual_of_coe
import Theorems.hex_a5.hex_ab.Thm_GlobalTheory_AdTh_VecFock_isCartanInv_cart
import Theorems.hex_1a.hex_77.Thm_GlobalTheory_AdTh_VecFock_isONBasis_onb
import Theorems.hex_20.hex_0f.Thm_GlobalTheory_MatchParts_rank_le
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ConjTwist GlobalTheory.ConjTwist.Test
open GlobalTheory.ExportSeries
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
namespace GlobalTheory.ConjTwist.Test
theorem _root_.solution {F : Face D A} (hC : GlobalTheory.Hk3.Core R F) {B : Base (Vc D i) (Wc D i)} (h : BaseOf R i B) : B.F.Good where
  rank_le := B.hr
  onbS τ := by rw [h.BS]; exact hC.models.BV i τ
  cartT τ := by rw [h.sT]; exact GlobalTheory.AdTh.VecFock.isCartanInv_cart _ τ
  onbT τ := by rw [h.sT, h.BT]; exact GlobalTheory.AdTh.VecFock.isONBasis_onb _ τ _ (hC.models.order i τ)
  sdS := by rw [h.ΛS]; exact GlobalTheory.AdTh.RecPair.selfDual_of_coe (GlobalTheory.AdTh.RecPair.coe_eq_of_frame (hC.lev.βV i))
  sdT := by rw [h.ΛT]; exact GlobalTheory.AdTh.RecPair.selfDual_of_coe (GlobalTheory.AdTh.RecPair.coe_eq_of_frame (hC.lev.βW i))
  frS := by rw [h.ΛS, h.βS]; exact (hC.lev.βV i).choose_spec.1
  frT := by rw [h.ΛT, h.βT]; exact (hC.lev.βW i).choose_spec.1
  vac := by rw [h.ψ, h.θ, h.sT, h.ΛS, h.ΛT, h.vac]; exact (hC.thP.vP i A.μ0).1
end GlobalTheory.ConjTwist.Test
