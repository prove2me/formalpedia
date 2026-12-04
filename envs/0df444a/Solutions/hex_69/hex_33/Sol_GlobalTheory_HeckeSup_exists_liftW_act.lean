-- Prove2me | solution 1 for GlobalTheory.HeckeSup.exists_liftW_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:05:12.434482+00:00
-- url     : https://prove2.me/submissions/2168673f-b905-4a30-b76d-c0d49b01d6f2

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_b0.hex_04.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaTranslateRangeGap
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_b2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjointIntertwines
import Definitions.hex_66.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultValueLeftContLevel
import Definitions.hex_69.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ShiftSubTranslate
import Theorems.hex_7a.hex_4d.Thm_GlobalTheory_HeckeSup_levChi_flagW
import Theorems.hex_26.hex_44.Thm_Formalism_L2_Pj_actL_apply
import Theorems.hex_a5.hex_db.Thm_GlobalTheory_SecLift_actL_apply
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeSup
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj Formalism.IndefR.Lev ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m)
namespace GlobalTheory.HeckeSup
theorem _root_.solution {g : G} (hk : ∃ k, LiftW R i g k) : ∃ k, LiftW R i g k ∧
    ∀ Φ h, Links.actL (Wc D i) (R.βW i) (R.datWp i R.triv) (R.eG g) Φ h = Φ (h * k) := by
  refine ⟨hk.choose, hk.choose_spec, fun Φ h => ?_⟩
  refine (GlobalTheory.SecLift.actL_apply (L := R.datWp i R.triv) hk Φ h).trans ?_
  rw [levChi_flagW, inv_one, one_mul]
end GlobalTheory.HeckeSup
