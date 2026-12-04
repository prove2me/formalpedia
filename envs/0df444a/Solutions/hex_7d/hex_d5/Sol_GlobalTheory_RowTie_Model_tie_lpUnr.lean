-- Prove2me | solution 1 for GlobalTheory.RowTie.Model.tie_lpUnr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:48:13.840545+00:00
-- url     : https://prove2.me/submissions/b39c6a2a-ad1d-4c92-aae3-4d9b08367e7c

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_db.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Mono0OfLpDimEqOne
import Definitions.hex_27.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEquivOfMapEq
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Definitions.hex_0a.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotIsobaricRigid
import Theorems.hex_84.hex_7b.Thm_GlobalTheory_WeilDeligne_WD_lpUnr_spec
import Theorems.hex_d7.hex_4c.Thm_GlobalTheory_WeilDeligne_WD_unr_eq_lpUnr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RowTie GlobalTheory.RowTie.Model
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne GlobalTheory.ThetaExh
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable {N : NData R H what₂} {A : NAut N}
namespace GlobalTheory.RowTie.Model
theorem _root_.solution (T : WDTie N A) (w : PlE H) (m : Multiset ℂ) (hm : (0 : ℂ) ∉ m) :
    T.e w (A.lpUnr w m) = WD.lpUnr _ m := by
  obtain ⟨h1, h2, -⟩ := A.lpUnr_spec w m hm
  rw [WD.unr_eq_lpUnr _ ((T.unr w _).1 h1), ← T.frobEig w _ h1, h2]
end GlobalTheory.RowTie.Model
