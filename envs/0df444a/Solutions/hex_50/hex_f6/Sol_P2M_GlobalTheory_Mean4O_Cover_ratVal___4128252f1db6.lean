-- Prove2me | solution 1 for P2M_GlobalTheory_Mean4O_Cover_ratVal___4128252f1db6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:03:47.108333+00:00
-- url     : https://prove2.me/submissions/16f395e6-d762-499b-a1ad-7b30077f4298

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JGenSpecializes
import Definitions.hex_2c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FromModelNeg
import Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HomShInvOfGIso
import Definitions.hex_e0.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverFunctionFieldMapEqStatement
import Definitions.hex_a0.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LgOfSingleNegOneEqNegStatement
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Theorems.hex_18.hex_9b.Thm_P2M_GlobalTheory_Mean4O_Cover_regAt___c99f364cd59c
import Theorems.hex_e2.hex_7d.Thm_P2M_GlobalTheory_Mean4O_Cover_valAt___6c5cf57344ff
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_fd.hex_dc.Thm_GlobalTheory_TrueGeo_ProjTest_ratVal_eq_valAt
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_TrueGeo_Res_ratVal_eq_valAt
import Theorems.hex_aa.hex_89.Thm_GlobalTheory_TrueGeo_SmallSec_ratVal_eq_valAt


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
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Cover
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)
namespace GlobalTheory.Mean4O.Cover
theorem _root_.solution {σ : F →+* ℂ} (z : CxPts (V.π ≫ Y.str) σ) (y : Pts Y σ) (e : y.1 = z.1 ≫ V.π) {f : Y.Fn}
    (h : RegAt (under y) f) : ratVal (V.φ f) z = ratVal f y := by
  have hu : V.π (below z.1) = under y := by
    show _ = y.1 _
    rw [e]
    rfl
  rw [← hu] at h
  rw [SmallSec.ratVal_eq_valAt z (V.regAt_φ h), V.valAt_φ z.1 h, ← e, SmallSec.ratVal_eq_valAt y (hu ▸ h)]
end GlobalTheory.Mean4O.Cover
