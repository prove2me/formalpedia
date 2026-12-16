-- Prove2me | solution 1 for GlobalTheory.ConjTransport.herm_map_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:21:15.153802+00:00
-- url     : https://prove2.me/submissions/6cc378f0-abef-4dae-91dc-659748fac6be

import Mathlib
import Definitions.hex_ef.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSectionOfChg
import Definitions.hex_73.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniformisationOfComplexConjugateKeyDatum
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_8b.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjMapIdCompCancel
import Definitions.hex_d8.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasMarkingPreservingTransportOfConjEmbedding
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_2a.hex_1b.Thm_GlobalTheory_ArchMetricCompare_star_form
import Theorems.hex_3d.hex_e4.Thm_GlobalTheory_DetExtendZero_IsExtValue_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HermitianCompactForm
open GlobalTheory.ArchMetricCompare GlobalTheory.ConjUnif
open GlobalTheory GlobalTheory.ConjTransport
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {D : Datum H} {l : Level H}
  {B : Type} [CommRing B] {b : Base l B} {s s₁ : Sp ℂ ⟶ Sp B} {o : Obj D l b s} {o₁ : Obj D l b s₁}
namespace GlobalTheory.ConjTransport
theorem _root_.solution {g : ℕ} (Hm : Matrix (Fin g) (Fin g) ℂ) (z w : Fin g → ℂ) :
    (herm (Hm.map star) z w).im = -(herm Hm (star z) (star w)).im := by
  rw [herm, herm, ← star_form]
  rfl
end GlobalTheory.ConjTransport
