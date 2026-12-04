-- Prove2me | solution 1 for GlobalTheory.CoefChangeCompare.map_cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:53:54.842646+00:00
-- url     : https://prove2.me/submissions/88b6b71f-4a5c-45a4-9dbd-1e0fdb1b25bc

import Mathlib
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_13.hex_ae.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_ComplexResidueRing
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_0d.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_FrameRingGlRing
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_e0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChangeStatement
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_e8.hex_52.Thm_GlobalTheory_Frames_frMap_unique_refl_iff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.CoefChangeCompare
open Formalism.L2.Pj Formalism.L2.PjFree NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.ComplexResidueRing TensorProduct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c c' : Coeff l}
namespace GlobalTheory.CoefChangeCompare
theorem _root_.solution (hBC : HasBC Xo c) {R S T : Type} [CommRing R] [Algebra c.F R] [CommRing S] [Algebra c.F S]
    [CommRing T] [Algebra c.F T] {α : R →ₐ[c.F] S} {β : S →ₐ[c.F] T} {φ : R →ₐ[c.F] T} (hc : β.comp α = φ)
    {y : FrPt Xo c R} {z : FrPt Xo c S} {w : FrPt Xo c T} (h₁ : FrMap α y z) (h₂ : FrMap φ y w) : FrMap β z w := by
  obtain ⟨w', hw'⟩ := hBC S T β z
  have h₃ : FrMap φ y w' := hc ▸ map_trans α β h₁ hw'
  rwa [(GlobalTheory.Frames.frMap_unique_refl_iff E H Dw l Xo c R T φ y).1 w w' h₂ h₃]
end GlobalTheory.CoefChangeCompare
