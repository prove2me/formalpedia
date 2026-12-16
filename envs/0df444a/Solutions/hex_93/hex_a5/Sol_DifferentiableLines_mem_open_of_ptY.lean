-- Prove2me | solution 1 for DifferentiableLines.mem_open_of_ptY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T21:59:03.356201+00:00
-- url     : https://prove2.me/submissions/5ef365d7-0b38-41e3-99e2-c6b66a4f9455

import Definitions.hex_79.hex_be.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_DifferentiableAtOfLines
import Definitions.hex_cf.hex_30.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_ExistsFrBorOfMatches
import Definitions.hex_2f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicArcSmoothAlgebraNonvanishing
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartLieBasisMatrices
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_41.hex_a2.Def_Development_WeilBound_CoreStatements_ProjectiveValuations_FrequentlyNeZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.OntoDef GlobalTheory.CompHS
open GlobalTheory.CompanionTheory.Ar.HolExt
noncomputable section
open DifferentiableLines
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {r : ℕ} {σ : c.F →+* ℂ}
open GlobalTheory.CxPts Filter Topology ReciprocityTheory.ChartRestriction.G.DVR.FlatBC
namespace DifferentiableLines
theorem _root_.solution (T : TorFlag Xo c) (x : FrPt Xo c (CAt σ)) (y : GlobalTheory.CxPts (flagStr T.X) σ)
    (e : T.X.ptY x = zOf y) : y ∈ ptsIn _ σ (flagOpen T.X) := by
  have : ⊤ ≤ T.X.ptY x ⁻¹ᵁ flagOpen T.X := by
    rw [← T.X.pt_inc]
    exact GlobalTheory.FlagMod.le_preimage_map T.X.inc (top_le_inc T.X) le_top
  rw [e] at this
  exact this
end DifferentiableLines
