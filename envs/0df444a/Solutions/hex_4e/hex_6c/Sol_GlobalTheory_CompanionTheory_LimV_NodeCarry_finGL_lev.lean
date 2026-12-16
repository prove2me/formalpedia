-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.NodeCarry.finGL_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T05:31:50.709027+00:00
-- url     : https://prove2.me/submissions/199a9b3f-6ad8-4dc1-a847-63ba63690225

import Mathlib
import Definitions.hex_b4.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NodeFunctionLeviDecompositionStatement
import Definitions.hex_29.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatNodeFunctionStatement
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_b6.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CarriesInducedNode
import Theorems.hex_e9.hex_ac.Thm_GlobalTheory_CompanionTheory_CTFin_CapStable_map_lev
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_CompanionTheory_CTFin_IwaAd_map_lev
import Theorems.hex_ff.hex_8f.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_map_lev
import Theorems.hex_7e.hex_96.Thm_GlobalTheory_CompanionTheory_CTFin_map_lev
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2c.hex_45.Thm_GlobalTheory_LocWCompare_ga_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_85.hex_2d.Thm_GlobalTheory_UnitarySplit_ga_ext
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.NodeCarry
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {N r s : ℕ}
namespace GlobalTheory.CompanionTheory.LimV.NodeCarry
theorem _root_.solution (p : GL (Fin r) (Af E) × GL (Fin s) (Af E)) :
    finGL E (r + s) (lev (Af E) r s p) = lev (Ad E) r s (finGL E r p.1, finGL E s p.2) := by
  refine ga_ext ?_ ?_
  · rw [pInf_finGL, IwaAd.map_lev, pInf_finGL, pInf_finGL]
    exact (map_one (lev (Cinf E) r s)).symm
  · rw [pFin_finGL, IwaAd.map_lev, pFin_finGL, pFin_finGL]
end GlobalTheory.CompanionTheory.LimV.NodeCarry
