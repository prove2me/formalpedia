-- Prove2me | solution 1 for GlobalTheory.DGamPrimeToLevel.row_of_minkowski
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:48:52.080125+00:00
-- url     : https://prove2.me/submissions/545a82f0-b7c8-4293-89b8-df8a6a2817bc

import Mathlib
import Definitions.hex_2f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntSmulMem
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Definitions.hex_5a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
import Theorems.hex_a4.hex_22.Thm_GlobalTheory_DGamPrimeToLevel_primesLarge_of_sizesUsed
import Theorems.hex_00.hex_7e.Thm_GlobalTheory_DGamPrimeToLevel_primeToLevelAt_of
import Theorems.hex_04.hex_be.Thm_GlobalTheory_DGamPrimeToLevel_primesLarge_family
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DGamPrimeToLevel
open Formalism.BasicNotions Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
namespace GlobalTheory.DGamPrimeToLevel
theorem _root_.solution (hM : Formalism.HermitianLatticeCounting.S6.MinkowskiBound) : Row := by
  refine ⟨fun D L hS hD hC => primeToLevelAt_of hM (primesLarge_of_sizesUsed L hS) hD hC,
    fun eps Fm hC hT => ?_⟩
  obtain ⟨x0, hP⟩ := primesLarge_family Fm hT
  obtain ⟨x0', hC⟩ := hC
  refine ⟨max x0 x0', fun x hx i => ?_⟩
  obtain ⟨hx1, hP⟩ := hP x ((le_max_left _ _).trans hx)
  exact primeToLevelAt_of hM (hP i) (Fm.ex x hx1 i).err.dgam (hC x ((le_max_right _ _).trans hx) i)
end GlobalTheory.DGamPrimeToLevel
