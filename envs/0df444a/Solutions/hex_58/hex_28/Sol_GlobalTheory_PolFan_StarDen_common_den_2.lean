-- Prove2me | solution 2 for GlobalTheory.PolFan.StarDen.common_den
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T12:24:19.949277+00:00
-- url     : https://prove2.me/submissions/fc218b57-159a-40f2-92d1-2154fda701f3

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarDen
theorem _root_.solution {ι : Type} [Finite ι] (A : ι → Set ℝ)
    (h : ∀ i, ∃ D : ℕ, 0 < D ∧ ∀ x ∈ A i, ∃ n : ℤ, (D : ℝ) * x = n) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∀ x ∈ A i, ∃ n : ℤ, (D : ℝ) * x = n := by
  classical
  choose D hD hx using h
  haveI := Fintype.ofFinite ι
  refine ⟨∏ i, D i, Finset.prod_pos (fun i _ => hD i), fun i x hxA => ?_⟩
  obtain ⟨n, hn⟩ := hx i x hxA
  refine ⟨n * ∏ j ∈ Finset.univ.erase i, (D j : ℤ), ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)]
  push_cast
  rw [mul_comm (D i : ℝ), mul_assoc, hn]; ring
