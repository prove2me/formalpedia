-- Prove2me | solution 1 for GlobalTheory.PolFan.StarDen.common_den
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:18.362474+00:00
-- url     : https://prove2.me/submissions/1af94cab-522c-4cf6-9ea8-f7d508efe89c

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_c0.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealConeCoveredByStarAtPoint
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalRStarDepthLeOfCentreBound
import Definitions.hex_00.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentreDepthLeStarDepthOfCellStatement
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
import Definitions.hex_e9.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberField
import Definitions.hex_20.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthCommonDenominatorRankLe
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
namespace GlobalTheory.PolFan.StarDen
theorem _root_.solution {ι : Type} [Finite ι] (A : ι → Set ℝ)
    (h : ∀ i, ∃ D : ℕ, 0 < D ∧ ∀ x ∈ A i, ∃ n : ℤ, (D : ℝ) * x = n) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∀ x ∈ A i, ∃ n : ℤ, (D : ℝ) * x = n := by
  classical
  choose D hD hA using h
  haveI := Fintype.ofFinite ι
  refine ⟨∏ i, D i, Finset.prod_pos fun i _ => hD i, fun i x hx => ?_⟩
  obtain ⟨n, hn⟩ := hA i x hx
  refine ⟨(∏ j ∈ Finset.univ.erase i, D j : ℕ) * n, ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i)]
  push_cast
  rw [← hn]
  ring
end GlobalTheory.PolFan.StarDen
