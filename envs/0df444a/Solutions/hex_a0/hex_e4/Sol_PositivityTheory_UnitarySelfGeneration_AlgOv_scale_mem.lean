-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.AlgOv.scale_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:29:05.234058+00:00
-- url     : https://prove2.me/submissions/d235882c-3a80-42ed-a2f7-e2478e32f149

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
import Theorems.hex_5d.hex_f8.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_evC_eq
import Theorems.hex_1c.hex_28.Thm_GlobalTheory_CompanionTheory_Ar_aeval_blockScale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace PositivityTheory.UnitarySelfGeneration.AlgOv
theorem _root_.solution {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} (hP : IsMultiHomogIdeal (mCoordIdeal y))
    (hz : z ∈ mcPts (mCoordIdeal y)) {a : ℂ} (ha : a ≠ 0) : (fun p => a * z p) ∈ mcPts (mCoordIdeal y) := by
  refine ⟨fun k => (hz.1 k).imp fun i hi => mul_ne_zero ha hi, fun f hf => ?_⟩
  obtain ⟨S, hS, e⟩ := hP
  have hz2 := hz.2
  rw [e] at hf hz2
  rw [evC_eq]
  induction hf using Submodule.span_induction with
  | mem s hs =>
    obtain ⟨d, hd⟩ := hS s hs
    rw [aeval_blockScale hd (fun _ => a) z, ← evC_eq, hz2 s (Ideal.subset_span hs), mul_zero]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a b _ hb => simp [hb]
end PositivityTheory.UnitarySelfGeneration.AlgOv
