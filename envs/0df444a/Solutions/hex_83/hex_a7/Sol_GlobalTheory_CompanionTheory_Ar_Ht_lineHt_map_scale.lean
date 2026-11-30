-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Ht.lineHt_map_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:14:27.895739+00:00
-- url     : https://prove2.me/submissions/367b5e35-00f6-4f49-86de-b34f5ee06cc6

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5a.hex_43.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_LineHtInvariantBaseChangeScaling
import Definitions.hex_98.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineHeightInvariantScaling
import Theorems.hex_17.hex_a5.Thm_CoverDenseAlt_lineHt_invariant_base_change_scaling


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Ht
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ht
namespace GlobalTheory.CompanionTheory.Ar.Ht
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (A : HermLine ι) (L : Type) [Field L] [NumberField L] (L' : Type) [Field L'] [NumberField L'] (e : L →+* L') (w : (Σ k, ι k) → L) (c : K → L'), (∀ k, ∃ i, w ⟨k, i⟩ ≠ 0) → (∀ k, c k ≠ 0) → lineHt A L' (fun p => c p.1 * e (w p)) = lineHt A L w :=
  @CoverDenseAlt.lineHt_invariant_base_change_scaling
end GlobalTheory.CompanionTheory.Ar.Ht
