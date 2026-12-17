-- Prove2me | solution 1 for GlobalTheory.FlagEmb.QuotLine.plk_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T20:32:56.196256+00:00
-- url     : https://prove2.me/submissions/90162d59-c397-41a7-a5f5-28eb131758b7

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.Points
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.QuotLine
namespace GlobalTheory.FlagEmb.QuotLine
theorem _root_.solution {S ι : Type} [CommRing S] {M k : ℕ} (γ : S) (c : ι → Fin (M + 1) → S) (e : Fin k → ι) (q) :
    plk (fun z => γ • c z) e q = γ ^ k * plk c e q := by
  have h := Matrix.det_smul (Matrix.of fun l l' => c (e l) (plE M k q l')) γ
  rw [Fintype.card_fin] at h
  exact h
end GlobalTheory.FlagEmb.QuotLine
