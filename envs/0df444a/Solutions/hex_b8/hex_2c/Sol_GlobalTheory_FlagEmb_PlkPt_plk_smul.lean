-- Prove2me | solution 1 for GlobalTheory.FlagEmb.PlkPt.plk_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:25:47.798553+00:00
-- url     : https://prove2.me/submissions/796b87f9-3778-46e0-aa3b-45d9fcc9c764

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_fc.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.PlkPt
namespace GlobalTheory.FlagEmb.PlkPt
theorem _root_.solution {S ι : Type} [CommRing S] {M k : ℕ} (γ : S) (c : ι → Fin (M + 1) → S) (e : Fin k → ι) :
    plk (fun z => γ • c z) e = γ ^ k • plk c e := by
  funext q
  have h := Matrix.det_smul (Matrix.of fun l l' => c (e l) (plE M k q l')) γ
  rw [Fintype.card_fin] at h
  exact h
end GlobalTheory.FlagEmb.PlkPt
