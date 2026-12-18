-- Prove2me | solution 1 for GlobalTheory.T.height_valuation_le_recursive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:51:14.242752+00:00
-- url     : https://prove2.me/submissions/a22fd508-d1f3-47dc-a8df-2991176763db

import Mathlib
import Definitions.hex_3e.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursive
import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursiveStatement
import Theorems.hex_d7.hex_aa.Thm_GlobalTheory_CovHt_HTLink_recVal_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CovHt.HTDiag.DiagBound → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] [IsGalois ℚ E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (p : ℕ) (pl : HeightOneSpectrum (𝓞 c.F)), p.Prime → (p : 𝓞 c.F) ∈ pl.asIdeal → ∀ w ∈ (htVals Xo c).1 pl, ∃ v ∈ (recVals Xo c).1 pl, ∀ (u : AllWt.Weight Dw), ∀ f ∈ secZ Xo c (exOf Dw u 0), v f ≤ w f + (((vLa pl (p : c.F) : ℝ) * htEx E p * l1 u : ℝ) : EReal) := by
  first | exact @GlobalTheory.CovHt.HTLink.recVal_le | exact GlobalTheory.CovHt.HTLink.recVal_le | (intros; apply GlobalTheory.CovHt.HTLink.recVal_le <;> assumption)
end _root_.GlobalTheory.T
