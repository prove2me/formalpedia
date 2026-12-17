-- Prove2me | solution 1 for GlobalTheory.T.valuation_power_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:08:42.812485+00:00
-- url     : https://prove2.me/submissions/716fc1c7-23cf-41c0-a299-d9828dffefcf

import Mathlib
import Definitions.hex_26.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBounds
import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBoundsStatement
import Theorems.hex_41.hex_1b.Thm_GlobalTheory_ConstLat_exists_prec_consts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] (p n k : ℕ), p.Prime → n ≠ 0 → ∃ k' : ℕ,
    ∀ v : HeightOneSpectrum (𝓞 F), resP v = p → ∀ e : Ext v,
      e.w (p : AlgebraicClosure F) ^ k' / e.w (n : AlgebraicClosure F) ^ 3 ≤ e.w (p : AlgebraicClosure F) ^ k ∧
      e.w (p : AlgebraicClosure F) ^ k' / e.w (n : AlgebraicClosure F) ^ 2 < 1 ∧ e.w (p : AlgebraicClosure F) ^ k' < 1 := by
  first | exact @GlobalTheory.ConstLat.exists_prec_consts | exact GlobalTheory.ConstLat.exists_prec_consts | (intros; apply GlobalTheory.ConstLat.exists_prec_consts <;> assumption)
end _root_.GlobalTheory.T
