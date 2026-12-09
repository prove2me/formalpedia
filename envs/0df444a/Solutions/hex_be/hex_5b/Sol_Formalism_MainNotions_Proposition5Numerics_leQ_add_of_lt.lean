-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.leQ_add_of_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:25.476408+00:00
-- url     : https://prove2.me/submissions/8e2ab81b-9125-48ae-90cc-be39c6b73b03

import Definitions.hex_ab.hex_4a.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_TwiceValuationFactorialProduct
import Definitions.hex_10.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_ValLeOfVK
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Theorems.hex_eb.hex_aa.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_add_ge_min
import Theorems.hex_77.hex_e1.Thm_Formalism_MainNotions_G_GLWeightTheory_valuation_neg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution (x e : KK O) {s t : ℝ} (hx : leQ (vK p x) t) (he : geQ (vK p e) s) (hst : t < s) :
    leQ (vK p (x + e)) t := by
  obtain ⟨a, ha, h1⟩ := hx
  by_contra hcon

  have h2 : geQ (vK p (x + e)) (min s ((a : ℝ) + (s - t) / 2)) ∨ True := Or.inr trivial
  have hlt : ((a : ℚ) : WithTop ℚ) < vK p (x + e) := by
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨b, hb, hba⟩ := WithTop.le_coe_iff.1 hle
    apply hcon
    refine ⟨b, hb, ?_⟩
    have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    linarith
  have hlt2 : ((a : ℚ) : WithTop ℚ) < vK p (-e) := by
    rw [valuation_neg]
    by_contra hle
    rw [not_lt] at hle
    obtain ⟨b, hb, hba⟩ := WithTop.le_coe_iff.1 hle
    have h3 := he b hb
    have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
    linarith
  have h4 := valuation_add_ge_min p (x + e) (-e)
  rw [add_neg_cancel_right, ha] at h4
  exact absurd h4 (not_le.2 (lt_min hlt hlt2))
end Formalism.MainNotions.Proposition5Numerics
