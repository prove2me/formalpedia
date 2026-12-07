-- Prove2me | solution 1 for GlobalTheory.DegTop.leafDeg_of_ties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:00:28.592862+00:00
-- url     : https://prove2.me/submissions/326ae563-8ad4-466e-bb64-7539daf40894

import Mathlib
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_57.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeDegreeGrowthChowFormIntegralityStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_dc.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteTypeStatement
import Definitions.hex_8c.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDegreeOfNormBoundStatement
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalOfGrowthOn
import Theorems.hex_3a.hex_fa.Thm_GlobalTheory_DegTop_compDeg_le
import Theorems.hex_c9.hex_9e.Thm_GlobalTheory_DegTop_le_compDeg
import Theorems.hex_40.hex_d2.Thm_GlobalTheory_CompHt_delPrime_eq
import Theorems.hex_cb.hex_30.Thm_GlobalTheory_CompHt_rhoOf_lt_one
import Theorems.hex_f6.hex_ef.Thm_GlobalTheory_CompHt_vdm_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.DegCmp ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Indef.Tree
open scoped ENNReal
open GlobalTheory GlobalTheory.DegTop
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
namespace GlobalTheory.DegTop
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (x : ℝ) (K : Type) [Field K] [NumberField K] [StarRing K] (P : SlopeBoundParameters) (F : SlopeBoundLiftData K P) (u : Weight Dw), DegTie U F u → UnfAll U → (∀ τ, StrictAnti (u τ)) → (∀ τ, StrictAnti (uPrime Dw u τ)) → Proport U → EqVolume U → (∀ Z, RatioOn U Z (wtOf Dw u 0)) → (∀ Z, Multiplier U x Z (wtOf Dw u 0) (wtOf Dw (uPrime Dw u) 0)) → LeafDeg F := by
  intro E _ _ _ H Dw l Xo c r U x K _ _ _ P F u ⟨⟨e, he⟩, ⟨Z, hZ⟩, hρ⟩ hU hu hu' hP hV hR hM k
  have h1 : 0 < 1 - rhoB Dw u := sub_pos.2 (rhoOf_lt_one hu' hu)
  have h2 : ∀ la, topDeg U Z la = topDeg U (e k) la := fun la => by rw [topDeg, topDeg, hV Z (e k)]
  rw [he k, hZ, hρ]
  refine ⟨(h2 _).trans_le (le_compDeg hU hP _ hu hu' (hR _) (hM _)), ?_⟩
  rw [delPrime_eq U Z (vdm_pos hu).ne', mul_div_cancel_left₀ _ h1.ne', h2]
  exact compDeg_le hP _ hu
end GlobalTheory.DegTop
