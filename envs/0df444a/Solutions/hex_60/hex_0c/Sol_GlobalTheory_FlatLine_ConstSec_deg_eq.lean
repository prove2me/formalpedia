-- Prove2me | solution 1 for GlobalTheory.FlatLine.ConstSec.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:32:28.856885+00:00
-- url     : https://prove2.me/submissions/c418903c-5ed5-481d-98bb-9bc2f79ecef5

import Mathlib
import Definitions.hex_46.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFlatSecRankZero
import Definitions.hex_51.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SectionEqZeroOfGenericFramedPointValues
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CountableFractionRingMvPolynomial
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
import Definitions.hex_9c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAlgebraicOfNormConst
import Theorems.hex_2a.hex_b2.Thm_GlobalTheory_FlatLine_ConstSec_exists_eq_smul
import Theorems.hex_a2.hex_6c.Thm_GlobalTheory_FlatLine_ConstSec_deg_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlatLine
open NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
  Formalism.L2.Pj GlobalTheory.AllWt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
variable {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r} {x : ℝ}
namespace GlobalTheory.FlatLine
namespace ConstSec
theorem _root_.solution (hU : ∀ σ, GoodEmb c σ → IsUnf (U σ)) (hF : FnAlgClosed Xo c) {Z : Comp Xo c}
    {la : Weight Dw} {δ : HeightOneSpectrum (𝓞 c.F) → ℝ} (s t : ConstSec U x Z la δ) : t.deg = s.deg := by
  obtain ⟨a, ha, rfl⟩ := ConstSec.exists_eq_smul hU hF s t
  exact ConstSec.deg_smul a ha s
end ConstSec
end GlobalTheory.FlatLine
