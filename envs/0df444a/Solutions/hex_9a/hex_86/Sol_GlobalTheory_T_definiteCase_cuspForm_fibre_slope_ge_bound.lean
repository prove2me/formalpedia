-- Prove2me | solution 1 for GlobalTheory.T.definiteCase_cuspForm_fibre_slope_ge_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:24:30.409879+00:00
-- url     : https://prove2.me/submissions/638a4e56-4706-4d5b-8271-6ef2f6cdf384

import Mathlib
import Definitions.hex_39.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCaseCuspFormFibreSlopeGeBound
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_f9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteCaseCuspFormFibreSlopeGeBoundStatement
import Theorems.hex_27.hex_9b.Thm_GlobalTheory_DefFibre_fibreAt_defCase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (ξ : ℝ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (c₁ : ℝ), DefCase U ξ → Dom a n → FlatExistsAt U ξ c₁ → ∀ Z : Comp Xo c, FibreAt U ξ Z (wtZ a n) (defBound Dw a n c₁) := by
  first | exact @GlobalTheory.DefFibre.fibreAt_defCase | exact GlobalTheory.DefFibre.fibreAt_defCase | (intros; apply GlobalTheory.DefFibre.fibreAt_defCase <;> assumption)
end _root_.GlobalTheory.T
