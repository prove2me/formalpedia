-- Prove2me | solution 1 for GlobalTheory.T.exists_injective_dualWeylTensor_cuspForms_rationalPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:18:42.568254+00:00
-- url     : https://prove2.me/submissions/a5c08bb4-0e98-4570-b261-f638296e06f1

import Mathlib
import Definitions.hex_e2.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveDualWeylTensorCuspFormsRationalPo
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_85.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveDualWeylTensorCuspFormsRationalPoStatement
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_DefPt_ReadsPt_exists_linearMap_reads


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
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (r : ℕ) (U : ∀ σ : c.F →+* ℂ, Unf Xo c σ r) (ξ : ℝ) (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ), DefCase U ξ → Dom a n → ∀ (Z : Comp Xo c) (P : PtData Z), ∃ φ : (TIdx (part Dw a) → c.F) →ₗ[c.F] Rul Xo c, Function.Injective φ ∧ LinearMap.range φ = cuspOn U Z (wtZ a n) ∧ ∀ x, Reads Z P.y₀ a n x (φ x) := by
  first | exact @GlobalTheory.DefPt.ReadsPt.exists_linearMap_reads | exact GlobalTheory.DefPt.ReadsPt.exists_linearMap_reads | (intros; apply GlobalTheory.DefPt.ReadsPt.exists_linearMap_reads <;> assumption)
end _root_.GlobalTheory.T
