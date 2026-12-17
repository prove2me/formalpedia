-- Prove2me | solution 1 for GlobalTheory.T.product_formula_extension_embeddings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:44:22.928991+00:00
-- url     : https://prove2.me/submissions/4aadf1bf-f56b-49c1-b388-52878ce3b02a

import Mathlib
import Definitions.hex_7b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddings
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFormulaExtensionEmbeddingsStatement
import Theorems.hex_38.hex_d3.Thm_GlobalTheory_LieSmooth_finsum_sum_log_embOver_eq
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] (φ : F →+* K) (a : K), a ≠ 0 → (Function.support fun v : HeightOneSpectrum (𝓞 F) => ∑ θ : EmbOver φ, Real.log ((extOf v).w (θ.1 a))).Finite ∧ ∑ᶠ v : HeightOneSpectrum (𝓞 F), ∑ θ : EmbOver φ, Real.log ((extOf v).w (θ.1 a)) = -∑ σ : K →+* ℂ, Real.log ‖σ a‖ := by
  first | exact @GlobalTheory.LieSmooth.finsum_sum_log_embOver_eq | exact GlobalTheory.LieSmooth.finsum_sum_log_embOver_eq | (intros; apply GlobalTheory.LieSmooth.finsum_sum_log_embOver_eq <;> assumption)
end _root_.GlobalTheory.T
