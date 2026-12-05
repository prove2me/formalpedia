-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Data.MulStable.mulBound_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:40:14.492198+00:00
-- url     : https://prove2.me/submissions/19eced1c-8f4c-430b-92c4-2560eb5eef98

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalizedPointHeightLatticeAlgebraMap
import Definitions.hex_25.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulBoundAtBaseChange
import Theorems.hex_8f.hex_51.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mulBound
import Theorems.hex_fc.hex_3b.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mulBoundAt_baseChange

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
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing
open GlobalTheory GlobalTheory.HilbertSamuel
variable {F : Type} [Field F] [NumberField F]
open GlobalTheory.HilbertSamuel.Data
variable {X : Data F} (E : Type) [Field E] [NumberField E] [Algebra F E]
theorem solution (h : X.MulStable) {β : (F →+* ℂ) → ℝ} (hb : ∀ σ, X.MulBoundAt σ (β σ)) :
    (X.baseChange E).MulBound fun τ => β (τ.comp (algebraMap F E)) := by
  exact (h.baseChange E).mulBound fun _ => h.mulBoundAt_baseChange (hb _)
