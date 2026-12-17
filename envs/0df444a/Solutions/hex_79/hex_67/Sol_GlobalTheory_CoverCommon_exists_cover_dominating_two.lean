-- Prove2me | solution 1 for GlobalTheory.CoverCommon.exists_cover_dominating_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:54:52.488854+00:00
-- url     : https://prove2.me/submissions/20b3ccb4-d73a-4b84-9117-b25ed1e4fbc2

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_74.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalFiniteDominantRefinementStatement
import Definitions.hex_7f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverLiftThroughNormalStatement
import Definitions.hex_d3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverDominatingPairStatement
import Definitions.hex_78.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementCovers
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_c4.hex_80.Thm_GlobalTheory_T_cover_dominating_pair
import Theorems.hex_53.hex_e6.Thm_GlobalTheory_T_cover_lift_through_normal
import Theorems.hex_fb.hex_e4.Thm_GlobalTheory_T_normal_finite_dominant_refinement
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoverCommon
namespace GlobalTheory.CoverCommon
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V₁ V₂ : Cover Y), ∃ (V : Cover Y) (π₁ : V.X ⟶ V₁.X) (π₂ : V.X ⟶ V₂.X), π₁ ≫ V₁.p = V.p ∧ π₂ ≫ V₂.p = V.p ∧ Lies V V₁ π₁ ∧ Lies V V₂ π₂ := by
  intro F _ _ Y V₁ V₂
  obtain ⟨G, _, _, g, k, _, _, hk⟩ := GlobalTheory.T.normal_finite_dominant_refinement F Y V₁ V₂
  obtain ⟨W, a, k', ha, hW, hk'⟩ := GlobalTheory.T.cover_lift_through_normal F Y V₁ V₂ G g k hk
  obtain ⟨W', b, c, hb, hc, hW', hV⟩ := GlobalTheory.T.cover_dominating_pair F Y W V₂ k' hk'
  obtain ⟨e, he₁, he₂⟩ := hW
  obtain ⟨e', he₁', he₂'⟩ := hW'
  refine ⟨W', b ≫ a, c, by rw [Category.assoc, ha, hb], hc, ⟨e' ≫ e, ?_, ?_⟩, hV⟩
  · rw [Category.assoc, he₁, ← Category.assoc, he₁', Category.assoc]
  · rw [Category.assoc, he₂, he₂']
end GlobalTheory.CoverCommon
