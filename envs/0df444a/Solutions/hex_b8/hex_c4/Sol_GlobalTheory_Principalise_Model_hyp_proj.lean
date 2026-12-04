-- Prove2me | solution 1 for GlobalTheory.Principalise.Model.hyp_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:29:50.456494+00:00
-- url     : https://prove2.me/submissions/8f7d90ea-81f8-4966-a9b8-45f46ba043d1

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Theorems.hex_b2.hex_cf.Thm_GlobalTheory_Principalise_Model_mem_support
import Theorems.hex_58.hex_e2.Thm_GlobalTheory_Principalise_Model_not_mem_support
import Theorems.hex_71.hex_f3.Thm_GlobalTheory_Adelic_smoothOfRelativeDimension_pspace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Principalise GlobalTheory.Principalise.Model
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k] (N : ℕ)
namespace GlobalTheory.Principalise.Model
theorem _root_.solution : IsIntegral (PSpace k (N + 1)) ∧ SmoothOfRelativeDimension (N + 1) (PSpace.str k (N + 1)) ∧
    IsProjOver (PSpace.str k (N + 1)) ∧ hypIdeal k N ≠ ⊥ ∧ hypIdeal k N ≠ ⊤ := by
  refine ⟨inferInstance, Adelic.smoothOfRelativeDimension_pspace k _, ⟨_, 𝟙 _, inferInstance, Category.id_comp _⟩,
    fun e => not_mem_support k N ?_, fun e => ?_⟩
  · rw [e, Scheme.IdealSheafData.support_bot]; trivial
  · have := mem_support k N
    rw [e, Scheme.IdealSheafData.support_top] at this; exact this
end GlobalTheory.Principalise.Model
