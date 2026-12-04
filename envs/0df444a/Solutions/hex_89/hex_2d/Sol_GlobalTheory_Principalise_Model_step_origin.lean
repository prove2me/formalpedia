-- Prove2me | solution 1 for GlobalTheory.Principalise.Model.step_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:45.46939+00:00
-- url     : https://prove2.me/submissions/be57d138-2cf7-4591-beaa-58115d5e3584

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Theorems.hex_49.hex_b1.Thm_GlobalTheory_Principalise_Model_effCartier_origin
import Theorems.hex_36.hex_fb.Thm_GlobalTheory_Principalise_Model_smooth_origin
import Theorems.hex_4d.hex_22.Thm_GlobalTheory_Principalise_blowup_id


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
variable (k : Type) [Field k]
namespace GlobalTheory.Principalise.Model
theorem _root_.solution : Smooth ((origin k).ker.subschemeι ≫ spMap (Polynomial.C : k →+* Polynomial k)) ∧
    ((origin k).ker.support : Set (Sp (Polynomial k))).Nonempty ∧ FinalTheorems.Blowup (𝟙 _) (origin k).ker :=
  ⟨smooth_origin k, ⟨origin k (Nonempty.some inferInstance),
    (origin k).range_subset_ker_support ⟨_, rfl⟩⟩, blowup_id (effCartier_origin k)⟩
end GlobalTheory.Principalise.Model
