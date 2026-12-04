-- Prove2me | solution 1 for GlobalTheory.Principalise.Model.not_concl_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:21:29.345431+00:00
-- url     : https://prove2.me/submissions/ed22dc63-77e9-4277-adb0-8f458e090052

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_c0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsRegularRingOfSmooth
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_b6.hex_fb.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_WChartsC
import Definitions.hex_50.hex_aa.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsEmptyOfEffCartierBot_aede151d28a98fb7
import Theorems.hex_19.hex_78.Thm_GlobalTheory_Principalise_Model_isEmpty_of_effCartier_bot
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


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
namespace GlobalTheory.Principalise.Model
theorem _root_.solution {k : Type} [Field k] (d : ℕ) {Y : Scheme.{0}} (f : Y ⟶ Sp k) : ¬ Concl d f ⊥ := by
  rintro ⟨Y', s, h, -, -, -, -, hE, -⟩
  rw [Scheme.IdealSheafData.comap_bot] at hE
  exact (isEmpty_of_effCartier_bot hE).false (Nonempty.some inferInstance)
end GlobalTheory.Principalise.Model
