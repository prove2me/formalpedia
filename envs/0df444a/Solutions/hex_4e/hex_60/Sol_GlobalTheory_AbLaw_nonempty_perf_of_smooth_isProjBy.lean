-- Prove2me | solution 1 for GlobalTheory.AbLaw.nonempty_perf_of_smooth_isProjBy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:19:34.362835+00:00
-- url     : https://prove2.me/submissions/dae45971-1a11-45e6-b4a1-a300dd33433d

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_92.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_VeryAmpleCompactQuasiSeparatedAffineChartsStatement
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveCechComplexLineBundleStatement
import Definitions.hex_69.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ThreeTermComplexOfProjectiveCechModelStatement
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProj
import Theorems.hex_76.hex_65.Thm_GlobalTheory_T_exists_finite_projective_cechComplex_lineBundle
import Theorems.hex_a3.hex_a6.Thm_GlobalTheory_T_threeTermComplex_of_projective_cech_model
import Theorems.hex_39.hex_df.Thm_GlobalTheory_T_veryAmple_compact_quasiSeparated_affine_charts
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.AbLaw
namespace GlobalTheory.AbLaw
theorem _root_.solution :
    ∀ (R : Type) [CommRing R] (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of R)),
      Smooth f → IsProjBy f → ∀ M : LB X, M.IsLB → Nonempty (Perf f M) := by
  intro R _ X f hf hp M hM
  obtain ⟨H, hH, m, s, hs⟩ := hp
  obtain ⟨K, φ, hK⟩ := GlobalTheory.T.exists_finite_projective_cechComplex_lineBundle R X f H m s M hH hM hs hf
  exact GlobalTheory.T.threeTermComplex_of_projective_cech_model R X f M (Fin (m + 1)) (fun i => nonzeroLocus (s i)) K φ hM hs.1
    (GlobalTheory.T.veryAmple_compact_quasiSeparated_affine_charts R X f H m s hH hs).2.2 hK
end GlobalTheory.AbLaw
