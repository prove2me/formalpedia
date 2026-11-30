-- Prove2me | solution 1 for ModelDimension.Tan.pt_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:31:38.105821+00:00
-- url     : https://prove2.me/submissions/2fe1af4e-b3ed-414d-a724-8dd7c4b0da87

import Mathlib
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_b8.hex_ff.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsCorr
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Tan
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (IsGrpPullback pushHom preHom)
variable {R : Type} [CommRing R]
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {F : Type} [CommRing F]
namespace ModelDimension.Tan
theorem _root_.solution {x : Spec (CommRingCat.of F) ⟶ X} {Li : Type} [AddCommGroup Li] [Module F Li]
    (M : LieModel G x Li) {r : ℕ} (g : Fin r → Li) : M.pt (∑ i, g i) = (List.ofFn fun i => M.pt (g i)).prod := by
  have h0 : M.pt 0 = 1 := by
    have := M.add 0 0
    rw [add_zero] at this
    exact left_eq_mul.1 this
  have hl : ∀ l : List Li, M.pt l.sum = (l.map M.pt).prod := fun l => by
    induction l with
    | nil => simpa using h0
    | cons a l ih => simp [M.add, ih]
  rw [← List.sum_ofFn, hl, List.map_ofFn]
  rfl
end ModelDimension.Tan
