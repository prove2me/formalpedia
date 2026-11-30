-- Prove2me | solution 1 for GlobalTheory.SerreField.hasGen_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:58:51.563874+00:00
-- url     : https://prove2.me/submissions/690586e8-a5a1-4daa-abd5-034280b598d9

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_e3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_HasEnoughRootsOfUnityGlobalSections
import Definitions.hex_e9.hex_39.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsOddNeZero
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_f5.hex_a9.Thm_GlobalTheory_MulPull_HasGen_of_formEq
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SerreField
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.MulPull
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] [IsCommMonObj A]
variable {A}
omit [GrpObj A] [IsCommMonObj A]
namespace GlobalTheory.SerreField
theorem _root_.solution {L : LB A.left} (hL : L.IsLB) (σ : A ≅ A)
    (h : HasGen L (K := Fin 2) ![σ.hom.left, 𝟙 A.left] ![1, -1]) (m : ℕ) :
    HasGen L (K := Fin 2) ![(iter σ m).hom.left, 𝟙 A.left] ![1, -1] := by
  induction m with
  | zero =>
    exact (h.mul h.inv).of_formEq hL (fun U _ f => by
      simp [Fin.prod_univ_succ, Fintype.prod_sum_type, iter])
  | succ m ih =>
    exact ((h.pull (iter σ m).hom.left).mul ih).of_formEq hL (fun U _ f => by
      simp [Fin.prod_univ_succ, Fintype.prod_sum_type, iter])
end GlobalTheory.SerreField
