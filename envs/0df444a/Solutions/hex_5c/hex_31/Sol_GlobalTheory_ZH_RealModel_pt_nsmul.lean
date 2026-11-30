-- Prove2me | solution 1 for GlobalTheory.ZH.RealModel.pt_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:36:42.042695+00:00
-- url     : https://prove2.me/submissions/e6da0ff8-f169-49c1-b005-75d9b5e03e06

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Theorems.hex_00.hex_a0.Thm_GlobalTheory_ZH_RealModel_pt_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH
open ReciprocityTheory.ChartRestriction.G.Out Classical
open GlobalTheory.ZH.RealModel
open Inh
variable (B : Scheme.{0})
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {S : ThetaSys o Ω} (ρ : S.Real)
namespace GlobalTheory.ZH.RealModel
theorem _root_.solution (a : S.Gam) (n : ℕ) : ρ.pt (n • a) = ρ.pt a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, pt_zero]
  | succ n ih => rw [succ_nsmul, ρ.pt_add, ih, pow_succ]
end GlobalTheory.ZH.RealModel
