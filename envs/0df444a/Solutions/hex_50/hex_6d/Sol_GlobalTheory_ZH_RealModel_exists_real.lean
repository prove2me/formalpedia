-- Prove2me | solution 1 for GlobalTheory.ZH.RealModel.exists_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:34:36.811932+00:00
-- url     : https://prove2.me/submissions/668a373b-a6d7-4f29-a836-a2ad991d2aa1

import Mathlib
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_f7.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LabKerUnique
import Theorems.hex_08.hex_81.Thm_GlobalTheory_ZH_RealModel_big0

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
namespace GlobalTheory.ZH.RealModel
theorem _root_.solution : ∃ S : ThetaSys ℂ ℂ, Nonempty S.Real ∧ S.Big :=
  ⟨sys0 _ (Complex.isPrimitiveRoot_exp _ (by norm_num)) (by simp) ⊤ (Algebra.FiniteType.out : (⊤ : Subalgebra ℂ ℂ).FG)
    (fun x => ⟨x, trivial, 1, trivial, by simp⟩), ⟨real0 _ _ _ _ _ _⟩, big0 _ _ _ _ _ _⟩
end GlobalTheory.ZH.RealModel
