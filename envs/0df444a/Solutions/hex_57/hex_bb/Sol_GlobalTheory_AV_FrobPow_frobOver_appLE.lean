-- Prove2me | solution 1 for GlobalTheory.AV.FrobPow.frobOver_appLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:02:45.404237+00:00
-- url     : https://prove2.me/submissions/e52b4155-3ebe-4f3b-a3e8-209bb74bc58e

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_16.hex_36.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NotFrobGUnitRat
import Definitions.hex_60.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobOverPtOver
import Definitions.hex_91.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusEndomorphism
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_86.hex_e2.Thm_GlobalTheory_SecAff_rs_self
import Theorems.hex_5e.hex_70.Thm_GlobalTheory_SectionsDescent_rs_self
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.rs_self



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.FrobPow
namespace GlobalTheory.AV.FrobPow
theorem _root_.solution {k : Type} [Field k] [Fintype k] (X : Over (Sp k)) (U : X.left.Opens)
    (h : U ≤ (GlobalTheory.SS.FrobModel.frobOver X).left ⁻¹ᵁ U) (s : Γ(X.left, U)) :
    ((GlobalTheory.SS.FrobModel.frobOver X).left.appLE U U h).hom s = s ^ Fintype.card k :=
  GlobalTheory.AbLaw.rs_self (X := X.left) h (s ^ Fintype.card k)
end GlobalTheory.AV.FrobPow
