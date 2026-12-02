-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KummerPrimitive.cechTriple_face_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T10:29:21.141417+00:00
-- url     : https://prove2.me/submissions/b766ac6e-52cb-4fb6-94ac-ee1ee31c4e3f

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_86.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechTripleSubfaceZero
import Theorems.hex_32.hex_da.Thm_GlobalTheory_CompanionTheory_KummerPrimitive_cechPt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KummerPrimitive
variable (hC : CechPt) {Y X : Scheme.{0}} (f : Y ⟶ X) {V V' : Scheme.{0}}
include hC
namespace GlobalTheory.CompanionTheory.KummerPrimitive
theorem _root_.solution (b c e : V ⟶ Y) (h : b ≫ f = c ≫ f) (h' : c ≫ f = e ≫ f) :
    (pt2 f b c e h h').face 0 = pt1 f c e h' := by
  refine ((hC Y X f 2 V).2.2 _ _ _).2.2 1 (SimplexCategory.δ 0) |>.trans (cechPt_congr _ _ _ _ h ?_)
  intro i; fin_cases i <;> rfl
end GlobalTheory.CompanionTheory.KummerPrimitive
