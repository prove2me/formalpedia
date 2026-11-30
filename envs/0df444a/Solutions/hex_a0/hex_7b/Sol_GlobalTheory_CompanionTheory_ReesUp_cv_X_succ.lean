-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.cv_X_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:14:47.505277+00:00
-- url     : https://prove2.me/submissions/b2393a65-8ef2-42dc-b354-64a067ec5da6

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero
import Theorems.hex_a9.hex_dd.Thm_CrystallineSemistableComparison_B_Flt_X_smul_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReesUp
open GlobalTheory.CatH (face toLast)
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace GlobalTheory.CompanionTheory.ReesUp
theorem _root_.solution {T : C} (x : Φ.rees.obj T) (r : ℕ) :
    (cv Φ ((X : ℤ[X]) • x) (r + 1)).1 = Φ.μ • (cv Φ x r).1 := Flt.X_smul_succ Φ T x r
end GlobalTheory.CompanionTheory.ReesUp
