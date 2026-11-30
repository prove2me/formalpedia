-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ReesUp.comp_unAug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:10.177511+00:00
-- url     : https://prove2.me/submissions/28fef5d0-1a38-445a-aff0-28a8a3b8aa14

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_e0.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompShiftZero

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
theorem _root_.solution (G : C' ⥤ C) (T : C) (x : Φ.rees.obj T) (r : ℕ) :
    comp ((Φ.comap G).comap (StructuredArrow.proj T G)) r (unAug Φ.rees G T x) =
      unAug (Φ.S r).fn G T (cv Φ x r) := rfl
end GlobalTheory.CompanionTheory.ReesUp
