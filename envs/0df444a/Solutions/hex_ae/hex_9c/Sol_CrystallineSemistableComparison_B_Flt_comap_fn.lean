-- Prove2me | solution 1 for CrystallineSemistableComparison.B.Flt.comap_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:15:17.076134+00:00
-- url     : https://prove2.me/submissions/492c9f4f-b71a-4f7f-a399-817ea42fb63e

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Polynomial
universe w w' v u v' u'
open CrystallineSemistableComparison CrystallineSemistableComparison.B
open CH
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
open CrystallineSemistableComparison.B.Flt
variable {F : C ⥤ ModuleCat.{w} R} (Φ : Flt F)
namespace CrystallineSemistableComparison.B.Flt
theorem _root_.solution (G : C' ⥤ C) (r : ℕ) : ((Φ.comap G).S r).fn = G ⋙ (Φ.S r).fn := rfl
end CrystallineSemistableComparison.B.Flt
