-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.ZariskiRelativeForms.upTo_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T12:41:36.196824+00:00
-- url     : https://prove2.me/submissions/5dd42111-c299-4cf7-9d76-186a7bc32899

import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
import Definitions.hex_c6.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_ZarRelOf
import Theorems.hex_35.hex_09.Thm_CrystallineSemistableComparison_P_upTo_alg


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.ZariskiRelativeForms
open AffineRelativeForms
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)
namespace CrystallineSemistableComparison.Onto.ZariskiRelativeForms
theorem _root_.solution {M N : Type 1} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    CrystallineSemistableComparison.UpTo (1 : R) f ↔ Function.Bijective f :=
  (CrystallineSemistableComparison.P.upTo_alg f (LinearMap.id : N →ₗ[R] N) 1 1).2.2.2.2
end CrystallineSemistableComparison.Onto.ZariskiRelativeForms
