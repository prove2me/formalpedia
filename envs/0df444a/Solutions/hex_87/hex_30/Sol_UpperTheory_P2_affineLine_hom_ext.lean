-- Prove2me | solution 1 for UpperTheory.P2.affineLine_hom_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T23:52:43.705667+00:00
-- url     : https://prove2.me/submissions/f5f93e88-51f5-4957-bdb9-445b4bfccf4e

import Definitions.hex_6d.hex_a8.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoDefs
import Definitions.hex_ad.hex_5d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_AffineLineHomExistsUniqueOfGlobalSection
import Definitions.hex_1f.hex_e6.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MultiplicativeGroupHomExistsUniqueOfUnit
import Definitions.hex_3f.hex_e2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LocallyIsUnitOrIsUnitOfSpanPairEqTop
import Definitions.hex_07.hex_0d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_EpiFreeBiprodDescOfZariskiLocallySurjective
import Definitions.hex_ee.hex_57.Def_Development_AutomorphicArithmetic_CupPullbacks_TwoChart
import Theorems.hex_3e.hex_3e.Thm_UpperTheory_affineLine_hom_existsUnique_of_globalSection


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC UpperTheory.Pbf
noncomputable section
open UpperTheory UpperTheory.P2
variable {E : Spc}
namespace UpperTheory.P2
theorem _root_.solution {T : Scheme.{0}} {s s' : T ⟶ A1} (h : s.appTop.hom tA = s'.appTop.hom tA) : s = s' :=
  (UpperTheory.affineLine_hom_existsUnique_of_globalSection T _).unique rfl h.symm
end UpperTheory.P2
