-- Prove2me | solution 1 for UpperTheory.Gal.G3.coverLow_of_cov
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:55:59.824266+00:00
-- url     : https://prove2.me/submissions/6bb373a1-0cf7-4d72-a7c4-ee0ce1e36b26

import Definitions.hex_ed.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_SplitDesc
import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_64.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_JumpStepOf
import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CoverOf
import Definitions.hex_a1.hex_27.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_CoverLowOfCov
import Theorems.hex_5a.hex_d7.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry NumberField IsDedekindDomain GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open UpperTheory.Gal.Int.Geo PositivityTheory.AutomorphicGaloisHodgeTate.G8
universe u
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G3
namespace UpperTheory.Gal.G3
theorem _root_.solution (hC : CoverOf) (hL : LowCov) : CoverLow := fun hG E _ _ l _ H θ w C D K τK hτ n =>
  hC hG l K (bcAlong (low D) τK) id (hL E l H θ w C D K τK hτ) n
end UpperTheory.Gal.G3
