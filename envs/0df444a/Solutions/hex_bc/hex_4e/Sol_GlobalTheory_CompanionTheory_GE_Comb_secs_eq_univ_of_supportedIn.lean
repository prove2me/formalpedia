-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Comb.secs_eq_univ_of_supportedIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T23:44:33.885565+00:00
-- url     : https://prove2.me/submissions/a34931c4-1bf9-4a8b-aa44-40467694a2b4

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_d7.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectPullbackSections
import Definitions.hex_e0.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecsMapArrow
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_ef.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesSubobjectStatement
import Definitions.hex_27.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProperInfIdealSheavesStatement
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ
import Theorems.hex_4f.hex_d1.Thm_GroundTheory_Arith_SchemeCoh_mem_range_app_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Comb
noncomputable section
variable {X : Scheme.{0}} {E : X.Modules}
namespace GlobalTheory.CompanionTheory.GE.Comb
theorem _root_.solution (hE : E.IsQuasicoherent) {S : Subobject E} (hS : QC S) {T : Set X}
    (h : Scheme.Modules.SupportedIn (cokernel S.arrow) T) {U : X.Opens} (hU : IsAffineOpen U)
    (hd : Disjoint (U : Set X) T) : secs S U = Set.univ := by
  haveI : E.IsQuasicoherent := hE
  haveI : (S : X.Modules).IsQuasicoherent := hS
  refine Set.eq_univ_of_forall fun x => ?_
  exact (mem_range_app_iff S.arrow hU x).2 (h U hd _)
end GlobalTheory.CompanionTheory.GE.Comb
