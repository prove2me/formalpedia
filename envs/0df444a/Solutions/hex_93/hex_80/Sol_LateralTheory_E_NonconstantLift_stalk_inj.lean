-- Prove2me | solution 1 for LateralTheory.E.NonconstantLift.stalk_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:05:52.722924+00:00
-- url     : https://prove2.me/submissions/533e42ba-2f40-42c6-bb88-c754257f83fa

import Definitions.hex_f7.hex_d3.Def_Development_EtaleCohomology_EtaleSheaves_QuotientFieldNonconstantLift
import Definitions.hex_82.hex_47.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RingKrullDimQuotientEqOfMemMinimalPrimes
import Definitions.hex_16.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafLiftNonconstOf
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.NonconstantLift
namespace LateralTheory.E.NonconstantLift
theorem _root_.solution {X : Scheme.{0}} [IsIntegral X] {x : X} (hx : x = genericPoint X) {T : CommRingCat}
    [Nontrivial T] (f : X.presheaf.stalk x ⟶ T) : Function.Injective f.hom := by
  subst hx
  exact (f.hom : X.functionField →+* T).injective
end LateralTheory.E.NonconstantLift
