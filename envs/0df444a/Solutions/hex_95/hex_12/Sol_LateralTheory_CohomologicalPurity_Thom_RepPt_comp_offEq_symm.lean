-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Thom.RepPt.comp_offEq_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:09:17.838612+00:00
-- url     : https://prove2.me/submissions/f2b51a2c-350e-45af-99c1-922ba7e91792

import Definitions.hex_db.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafTailRep0OfVec
import Definitions.hex_88.hex_76.Def_Development_EtaleCohomology_CohomologicalPurity_LeafRepPtPf
import Theorems.hex_d6.hex_44.Thm_LateralTheory_CohomologicalPurity_Thom_RepPt_comp_specEq
import Theorems.hex_be.hex_ba.Thm_P2M_LateralTheory_CohomologicalPurity_Thom_RepPt_offEq_symm___91674e96ebc7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom
open LateralTheory.CohomologicalPurity.Thom.RepPt
namespace LateralTheory.CohomologicalPurity.Thom.RepPt
theorem _root_.solution {V U : Scheme.{0}} (f : V ⟶ U) (B : Type) [CommRing B] {ι : Type} (S : ι → B) (J : Ideal B)
    (hJ : J = Ideal.span (Set.range S)) φ ψ (h : ψ.1 = φ.1 ≫ f.appTop) :
    f ≫ (offEq U B S J hJ).symm φ = (offEq V B S J hJ).symm ψ := by
  rw [← cancel_mono (off B J).ι, Category.assoc, offEq_symm_ι, offEq_symm_ι, comp_specEq, h]
end LateralTheory.CohomologicalPurity.Thom.RepPt
