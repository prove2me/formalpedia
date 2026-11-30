-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.mul_wRev_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:11.873693+00:00
-- url     : https://prove2.me/submissions/e438ffc3-f7d2-491d-8cfd-28b149ac0528

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.SplitWeil ValuativeRel Matrix
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType
variable {R : Type} [CommRing R] {m : ℕ}
namespace DiscreteGroups.sglob.DzType
theorem _root_.solution (M : GL (Fin m) R) (i j : Fin m) :
    ((M * wRev R m : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j = (M : Matrix (Fin m) (Fin m) R) i (Fin.rev j) := by
  rw [Units.val_mul, Matrix.mul_apply, Fintype.sum_eq_single (Fin.rev j)]
  · show _ * (1 : Matrix (Fin m) (Fin m) R) (Fin.rev (Fin.rev j)) j = _
    rw [Fin.rev_rev, Matrix.one_apply_eq, mul_one]
  · intro l hl
    have : Fin.rev l ≠ j := fun h => hl (by rw [← h, Fin.rev_rev])
    simp [wRev, this]
end DiscreteGroups.sglob.DzType
