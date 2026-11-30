-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.wRev_conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:08:27.443619+00:00
-- url     : https://prove2.me/submissions/33ea01e9-f629-41f5-bf61-5267d6ba5771

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_01.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsGenericDetRepTwo_461173a5118a9903
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_3e.hex_e7.Def_Development_DiscreteGroups_GlobalIrreducibility_DzGenMat
import Theorems.hex_af.hex_79.Thm_DiscreteGroups_sglob_DzType_wRev_mul_apply
import Theorems.hex_50.hex_d7.Thm_DiscreteGroups_sglob_DzType_mul_wRev_apply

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
    ((wRev R m * M * wRev R m : GL (Fin m) R) : Matrix (Fin m) (Fin m) R) i j =
      (M : Matrix (Fin m) (Fin m) R) (Fin.rev i) (Fin.rev j) := by
  rw [mul_wRev_apply, wRev_mul_apply]
end DiscreteGroups.sglob.DzType
