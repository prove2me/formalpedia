-- Prove2me | solution 1 for P2M_GlobalTheory_ContraPair_Model_det_map__a38a68f40ee9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:32:23.591312+00:00
-- url     : https://prove2.me/submissions/4809266a-f74f-4850-87a4-d6e7770597e3

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_42.hex_fe.Thm_GlobalTheory_CuspRep_det_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}
namespace GlobalTheory.ContraPair.Model
theorem _root_.solution {R S : Type} [CommRing R] [CommRing S] (c : R →+* S) (k : GL (Fin a) R) :
    GeneralLinearGroup.det (GeneralLinearGroup.map c k) = Units.map c.toMonoidHom (GeneralLinearGroup.det k) :=
  by
  apply Units.ext
  rw [GlobalTheory.CuspRep.det_map]
  rfl
end GlobalTheory.ContraPair.Model
