-- Prove2me | solution 1 for GlobalTheory.MemLoc.phi_fixed_eq_padicInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:55.258369+00:00
-- url     : https://prove2.me/submissions/9b6b0f0e-2ba7-4a54-9e88-91c4fa683058

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_7b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsBdRPlusSectionOfTheta
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_97.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFixedEqPadicInt
import Theorems.hex_e3.hex_35.Thm_GlobalTheory_MemLoc_PhiFix_fixed_of_mod
import Theorems.hex_d7.hex_03.Thm_GlobalTheory_MemLoc_PhiFix_phiA_alg
import Theorems.hex_cb.hex_3e.Thm_P2M_GlobalTheory_MemLoc_PhiFix__A_zA_ad608dc969ee
import Theorems.hex_0e.hex_7e.Thm_GlobalTheory_MemLoc_PhiFix_fixed_mod
import Theorems.hex_db.hex_fb.Thm_GlobalTheory_MemLoc_acris_basic
import Theorems.hex_08.hex_39.Thm_P2M_FrobeniusGeneratorA_Bridge__A_zA_8036cf360253


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc
namespace GlobalTheory.MemLoc
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], ∀ x : Per.Acris l, phiA l x = x → ∃ z : ℤ_[l], x = algebraMap (Per.Ainf l) (Per.Acris l) (Per.zA l z) :=
  fun l _ x hx => PhiFix.fixed_of_mod l (phiA l) ((algebraMap (Per.Ainf l) (Per.Acris l)).comp (Per.zA l))
    (fun z => (PhiFix.phiA_alg l _).trans (congrArg _ (PhiFix.φA_zA l z)))
    (acris_basic l).1.toIsHausdorff (acris_basic l).2.1 (PhiFix.fixed_mod l) x hx
end GlobalTheory.MemLoc
