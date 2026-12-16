-- Prove2me | solution 1 for GlobalTheory.LKTrip.HTGroup.LocPBij.psiL_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:03:21.073047+00:00
-- url     : https://prove2.me/submissions/9a0315cf-d175-4496-9a0b-b7561797ee62

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalMapInjectivity
import Definitions.hex_e7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgEquivExtendingPadicAlgCl
import Definitions.hex_ba.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicPointsSimilitudeGLProductBijective
import Theorems.hex_60.hex_5e.Thm_GlobalTheory_LKTrip_HTGroup_LocPBij_psiL_injective
import Theorems.hex_90.hex_b7.Thm_GlobalTheory_LKTrip_HTGroup_LocPBij_finrank_eq
import Theorems.hex_c6.hex_82.Thm_GlobalTheory_FinEt_IsSplitOfRank_finrank_eq
import Theorems.hex_fc.hex_77.Thm_GlobalTheory_Forms_SymSq_finrank_eq
import Theorems.hex_6c.hex_c2.Thm_GlobalTheory_IsLatticeEmb_finrank_eq
import Theorems.hex_49.hex_69.Thm_GlobalTheory_IsSymplecticBasisOfType_finrank_eq
import Theorems.hex_9e.hex_65.Thm_GlobalTheory_ZV_MapDeg_finrank_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKTrip
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LKTrip GlobalTheory.LKTrip.HTGroup GlobalTheory.LKTrip.HTGroup.LocPBij
variable {p : ℕ} [Fact p.Prime] (G : HTGroup p)
namespace GlobalTheory.LKTrip.HTGroup.LocPBij
theorem _root_.solution : Function.Bijective (psiL G) := by
  haveI : ∀ i, FiniteDimensional ℚ_[p] (Matrix (Fin G.n) (Fin G.n) (G.Fw i)) := fun i => inferInstance
  exact ⟨psiL_injective G,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (finrank_eq G)).1 (psiL_injective G)⟩
end GlobalTheory.LKTrip.HTGroup.LocPBij
