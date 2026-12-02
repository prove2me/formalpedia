-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.MuListPf.dvd_of_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T17:11:19.654602+00:00
-- url     : https://prove2.me/submissions/29151522-a6f5-4e73-85a3-28eaed2ca9c6

import Definitions.hex_f9.hex_f6.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
import Definitions.hex_c4.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryLocalization
import Definitions.hex_81.hex_88.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyPrimaryPartBasic
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_9b.hex_52.Def_Development_EtaleCohomology_TateTwists_MuRootListProductOneSumEtaleLocallyZero
import Theorems.hex_f0.hex_70.Thm_LateralTheory_Fin_EtaleLocalPropertyBasicClosure_intersectionNumber_baseChange
import Theorems.hex_40.hex_3a.Thm_LateralTheory_Fin_EtalePrimitiveRootsExistLocally_intersectionNumber_baseChange
import Theorems.hex_9a.hex_af.Thm_LateralTheory_Fin_PrimitiveRootsOfUnityBasicIdentities_intersectionNumber_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MuListPf
namespace LateralTheory.EtaleFoundations.MuListPf
theorem _root_.solution (q : ℕ) [NeZero q] (B : Type) [CommRing B] [Nontrivial B] (ζ : Prim q B) (n : ℕ)
    (h : ζ.1 ^ n = 1) : q ∣ n := by
  obtain ⟨-, -, h3, -, -, -⟩ := LateralTheory.Fin.PrimitiveRootsOfUnityBasicIdentities.intersectionNumber_baseChange q B
  by_contra hn
  have := h3 ζ n 0 (by rwa [Nat.modEq_zero_iff_dvd])
  rw [h, pow_zero, sub_self] at this
  exact not_isUnit_zero this
end LateralTheory.EtaleFoundations.MuListPf
