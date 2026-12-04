-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupPairing_pairingRes_zmodMulPairing_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:31:41.79967+00:00
-- url     : https://prove2.me/submissions/9bdccaed-fbf1-4756-99c2-8b4707cbff75

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_f2.hex_58.Def_GroundTheory_ProfiniteCohomology_CupProducts_Graded
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_c6.hex_16.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseFormal
import Theorems.hex_70.hex_a5.Thm_GroundTheory_ProfCoh_pairingRes_zmodMulPairing
import Theorems.hex_39.hex_2d.Thm_GroundTheory_ProfCoh_cohomologyMap_braiding_cup
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_8b.hex_6e.Thm_GroundTheory_ProfCoh_cupPairing_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G K : Type u} [Group G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [TotallyDisconnectedSpace K] (ψ : K →* G) {n : ℕ} (D : Rep.{u} (ULift.{u} ℤ) G)
  [IsDiscreteRep (Rep.res ψ D)] [IsDiscreteRep (Rep.res ψ (zmodRep.{u} G n))] (hD : ∀ d : D, n • d = 0)
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : 1 + 1 = 2)
    (ξ : cohomology (Rep.res ψ (zmodRep.{u} G n)) 1) (η : cohomology (Rep.res ψ D) 1) :
    cupPairing (pairingRes ψ (zmodMulPairing n D hD)) h ξ η =
      -cupPairing (pairingRes ψ (zmodMulPairingRight n D hD)) h η ξ := by
  rw [pairingRes_zmodMulPairing, cupPairing_apply, cupPairing_apply, cohomologyMap_comp,
    ConcreteCategory.comp_apply, cohomologyMap_braiding_cup h h, mul_one, pow_one, neg_smul]
  erw [one_smul]
  exact map_neg _ _
end GroundTheory.ProfCoh
