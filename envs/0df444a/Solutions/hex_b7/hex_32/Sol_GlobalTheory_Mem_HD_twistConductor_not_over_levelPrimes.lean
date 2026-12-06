-- Prove2me | solution 1 for GlobalTheory.Mem.HD.twistConductor_not_over_levelPrimes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:48:00.010604+00:00
-- url     : https://prove2.me/submissions/d7ffe6f4-5ece-49e5-bedb-61ac4ebfbfb3

import Mathlib
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_e3.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupTiedOfMuIs
import Definitions.hex_f7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsApplyEqOfNormal
import Definitions.hex_c2.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistConductorNotOverLevelPrimes
import Theorems.hex_dc.hex_9a.Thm_P2M_Formalism_BasicNotions_Examples__PlacesToy_prime_mem_unique_e91ad699f71a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Fld GlobalTheory.Mem.HD NumberField IsDedekindDomain
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HD
namespace GlobalTheory.Mem.HD
theorem _root_.solution (B : Base) (T : TwDat B) (w : B.places.Pl) {v : HeightOneSpectrum (𝓞 B.host.E)} (hv : v ∈ T.Q w)
    (u : B.Word) (hp : (B.T u).Prime) : ¬ OverP B.host (B.T u) v := by
  intro ho
  obtain ⟨-, h1, -, h2⟩ := (T.psi_tw w).2.2.2 v fun h => ((T.psi_is w).ram v).1 h hv
  have := Examples₂.PlacesToy.prime_mem_unique v h1 hp (Ideal.absNorm_mem _) ho
  exact h2 (this ▸ .inr (.inr (.inr (.inr (.inl ⟨u, rfl⟩)))))
end GlobalTheory.Mem.HD
