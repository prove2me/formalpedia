-- Prove2me | solution 2 for GlobalTheory.PlaceOrbit.mem_plc_tw_cc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:45:51.647087+00:00
-- url     : https://prove2.me/submissions/5f8aa908-5da6-4eb3-b4e6-86206c95fa01

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_PlaceOrbit_mem_plc
import Theorems.hex_fd.hex_58.Thm_GlobalTheory_PlaceOrbit_sigmaOf_mul
import Theorems.hex_de.hex_33.Thm_GlobalTheory_PlaceOrbit_tw_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_7e.hex_61.Thm_Formalism_MainNotions_Gaps_LevGap_sigmaOf_mul
import Theorems.hex_99.hex_98.Thm_GlobalTheory_GO_PlWitt_Ov_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {R : Ranks} {H : Host R} {p n : ℕ} [hp : Fact p.Prime] {h : R.MA}
namespace GlobalTheory.PlaceOrbit
theorem _root_.solution (i : H.E →+* Qn p n) (g : R.GG) (x : 𝓞 H.E) :
    x ∈ (plc (tw H i (g * R.cc))).asIdeal ↔ H.conj • x ∈ (plc (tw H i g)).asIdeal := by
  rw [mem_plc, mem_plc, tw_apply, sigmaOf_mul]
  rfl
end GlobalTheory.PlaceOrbit
