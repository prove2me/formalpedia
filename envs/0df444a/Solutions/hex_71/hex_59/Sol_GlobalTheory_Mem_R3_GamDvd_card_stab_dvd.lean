-- Prove2me | solution 1 for GlobalTheory.Mem.R3.GamDvd.card_stab_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:43:46.799491+00:00
-- url     : https://prove2.me/submissions/8ee5a152-adce-4431-a7e2-77f81e81fc5f

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToLevelOfDvdTrueDGam
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabRatInjective
import Theorems.hex_42.hex_78.Thm_GlobalTheory_Mem_R3_GamDvd_stabRat_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GamDvd
attribute [local instance] starE
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG)
namespace GlobalTheory.Mem.R3.GamDvd
theorem _root_.solution (d : DecoSet X.E n ST SG) :
    Nat.card (MulAction.stabilizer (FormG Λ) d) ∣ Nat.card (autO d.1.N) :=
  Subgroup.card_dvd_of_injective (stabRat Λ d) (stabRat_injective Λ d)
end GlobalTheory.Mem.R3.GamDvd
