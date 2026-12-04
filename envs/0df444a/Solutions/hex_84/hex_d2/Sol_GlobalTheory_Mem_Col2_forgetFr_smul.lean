-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.forgetFr_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:13:00.998261+00:00
-- url     : https://prove2.me/submissions/0cb3bcbf-f3d7-4c58-9002-c514007e4ad6

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_6a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimes
import Definitions.hex_5f.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsSmulOfDecoEq
import Definitions.hex_c8.hex_19.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CardStabilizerForgetFr
import Theorems.hex_32.hex_a4.Thm_GlobalTheory_Mem_Col2_frBe_move

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.TopStep
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG Q : Finset (HeightOneSpectrum (𝓞 E))}
namespace GlobalTheory.Mem.Col2
theorem _root_.solution (a : UF E n × GLG E n SG × GLQ E n Q) (p : DecoF E n ST SG Q) :
    forgetFr (a • p) = (a.1, redGQ E n SG Q a.2) • forgetFr p := by
  apply Subtype.ext
  ext1
  · rfl
  · rfl
  · funext w x
    show (forgetDeco (a • p)).be w x = (redGQ E n SG Q a.2 w).1.mulVec ((forgetDeco p).be w (a.1.1.symm x))
    by_cases h : w.1 ∈ SG
    · rw [forgetDeco_be_of_mem _ w h, forgetDeco_be_of_mem _ w h, redGQ_of_mem _ w h]
      rfl
    · rw [forgetDeco_be_of_not _ w h, forgetDeco_be_of_not _ w h, redGQ_of_not _ w h]
      exact frBe_move _ _ _ x
end GlobalTheory.Mem.Col2
