-- Prove2me | solution 2 for GlobalTheory.TateDualFil.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:17:47.324761+00:00
-- url     : https://prove2.me/submissions/6a2c7ab2-4680-4067-8233-2a2df9424480

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_dc.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankPeriodFunctorCoeffBaseChangeStatement
import Definitions.hex_b2.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExtEmbeddingSplitting
import Definitions.hex_23.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepresentationHomFiniteDimensional
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_5b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateDualDeRhamAndFilZeroDimAll
import Theorems.hex_c7.hex_f0.Thm_GlobalTheory_TateDualFil_tateDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.TateDualFil
namespace GlobalTheory.TateDualFil
theorem _root_.solution : ∀ D : D7, Formalism.MainNotions.LocalSituation.adm8 D := by
  intro D l _ K
  refine ⟨fun LL _ _ _ O _ _ hO A A' m h hm => ?_, fun LL _ _ _ O _ _ hO A A' m h hm => ?_⟩
  · haveI := hO.2.1
    exact (tateDual l (D.loc l) (D.locA l) (D.locT l) K LL A.ρ A'.ρ m h hm).1
  · haveI := hO.2.1
    exact (tateDual l (D.loc l) (D.locA l) (D.locT l) K LL A.ρ A'.ρ m h hm).2
end GlobalTheory.TateDualFil
