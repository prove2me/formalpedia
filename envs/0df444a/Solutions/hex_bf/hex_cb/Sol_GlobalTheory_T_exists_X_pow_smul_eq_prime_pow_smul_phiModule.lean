-- Prove2me | solution 1 for GlobalTheory.T.exists_X_pow_smul_eq_prime_pow_smul_phiModule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:44:02.943468+00:00
-- url     : https://prove2.me/submissions/61113a98-f9b8-4f3f-8246-f0242ef07060

import Mathlib
import Definitions.hex_78.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsXPowSmulEqPrimePowSmulPhiModule
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_88.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsXPowSmulEqPrimePowSmulPhiModuleStatement
import Theorems.hex_2f.hex_58.Thm_GlobalTheory_BK_PhiMod_exists_X_pow_smul_eq_l_pow_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O K : Type) [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K] (l e a : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] (P : PhiMod O K l e a ι), ∀ (n : ℕ), ∀ w ∈ P.MM, ∃ w' ∈ P.MM, (X : K⟦X⟧) ^ (e * l ^ (n + 1)) • w = (l : K) ^ (l ^ n) • w' := by
  first | exact @GlobalTheory.BK.PhiMod.exists_X_pow_smul_eq_l_pow_smul | exact GlobalTheory.BK.PhiMod.exists_X_pow_smul_eq_l_pow_smul | (intros; apply GlobalTheory.BK.PhiMod.exists_X_pow_smul_eq_l_pow_smul <;> assumption)
end _root_.GlobalTheory.T
