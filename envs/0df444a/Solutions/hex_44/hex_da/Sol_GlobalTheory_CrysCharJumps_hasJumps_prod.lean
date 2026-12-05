-- Prove2me | solution 1 for GlobalTheory.CrysCharJumps.hasJumps_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:24.905541+00:00
-- url     : https://prove2.me/submissions/4d174ee1-ff4e-45a9-9a22-9c0bbf53ff1d

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_0e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineTwistCrystallineCharacterJumpsShift
import Definitions.hex_51.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysInvAndHodgeTateJumpsNegStatement
import Definitions.hex_f9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCrystallineCharJumpOneStatement
import Definitions.hex_d4.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedCharIsCrystallineHodgeTateZeroStatement
import Definitions.hex_24.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineCharactersGivenJumpsUnramifiedTwists
import Theorems.hex_0b.hex_c1.Thm_GlobalTheory_CrysCharJumps_hasJumps_mul
import Theorems.hex_7e.hex_1d.Thm_GlobalTheory_CrysCharJumps_hasJumps_one
import Theorems.hex_35.hex_9c.Thm_GlobalTheory_CrysCharJumps_hasJumps_zpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.CrysCharJumps
open Classical
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (AI : LocAinf l P) (K LL : FinExt l)
variable {P K LL}
theorem solution (hT : LocTied l P AI)
    (ψ : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → (↥(GK K) →* (↥(OL LL))ˣ))
    (hψ : ∀ τ₀, HasJumps P K LL (ψ τ₀) (fun τ => if τ = τ₀ then 1 else 0))
    (c : (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → ℤ) (s : Finset (↥K.1 →ₐ[ℚ_[l]] ↥LL.1)) :
    HasJumps P K LL (∏ τ ∈ s, ψ τ ^ c τ) (fun τ => if τ ∈ s then c τ else 0) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    convert hasJumps_one AI hT using 1
    funext τ
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    convert hasJumps_mul AI hT (hasJumps_zpow AI hT (hψ a) (c a)) ih using 1
    funext τ
    by_cases h : τ = a
    · subst h
      simp [ha]
    · simp [h]
