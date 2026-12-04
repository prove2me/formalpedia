-- Prove2me | solution 1 for GlobalTheory.TopSteps.CrysRules.multV_char_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:29:25.317202+00:00
-- url     : https://prove2.me/submissions/98fd5b17-7607-4742-bc03-5893779e1931

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_3c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineQuotientTensorDual
import Definitions.hex_60.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCrysIffOfTwist
import Definitions.hex_9b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LineOfSingleJump
import Definitions.hex_17.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitSumTensorDualOfWachMonoidal
import Definitions.hex_15.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsJumpMultiset
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockCharactersCrystallineOfRules
import Definitions.hex_66.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSplit
import Definitions.hex_c8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsComponentEquiv
import Definitions.hex_e3.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorBcrisToBdR
import Definitions.hex_e9.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConcretePeriodDeRhamModuleFinrankLeStatement
import Definitions.hex_98.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFilteredStatement
import Definitions.hex_ce.hex_34.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedIsCrysAndJumpEqZeroStatement
import Definitions.hex_fd.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ReindexedFiltrationComparison
import Definitions.hex_4d.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineSumsTwistsCharactersExpectedJumps
import Theorems.hex_f6.hex_64.Thm_GlobalTheory_TopSteps_CrysRules_multV_of_only_zero
import Theorems.hex_c3.hex_9d.Thm_GlobalTheory_TopSteps_CrysRules_ddRE_ne_bot
import Theorems.hex_2b.hex_72.Thm_GlobalTheory_TopSteps_CrysRules_exists_inverse_fontaineElement_mem_fil_neg_one
import Theorems.hex_c9.hex_12.Thm_GlobalTheory_TopSteps_CrysRules_isDR
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_52.hex_f1.Thm_GlobalTheory_DeRhamSplit_finrank_split
import Theorems.hex_a1.hex_e2.Thm_GlobalTheory_T_concretePeriod_deRham_module_finrank_le
import Theorems.hex_84.hex_98.Thm_GlobalTheory_T_deRham_comparison_isFiltered


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.CrysRules
open GlobalTheory.AdmLoc Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct Module
open GlobalTheory.TwistJump GlobalTheory.Cmp.JumpDict GlobalTheory.Cmp.SmallJumps
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (T : LocTied l P AI) (K LL : FinExt l)
include T
variable {n : ℕ} (emb : ZMod n → (↥(K0 K) →ₐ[ℚ_[l]] ↥LL.1))
namespace GlobalTheory.TopSteps.CrysRules
theorem _root_.solution (hc : Nat.card (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) = finrank ℚ_[l] ↥K.1)
    (θ : ↥(GK K) →* (↥LL.1)ˣ) (hθ : IsCrys (P.PD K) (charRep θ)) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (h : ∀ a, IsJumpV (P.PD K) (charRep θ) τ a → a = 0) (a : ℤ) :
    multV (P.PD K) (charRep θ) τ a = (({0} : Multiset ℤ).count a : ℤ) := by
  classical
  haveI := (P.PD K).finK
  have hdr := isDR T K LL _ hθ
  haveI := (GlobalTheory.T.concretePeriod_deRham_module_finrank_le l P AI T K LL ↥LL.1 (charRep θ)).1
  obtain ⟨m, k, β, d, hd, h1⟩ := GlobalTheory.T.deRham_comparison_isFiltered l P AI T K LL ↥LL.1 (charRep θ) hdr 0 1
    ⟨1 ⊗ₜ ⟨1, (P.PD K).one_mem⟩, rfl⟩
  have hpos : ∀ τ', 1 ≤ finrank ↥LL.1 (DdRE (P.PD K) (charRep θ) τ') := fun τ' => by
    haveI : FiniteDimensional ↥LL.1 (DdRE (P.PD K) (charRep θ) τ') :=
      Submodule.finiteDimensional_of_le (S₂ := DdR (P.PD K) (charRep θ)) inf_le_left
    rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
    exact ddRE_ne_bot (P.PD K) (exists_inverse_fontaineElement_mem_fil_neg_one T K) (charRep θ) (fun g => (θ g : ↥LL.1)) (fun _ _ => rfl) k β d
      (fun i => ⟨(hd i).1, (hd i).2.1⟩) h1 τ'
  rw [Nat.card_eq_fintype_card] at hc
  have hsum := (GlobalTheory.DeRhamSplit.finrank_split (P.PD K) hc (charRep θ)).1
  rw [hdr, finrank_self, mul_one, ← hc, ← Finset.card_univ, Finset.card_eq_sum_ones] at hsum
  have hone := (Finset.sum_eq_sum_iff_of_le fun τ' _ => hpos τ').1 hsum τ (Finset.mem_univ _)
  rw [multV_of_only_zero (P.PD K) _ τ h, ← hone, Multiset.count_singleton]
  split_ifs <;> rfl
end GlobalTheory.TopSteps.CrysRules
