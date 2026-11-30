-- Prove2me | solution 1 for GlobalTheory.EulerCharH1.finite_and_finrank_H1V
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:09:00.374391+00:00
-- url     : https://prove2.me/submissions/4d1d9acb-43fe-4adb-ba49-8ccaca89c1ba

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_2d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMutuallyDualStableLatticesStatement
import Definitions.hex_39.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeIndexGrowthStatement
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GrowthGaloisInvariantsModPrimePowerLatticeStatement
import Definitions.hex_30.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1ReductionIndexBoundDualStatement
import Definitions.hex_54.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1LatticeRankGrowthStatement
import Definitions.hex_3a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteH1PeriodDatumStatement
import Definitions.hex_21.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoefficientRingIntegersCompactAdicPropertiesStatement
import Definitions.hex_65.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankH1DualPair
import Theorems.hex_91.hex_b7.Thm_GlobalTheory_EulerCharH1_stableSub_span_smul
import Theorems.hex_28.hex_00.Thm_GlobalTheory_EulerCharH1_two_le_card
import Theorems.hex_0c.hex_13.Thm_GlobalTheory_EulerCharH1_eq_of_bounds
import Theorems.hex_e4.hex_6c.Thm_GlobalTheory_T_H1_lattice_index_growth_of_tateDuality_eulerChar
import Theorems.hex_ec.hex_19.Thm_GlobalTheory_T_H1_lattice_rank_growth_of_goodO
import Theorems.hex_f1.hex_c9.Thm_GlobalTheory_T_H1_reduction_index_bound_of_tateDuality
import Theorems.hex_1a.hex_d6.Thm_GlobalTheory_T_exists_mutuallyDual_stable_lattices
import Theorems.hex_f0.hex_ac.Thm_GlobalTheory_T_finite_H1_period_datum
import Theorems.hex_4a.hex_31.Thm_GlobalTheory_T_growth_galois_invariants_mod_prime_power_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
open GlobalTheory GlobalTheory.EulerCharH1
namespace GlobalTheory.EulerCharH1
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (l : ℕ) [Fact l.Prime] (P : LocPrime l), ∀ (K : FinExt l) (LL : Type) [Field LL]
    [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O] [Algebra O LL],
    GoodO (Qp := ℚ_[l]) LL O → ∀ (A A' : GRep ↥(GK K) ℚ_[l] LL O)
    (m : A.V →ₗ[LL] A'.V →ₗ[LL] LL), IsDual1 (P.PD K) A.ρ A'.ρ m →
    Module.Finite LL (H1V A.ρ) ∧ finrank LL (H1V A.ρ) = finrank LL ↥(H0V A.ρ) +
      finrank LL ↥(H0V A'.ρ) + finrank ℚ_[l] ↥K.1 * finrank LL A.V := by
  intro hTD hEC l _ P K LL _ _ _ O _ _ hO A A' m hm
  obtain ⟨LA, LA', hLL, -⟩ := GlobalTheory.T.exists_mutuallyDual_stable_lattices l P K LL O hO A A' m hm
  have hfinT : Module.Finite O (LatticeCohomology LA) := GlobalTheory.T.finite_H1_period_datum hTD l P K LL O hO A LA
  obtain ⟨hfinV, C1, -, hX⟩ := GlobalTheory.T.H1_lattice_rank_growth_of_goodO l K LL O hO A LA hfinT
  obtain ⟨C2, -, hY⟩ := GlobalTheory.T.H1_reduction_index_bound_of_tateDuality hTD l P K LL O hO A A' LA LA' m hLL
  obtain ⟨C3, -, hH⟩ := GlobalTheory.T.growth_galois_invariants_mod_prime_power_lattice l K LL O hO A LA
  obtain ⟨C4, -, hH'⟩ := GlobalTheory.T.growth_galois_invariants_mod_prime_power_lattice l K LL O hO A' LA'
  exact ⟨hfinV, eq_of_bounds _ _ _ _ (two_le_card l LL O hO) hX
    (fun r => hY r (stableSub_span_smul LA _))
    (fun r => GlobalTheory.T.H1_lattice_index_growth_of_tateDuality_eulerChar hTD hEC l P K LL O hO A A' LA LA' m hLL r
      (stableSub_span_smul LA _) (stableSub_span_smul LA' _))
    (fun r => hH r (stableSub_span_smul LA _)) (fun r => hH' r (stableSub_span_smul LA' _))⟩
end GlobalTheory.EulerCharH1
