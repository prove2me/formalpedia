-- Prove2me | solution 1 for PositivityTheory.LocalTateOrthogonality.Bk.local_bound_a_dim
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:21:56.049732+00:00
-- url     : https://prove2.me/submissions/f08953ec-1483-4242-a19e-bcd708d6d51a

import Mathlib
import Definitions.hex_f6.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateH2OfFiniteDuality
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_d6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ActQIsLocallyConstant
import Definitions.hex_66.hex_92.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsTorRange
import Definitions.hex_88.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualQOfTopInj
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Definitions.hex_e1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsLimitOfCauchyAdicFiltration
import Definitions.hex_c9.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_H2LineOfTateH2AndCoboundaries
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
import Definitions.hex_6c.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_T2SpaceOfLatticeNhdsBasis
import Definitions.hex_d3.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GrowthGaloisInvariantsModPrimePowerLattice
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
import Definitions.hex_1f.hex_d9.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_LocalBoundOfAllInputs
import Definitions.hex_1f.hex_95.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_ExistsDivClass
import Definitions.hex_01.hex_ba.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_EquivariantB
import Definitions.hex_07.hex_a5.Def_Development_WeilBound_CoreStatements_EulerCharacteristicCounts_BkMain
import Theorems.hex_a4.hex_f0.Thm_GlobalTheory_CompanionTheory_FinCoc_finZQ_of_duality
import Theorems.hex_16.hex_70.Thm_GlobalTheory_CompanionTheory_GrowthOfInvariants_growth_galois_invariants_mod_prime_power_lattice_alt
import Theorems.hex_db.hex_00.Thm_GlobalTheory_CompanionTheory_LocDual_FinT_h1_lattice_finite_rank_eq
import Theorems.hex_a2.hex_69.Thm_GlobalTheory_T_exists_dual_lattices
import Theorems.hex_ed.hex_d7.Thm_GlobalTheory_T_goodO_adic_complete_compact_basis
import Theorems.hex_4b.hex_fe.Thm_PositivityTheory_LocalTateOrthogonality_Bk_Eul_euler_quot
import Theorems.hex_05.hex_7c.Thm_PositivityTheory_LocalTateOrthogonality_Bk_bkA_core
import Theorems.hex_33.hex_38.Thm_PositivityTheory_LocalTateOrthogonality_Bk_card_lower_bound
import Theorems.hex_e5.hex_a7.Thm_PositivityTheory_LocalTateOrthogonality_Bk_forms
import Theorems.hex_de.hex_20.Thm_PositivityTheory_LocalTateOrthogonality_Bk_growth_le
import Theorems.hex_18.hex_4d.Thm_PositivityTheory_LocalTateOrthogonality_Bk_stable_pow
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
namespace PositivityTheory.LocalTateOrthogonality.Bk
theorem euler_le (hT : Formalism.GaloisCohomology.LocalTateDualityK) (hE : Formalism.GaloisCohomology.LocalEulerCharK) (D : D7) (l : ℕ)
    [Fact l.Prime] (K : FinExt l) (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL]
    (O : Type) [CommRing O] [Algebra O LL] (hG : GoodO (Qp := ℚ_[l]) LL O)
    (A A' : GRep ↥(GK K) ℚ_[l] LL O) (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL)
    (hP : IsDual1 ((D.loc l).PD K) A.ρ A'.ρ P) :
    finrank LL (H1V A.ρ) ≤
      finrank LL ↥(H0V A.ρ) + finrank LL ↥(H0V A'.ρ) + finrank ℚ_[l] ↥K.1 * finrank LL A.V := by
  have hZ := GlobalTheory.CompanionTheory.FinCoc.finZQ_of_duality hT hE D l K
  obtain ⟨-, hLat⟩ := GlobalTheory.T.exists_dual_lattices D l K
  obtain ⟨LA, LA', hd, -⟩ := hLat LL O hG A A' P hP
  obtain ⟨hfin, hrank⟩ := FinT.h1_lattice_finite_rank_eq D l K hZ
  obtain ⟨-, hr⟩ := hrank LL O hG A LA
  obtain ⟨⟨hdom, hdvr, -⟩, -⟩ := id hG
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨-, hres, -⟩ := GlobalTheory.T.goodO_adic_complete_compact_basis l LL O hG ϖ hϖ
  have hq : 2 ≤ Nat.card (O ⧸ Ideal.span {ϖ}) := by
    have : Nontrivial (O ⧸ Ideal.span {ϖ}) :=
      Ideal.Quotient.nontrivial_iff.mpr (by
        rw [Ne, Ideal.span_singleton_eq_top]
        exact hϖ.not_isUnit)
    exact Finite.one_lt_card
  obtain ⟨C, h0⟩ := GlobalTheory.CompanionTheory.GrowthOfInvariants.growth_galois_invariants_mod_prime_power_lattice_alt D l K hfin LL O hG A LA ϖ hϖ
  obtain ⟨C', h0'⟩ := GlobalTheory.CompanionTheory.GrowthOfInvariants.growth_galois_invariants_mod_prime_power_lattice_alt D l K hfin LL O hG A' LA' ϖ hϖ
  have h1 := card_lower_bound D l K hfin hZ LL O hG A LA ϖ hϖ
  have hE' := Eul.euler_quot hT hE D l K LL O hG A A' LA LA' P hd ϖ hϖ
  have key : finrank O (LatticeCohomology LA) ≤ finrank LL ↥(H0V A.ρ) + finrank LL ↥(H0V A'.ρ) +
      finrank LL A.V * finrank ℚ_[l] ↥K.1 :=
    growth_le (C := C) (C' := C') hq fun r =>
      have hI := stable_pow LA ϖ r
      have hI' := stable_pow LA' ϖ r
      ⟨_, _, _, (h0 r hI).2, (h0' r hI').2, h1 r hI, hE' r hI hI'⟩
  rw [hr, Nat.mul_comm (finrank ℚ_[l] ↥K.1)]
  exact key
end PositivityTheory.LocalTateOrthogonality.Bk
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module TensorProduct GlobalTheory.CompanionTheory.LocDual
open PositivityTheory PositivityTheory.LocalTateOrthogonality PositivityTheory.LocalTateOrthogonality.Bk
theorem solution : Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ D : D7, LocalSituation.adm5 D → LocalSituation.adm6 D → LocalSituation.adm7 D → LocalSituation.adm8 D → ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l), LocalSituation.bkADim ((D.loc l).PD K) → bkACore ((D.loc l).PD K) := by
  exact fun hT hE D _ _ _ h8 l _ K hdim =>
    bkA_core D h8 l K (forms hT hE D l K).2.2.2.2.2.2.2 (euler_le hT hE D l K) hdim
