-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KIso.k_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:14:52.679538+00:00
-- url     : https://prove2.me/submissions/fd19dc52-c2b7-4b5a-a72c-b428e3e99159

import Mathlib
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_9d.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsChartFromCoordinatesStatement
import Definitions.hex_27.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijectiveStatement
import Definitions.hex_47.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijectiveStatement
import Definitions.hex_b0.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltrationStatement
import Definitions.hex_d9.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteModulesSerreClassStatement
import Definitions.hex_2a.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SerreClassOfCechSpectralSequenceStatement
import Definitions.hex_86.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFiniteStatement
import Definitions.hex_79.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverHigherCohomologyVanishesStatement
import Definitions.hex_2b.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechVanishingFromCoverStatement
import Definitions.hex_67.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSmoothCoordinateCoverStatement
import Definitions.hex_3c.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoordinatesRestrictAffineOpenStatement
import Definitions.hex_58.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsGoodStatement
import Definitions.hex_c5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartDividedPowersGradedConstantStatement
import Definitions.hex_14.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationPropertyStatement
import Definitions.hex_ae.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeCohomologyStatement
import Definitions.hex_22.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphismStatement
import Definitions.hex_e2.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenFiniteInfIffStatement
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_CompanionTheory_KIso_toSq_bij
import Theorems.hex_b5.hex_82.Thm_GlobalTheory_CompanionTheory_KIso_toSq_bij_bot
import Theorems.hex_cd.hex_cb.Thm_GlobalTheory_CompanionTheory_KIso_tower_vanish
import Theorems.hex_4a.hex_ba.Thm_GlobalTheory_CompanionTheory_KIso_chain_zero
import Theorems.hex_da.hex_52.Thm_GlobalTheory_CompanionTheory_KIso_chain_bij
import Theorems.hex_ce.hex_76.Thm_GlobalTheory_CompanionTheory_KIso_chain_comm
import Theorems.hex_93.hex_46.Thm_GlobalTheory_CompanionTheory_KIso_fil_iff
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KIso
namespace GlobalTheory.CompanionTheory.KIso
theorem _root_.solution : KH.LocGr → KH.LocVan → KH.PolyTf → KH.GlobSerreSt → KH.GlobVanSt → KH.GrAff → ∀ {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) (U : Cov q) (s : ℕ)
    (hs : ∀ α, U.d α < s) (𝒱 : Set X.Opens) (h𝒱 : sSup 𝒱 = ⊤) (j : ℕ), Function.Bijective (resK q (KS q s 𝒱) j) ∧
      ∀ r ≤ s, ∀ x : HdR q j, x ∈ FilR q j r ↔ quoK q (KS q s 𝒱) r j x = 0 := by
  intro hG _ hP _ hV _ K _ _ X q U s hs 𝒱 h𝒱 j
  refine ⟨?_, fun r hr x => ?_⟩
  · have hA := (chain_bij q s 𝒱 h𝒱 0 (s : ℤ) le_rfl j).comp
      (toSq_bij _ _ (fun T => T.pdPow_zero) (tower_vanish q hG hP hV U s hs) j)
    have hB := toSq_bij_bot (sFil (KS q s 𝒱) 0) (sFil (KS q s 𝒱) (s : ℤ)) (fun T => T.obj.pdPow_zero)
      (fun T => by
        have h := T.property.1.1
        change T.obj.pdPow ((s : ℤ).toNat) = ⊥
        rw [Int.toNat_natCast]
        exact h) j
    refine (Function.Bijective.of_comp_iff' hB _).1 ?_
    have e : ∀ x : HdR q j, (toSq (sFil (KS q s 𝒱) 0) (sFil (KS q s 𝒱) (s : ℤ)) fun T => T.obj.pdPow_zero).pull j
        (resK q (KS q s 𝒱) j x) = chain q s 𝒱 0 (s : ℤ) j
        ((toSq (thFil _ 0) (thFil _ (s : ℤ)) fun T => T.pdPow_zero).pull j x) :=
      fun x => (chain_comm q s 𝒱 (s : ℤ) j x).symm
    refine ⟨fun a b hab => hA.1 ?_, fun y => ?_⟩
    · exact (e a).symm.trans (hab.trans (e b))
    · obtain ⟨x, hx⟩ := hA.2 y
      exact ⟨x, (e x).trans hx⟩
  · have e : quoK q (KS q s 𝒱) r j x = chain q s 𝒱 0 (r : ℤ) j
        ((toSq (thFil _ 0) (thFil _ (r : ℤ)) fun T => T.pdPow_zero).pull j x) := (chain_comm q s 𝒱 (r : ℤ) j x).symm
    rw [e, ← chain_zero q s 𝒱 0 (r : ℤ) j, (chain_bij q s 𝒱 h𝒱 0 (r : ℤ) (by exact_mod_cast hr) j).1.eq_iff]
    exact fil_iff q j r x
end GlobalTheory.CompanionTheory.KIso
