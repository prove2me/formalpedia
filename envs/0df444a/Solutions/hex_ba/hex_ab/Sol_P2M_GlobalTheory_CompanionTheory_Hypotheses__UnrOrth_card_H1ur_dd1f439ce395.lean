-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_H1ur_dd1f439ce395
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:52:51.591098+00:00
-- url     : https://prove2.me/submissions/b48bd791-9f0a-49b9-8182-4d0c7b32d7c9

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Definitions.hex_5d.hex_01.Def_ReciprocityTheory_GaloisValuations_SeparatedDvrSecondCohomologyMem
import Theorems.hex_ec.hex_cd.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_H0_eq_ker_frobenius_sub_one_524cd97fc765
import Theorems.hex_1c.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_card_quot_range_eq_card_ker_df51017b2ea1
import Theorems.hex_b7.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_cocycle_eq_zero_5ba35e0ff50e
import Theorems.hex_55.hex_c4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_deg_of_eq_one_d7700e534e11
import Theorems.hex_82.hex_3a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_exists_pow_eq_one_289c731ac5fd
import Theorems.hex_e5.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_deg_gen_658e057ca98c
import Theorems.hex_d4.hex_77.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_eq_zero_6047bbcf0057
import Theorems.hex_0f.hex_5b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geometric_sum_mem_cocycles_02ed7d6bd5b8
import Theorems.hex_4e.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_mk_mem_H1ur_79b8d11a53b2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R : Type*} [CommRing R] {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
  {M : Type*} [AddCommGroup M] [Module R M] [TopologicalSpace M] [DiscreteTopology M]
  {I : Subgroup D} {φ : D} {rho : Representation R D M}
theorem solution [Finite M] {n : ℕ} (hn0 : 0 < n) (hn : ∀ m : M, n • m = 0)
    (hc : ContAction rho) (hgen : (Subgroup.zpowers φ ⊔ I).topologicalClosure = ⊤)
    (hdeg : ∀ N : ℕ, 0 < N → ∃ d : D →* Multiplicative (ZMod N), IsOpen (d.ker : Set D) ∧
      (∀ σ ∈ I, d σ = 1) ∧ d φ = Multiplicative.ofAdd 1)
    (hI : ∀ σ ∈ I, rho σ = 1) : Nat.card (H1ur rho I) = Nat.card (H0 rho) := by
  obtain ⟨N₁, hN₁, hf⟩ := exists_pow_eq_one rho φ
  have hNpos : 0 < n * N₁ := Nat.mul_pos hn0 hN₁
  obtain ⟨d, hd, hdI, hdφ⟩ := hdeg (n * N₁) hNpos
  haveI : NeZero (n * N₁) := ⟨hNpos.ne'⟩
  have hfN : rho φ ^ (n * N₁) = 1 := by rw [mul_comm, pow_mul, hf, one_pow]
  have hS : ∀ m, geo (rho φ) m (n * N₁) = 0 := geo_eq_zero _ hn hf
  rw [H0_eq_ker_frobenius_sub_one hc hgen hI, ← card_quot_range_eq_card_ker]
  refine Nat.card_eq_of_bijective (((evalH rho φ).domRestrict (H1ur rho I))) ⟨?_, ?_⟩
  · refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨x, hx⟩ h0
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hzI := (mk_mem_H1ur hI z).1 hx
    have h1 : z.1 φ ∈ LinearMap.range (rho φ - 1) :=
      (Submodule.Quotient.mk_eq_zero _).1 h0
    obtain ⟨m, hm⟩ := h1
    have hb : d0 rho m ∈ Z1 rho := by
      refine ⟨?_, fun g h => ?_⟩
      · exact (hc.comp (continuous_id.prodMk continuous_const)).sub continuous_const
      · simp only [amitsur_d0_apply, map_mul, Module.End.mul_apply, map_sub]
        abel
    have hw := cocycle_eq_zero (φ := φ) (I := I) hgen ((Z1 rho).sub_mem z.2 hb) ?_ ?_
    · refine Subtype.ext ?_
      show (Submodule.Quotient.mk z : H1 rho) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine (mem_coboundaries1 rho _).2 ⟨m, fun g => ?_⟩
      exact sub_eq_zero.1 (hw g)
    · simp [← hm]
    · intro σ hσ
      simp [hzI σ hσ, hI σ hσ]
  · intro y
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hz := geometric_sum_mem_cocycles hc hgen hI d hd hdI hdφ hfN m (hS m)
    refine ⟨⟨Submodule.Quotient.mk ⟨_, hz⟩, (mk_mem_H1ur hI _).2 fun σ hσ => ?_⟩, ?_⟩
    · simp [deg_of_eq_one d (hdI σ hσ)]
    · show Submodule.Quotient.mk (geo (rho φ) m (deg d φ)) = _
      rw [geo_deg_gen d hdφ _ _ (hS m)]
