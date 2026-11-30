-- Prove2me | solution 1 for PI.LocHaarRRW.integral_mem_nhds_and_subset_compact_of_finrank_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:22:20.751313+00:00
-- url     : https://prove2.me/submissions/826f1fab-f085-4d07-b70b-22e15bd3c688

import Mathlib
import Definitions.hex_3c.hex_d1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_ExistsHaarOfSubgroup
import Definitions.hex_40.hex_11.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalHaarSubgroup_IntegralMemNhdsAndSubsetCompactOfFinrankTwo
import Theorems.hex_53.hex_af.Thm_PI_LocHaarRRW_key_bound
import Theorems.hex_d2.hex_44.Thm_P2M_PI_LocHaarRRW_isOpen_integer__dcfbdcec8b15
import Theorems.hex_a2.hex_1b.Thm_PI_LocHaarRRW_exists_sq
import Theorems.hex_7e.hex_1c.Thm_PI_LocHaarRRW_integral_V_of_memO
import Theorems.hex_ee.hex_c4.Thm_PI_LocHaarRRW_isCompact_integer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Topology Polynomial
open PI PI.LocHaarRRW
variable {K V : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [CharZero K] [CommRing V] [Algebra K V]
namespace PI.LocHaarRRW
theorem _root_.solution [Module.Free K V] (hr : Module.finrank K V = 2) [IsReduced V]
    [TopologicalSpace V] [IsModuleTopology K V]
    (O : Subring V) (hO : ∀ x, x ∈ O ↔ IsIntegral 𝒪[K] x) :
    ∃ _ : K × K ≃ₜ V, (O : Set V) ∈ 𝓝 (0 : V) ∧ ∃ C : Set V, IsCompact C ∧ (O : Set V) ⊆ C := by
  classical
  obtain ⟨θ, d, hθr, hθ, hd0, hdO⟩ := exists_sq (K := K) (V := V) hr
  haveI : Module.Finite K V := Module.finite_of_finrank_pos (by rw [hr]; norm_num)
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (R := K) (by rw [hr]; norm_num)
  have hθi : IsIntegral 𝒪[K] θ := by
    refine IsIntegral.of_pow (n := 2) (by norm_num) ?_
    rw [pow_two, hθ]
    exact integral_V_of_memO hdO
  let L : K × K →ₗ[K] V :=
    (LinearMap.fst K K K).smulRight (1 : V) + (LinearMap.snd K K K).smulRight θ
  have hL : ∀ p : K × K, L p = algebraMap K V p.1 + algebraMap K V p.2 * θ := by
    intro p
    simp [L, Algebra.smul_def]
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro p hp
    rw [hL] at hp
    have hb : p.2 = 0 := by
      by_contra hb
      apply hθr
      refine ⟨-p.1 * p.2⁻¹, ?_⟩
      have hinv : algebraMap K V p.2⁻¹ * algebraMap K V p.2 = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hb, map_one]
      rw [map_mul, map_neg]
      linear_combination (-(algebraMap K V p.2⁻¹)) * hp + θ * hinv
    have ha : p.1 = 0 := by
      rw [hb] at hp
      apply (algebraMap K V).injective
      simpa using hp
    exact Prod.ext ha hb
  have hsurj : Function.Surjective L := by
    have : Module.finrank K (K × K) = Module.finrank K V := by
      rw [Module.finrank_prod, Module.finrank_self, hr]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank this).mp hinj
  obtain ⟨e, he⟩ : ∃ e : (K × K) ≃ₗ[K] V,
      ∀ p, e p = algebraMap K V p.1 + algebraMap K V p.2 * θ :=
    ⟨LinearEquiv.ofBijective L (show Function.Bijective L from ⟨hinj, hsurj⟩), fun p => hL p⟩
  haveI : ContinuousAdd V := IsModuleTopology.toContinuousAdd (R := K) (A := V)
  haveI : ContinuousSMul K V := IsModuleTopology.toContinuousSMul (R := K) (A := V)
  obtain ⟨h, hh⟩ : ∃ h : K × K ≃ₜ V, ∀ p, h p = e p :=
    ⟨{ toEquiv := e.toEquiv
       continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
       continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap },
     fun _ => rfl⟩
  refine ⟨h, ?_, ?_⟩
  · have hsub : h '' ((𝒪[K] : Set K) ×ˢ (𝒪[K] : Set K)) ⊆ (O : Set V) := by
      rintro _ ⟨p, ⟨hp1, hp2⟩, rfl⟩
      show h p ∈ O
      rw [hO, hh, he]
      exact (integral_V_of_memO hp1).add ((integral_V_of_memO hp2).mul hθi)
    have hopen : IsOpen (h '' ((𝒪[K] : Set K) ×ˢ (𝒪[K] : Set K))) :=
      h.isOpenMap _ ((isOpen_integer' (K := K)).prod (isOpen_integer' (K := K)))
    have h0 : (0 : V) ∈ h '' ((𝒪[K] : Set K) ×ˢ (𝒪[K] : Set K)) :=
      ⟨(0, 0), ⟨Subring.zero_mem _, Subring.zero_mem _⟩, by rw [hh]; exact map_zero e⟩
    exact Filter.mem_of_superset (hopen.mem_nhds h0) hsub
  · refine ⟨h '' ((fun q : K × K => (q.1 * 2⁻¹, q.2 * (2 * d)⁻¹)) ''
      ((𝒪[K] : Set K) ×ˢ (𝒪[K] : Set K))), ?_, ?_⟩
    · exact (((isCompact_integer (K := K)).prod (isCompact_integer (K := K))).image
        (by fun_prop)).image h.continuous
    · intro x hx
      have hpx : h (h.symm x) = x := h.apply_symm_apply x
      have hint : IsIntegral 𝒪[K]
          (algebraMap K V (h.symm x).1 + algebraMap K V (h.symm x).2 * θ) := by
        rw [← he, ← hh, hpx]
        exact (hO x).mp hx
      obtain ⟨h1, h2⟩ := key_bound hθr hθ hdO hint
      refine ⟨h.symm x, ⟨(2 * (h.symm x).1, 2 * (h.symm x).2 * d), ⟨h1, h2⟩, ?_⟩, hpx⟩
      refine Prod.ext ?_ ?_ <;> dsimp only <;> first | (field_simp; done) | (field_simp; ring)
end PI.LocHaarRRW
