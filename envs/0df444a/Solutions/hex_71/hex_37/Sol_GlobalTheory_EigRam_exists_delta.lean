-- Prove2me | solution 1 for GlobalTheory.EigRam.exists_delta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T04:05:54.893483+00:00
-- url     : https://prove2.me/submissions/e625d5af-8305-44e6-be92-1979690c3dc9

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_79.hex_0a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIdem
import Definitions.hex_70.hex_e8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ChartValJ
import Definitions.hex_79.hex_11.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamLift
import Definitions.hex_50.hex_ec.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamVal
import Definitions.hex_f9.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EigRamData
import Definitions.hex_83.hex_90.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IntegralChartFormalBiextensionGaugeBound
import Definitions.hex_2b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRingOfIntegersLift
import Definitions.hex_9b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsRamifiedEigenLiftsOfChartDirections
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_dc.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_Pf_diffExp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigRam
open NumberField IsLocalRing UniqueFactorizationMonoid Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections.Pf
namespace GlobalTheory.EigRam
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {V : Type} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] (σ : 𝓞 E →+* V) (p a m : ℕ) (hp : p.Prime) (hpV : ¬ IsUnit (p : V)) (hm : ¬ p ∣ m)
    (hd : (discr E).natAbs = p ^ a * m) :
    ∃ δ ∈ differentIdeal ℤ (𝓞 E), σ δ ^ Module.finrank ℚ E ∣ (p : V) ^ a := by
  classical
  set P : Ideal (𝓞 E) := (maximalIdeal V).comap σ with hP
  have hPp : P.IsPrime := Ideal.comap_isPrime σ _
  have hpP : (p : 𝓞 E) ∈ P := by
    rw [hP, Ideal.mem_comap, map_natCast]
    exact hpV
  have hp0 : (p : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have hP0 : P ≠ ⊥ := by
    intro h
    rw [h] at hpP
    exact hp0 ((Submodule.mem_bot _).1 hpP)
  haveI : P.IsMaximal := hPp.isMaximal hP0
  have hexp := diffExp E p a m hp hm hd P hPp hpP
  obtain ⟨Q, hQ, hD⟩ := Ideal.eq_prime_pow_mul_coprime (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 E)) P
  obtain ⟨Q', -, hI⟩ := Ideal.eq_prime_pow_mul_coprime
    (I := Ideal.span {(p : 𝓞 E)}) (by rwa [Ne, Ideal.span_singleton_eq_bot]) P
  have hQm : Q.map σ = ⊤ := by
    by_contra h
    have h1 : Q.map σ ≤ maximalIdeal V := le_maximalIdeal h
    have h2 : Q ≤ P := Ideal.map_le_iff_le_comap.1 h1
    exact hPp.ne_top (by rw [← hQ, sup_eq_left.2 h2])
  obtain ⟨δ, hδ, hmin⟩ := (wellFounded_lt (α := ℕ∞)).has_min
    ((fun x => IsDiscreteValuationRing.addVal V (σ x)) '' (differentIdeal ℤ (𝓞 E) : Set (𝓞 E)))
    ⟨_, 0, zero_mem _, rfl⟩
  obtain ⟨δ, hδ, rfl⟩ := hδ
  refine ⟨δ, hδ, ?_⟩
  have hle : (differentIdeal ℤ (𝓞 E)).map σ ≤ Ideal.span {σ δ} := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, ← IsDiscreteValuationRing.addVal_le_iff_dvd]
    exact not_lt.1 (hmin _ ⟨x, hx, rfl⟩)
  have h1 : (p : 𝓞 E) ∈ P ^ (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count P := by
    have h0 : Ideal.span {(p : 𝓞 E)} ≤ P ^ (normalizedFactors (Ideal.span {(p : 𝓞 E)})).count P :=
      Ideal.le_of_dvd (Dvd.intro _ hI.symm)
    exact h0 (Ideal.mem_span_singleton_self _)
  have h2 := Ideal.mem_map_of_mem σ (Ideal.pow_mem_pow h1 a)
  rw [← pow_mul, mul_comm, ← hexp, pow_mul, Ideal.map_pow, map_pow, map_natCast] at h2
  have h3 : (P ^ (normalizedFactors (differentIdeal ℤ (𝓞 E))).count P).map σ = (differentIdeal ℤ (𝓞 E)).map σ := by
    conv_rhs => rw [hD]
    rw [Ideal.map_mul, hQm, Ideal.mul_top]
  rw [h3] at h2
  have h4 := Ideal.pow_right_mono hle _ h2
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h4
end GlobalTheory.EigRam
