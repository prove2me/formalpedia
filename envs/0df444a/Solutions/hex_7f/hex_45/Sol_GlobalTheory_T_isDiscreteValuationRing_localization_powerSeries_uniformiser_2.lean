-- Prove2me | solution 2 for GlobalTheory.T.isDiscreteValuationRing_localization_powerSeries_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:29:32.989572+00:00
-- url     : https://prove2.me/submissions/c5df6408-d060-4a91-ad52-0403fef69e6f

import Mathlib
import Definitions.hex_d0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingLocalizationPowerSeriesUn
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_cd.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingLocalizationPowerSeriesUnStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
open GlobalTheory.KeyUnitModels
open GlobalTheory.LocM (KeyAt)
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (A : Type) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (ϖ : A), Irreducible ϖ → ∃ _ : (Ideal.span {(PowerSeries.C ϖ : PowerSeries A)}).IsPrime, IsDiscreteValuationRing (Localization.AtPrime (Ideal.span {(PowerSeries.C ϖ : PowerSeries A)})) := by
  intro A _ _ _ ϖ hϖ
  classical
  haveI hmax : (Ideal.span {ϖ} : Ideal A).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let ψ : PowerSeries A →+* PowerSeries (A ⧸ Ideal.span {ϖ}) := PowerSeries.map (Ideal.Quotient.mk _)
  have hPker : Ideal.span {(PowerSeries.C ϖ : PowerSeries A)} = RingHom.ker ψ := by
    ext f
    rw [RingHom.mem_ker]
    constructor
    · intro hf
      obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
      rw [map_mul]
      have : ψ (PowerSeries.C ϖ) = 0 := by
        simp [ψ, PowerSeries.map_C, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton_self]
      rw [this, mul_zero]
    · intro hf
      have hc : ∀ n, ∃ a : A, PowerSeries.coeff n f = ϖ * a := by
        intro n
        have := congrArg (PowerSeries.coeff n) hf
        rw [PowerSeries.coeff_map, map_zero, Ideal.Quotient.eq_zero_iff_mem,
          Ideal.mem_span_singleton] at this
        exact this
      choose a ha using hc
      rw [Ideal.mem_span_singleton']
      refine ⟨PowerSeries.mk a, ?_⟩
      ext n
      rw [mul_comm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, ha]
  haveI hP : (Ideal.span {(PowerSeries.C ϖ : PowerSeries A)}).IsPrime := by
    rw [hPker]; exact RingHom.ker_isPrime ψ
  refine ⟨hP, ?_⟩
  set P := Ideal.span {(PowerSeries.C ϖ : PowerSeries A)} with hPdef
  have hmS : IsLocalRing.maximalIdeal (Localization.AtPrime P)
      = Ideal.span {algebraMap (PowerSeries A) (Localization.AtPrime P) (PowerSeries.C ϖ)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    have := Ideal.map_span (algebraMap (PowerSeries A) (Localization.AtPrime P))
      {(PowerSeries.C ϖ : PowerSeries A)}
    rw [Set.image_singleton] at this
    exact this
  have hne : algebraMap (PowerSeries A) (Localization.AtPrime P) (PowerSeries.C ϖ) ≠ 0 := by
    intro h
    have hinj := IsLocalization.injective (Localization.AtPrime P)
      (Ideal.primeCompl_le_nonZeroDivisors P)
    rw [← map_zero (algebraMap (PowerSeries A) (Localization.AtPrime P))] at h
    have h2 := hinj h
    have h3 := congrArg (PowerSeries.coeff 0) h2
    simp at h3
    exact hϖ.ne_zero h3
  haveI : IsPrincipalIdealRing (Localization.AtPrime P) := by
    have := (tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
      (Localization.AtPrime P)).out 0 4
    exact this.mpr ⟨⟨_, hmS⟩⟩
  exact { not_a_field' := by rw [hmS]; simpa [Ideal.span_singleton_eq_bot] using hne }
