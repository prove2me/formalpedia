-- Prove2me | solution 2 for GlobalTheory.PowerSeriesUniformiser.span_C_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:36:19.702161+00:00
-- url     : https://prove2.me/submissions/122a20cd-fcc1-4178-bd3b-40400818b4f6

import Mathlib
import Definitions.hex_ab.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalisedModelUniformisationBaseChange
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_d0.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDiscreteValuationRingLocalizationPowerSeriesUn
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
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PowerSeriesUniformiser
theorem _root_.solution {A : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {ϖ : A}
    (hϖ : Irreducible ϖ) : (Ideal.span {(PowerSeries.C ϖ : PowerSeries A)}).IsPrime := by
  have hm : IsLocalRing.maximalIdeal A = Ideal.span {ϖ} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hker : Ideal.span {(PowerSeries.C ϖ : PowerSeries A)} =
      RingHom.ker (PowerSeries.map (IsLocalRing.residue A)) := by
    ext f
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    constructor
    · rintro ⟨g, rfl⟩
      have h0 : IsLocalRing.residue A ϖ = 0 := by
        rw [IsLocalRing.residue_eq_zero_iff, hm]; exact Ideal.mem_span_singleton_self ϖ
      rw [map_mul, PowerSeries.map_C, h0, map_zero, zero_mul]
    · intro hf
      have hc : ∀ n, ϖ ∣ PowerSeries.coeff n f := fun n => by
        have := congrArg (PowerSeries.coeff n) hf
        rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff, hm,
          Ideal.mem_span_singleton] at this
        exact this
      choose g hg using hc
      refine ⟨PowerSeries.mk g, ?_⟩
      ext n
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hg n]
  rw [hker]
  exact RingHom.ker_isPrime _
