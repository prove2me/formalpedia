-- Prove2me | solution 1 for GlobalTheory.GeoTie.NumPt.vV_eq_zero_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:25:39.618836+00:00
-- url     : https://prove2.me/submissions/ba743b85-e220-4529-a0c9-6a3b9e025c9c

import Mathlib
import Definitions.hex_0e.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NatCastMemPlaceAt
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_EvLawsGenFrNonemptyComp
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Definitions.hex_46.hex_ba.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAll
import Definitions.hex_1a.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrReadingInCpOfFiniteResidueStatement
import Definitions.hex_75.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlgebraicIntegerPointOfFiniteExtension
import Theorems.hex_e0.hex_c9.Thm_GlobalTheory_GeoTie_NumPt_vV_nonneg_of_mem
import Theorems.hex_72.hex_29.Thm_GlobalTheory_GeoTie_NumPt_vV_one
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_59.hex_72.Thm_Formalism_L2_Pj_vV_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.GeoTie
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoTie GlobalTheory.GeoTie.NumPt
variable {V : Type} {K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K]
  [Algebra V K] [IsFractionRing V K]
namespace GlobalTheory.GeoTie.NumPt
theorem _root_.solution {x y : K} (hx : x ∈ Set.range (algebraMap V K)) (hy : y ∈ Set.range (algebraMap V K))
    (h : x * y = 1) : vV V x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  have ha : algebraMap V K a ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hb : algebraMap V K b ≠ 0 := right_ne_zero_of_mul_eq_one h
  have := vV_mul (V := V) ha hb
  rw [h, vV_one] at this
  have h1 := vV_nonneg_of_mem (K := K) a
  have h2 := vV_nonneg_of_mem (K := K) b
  omega
end GlobalTheory.GeoTie.NumPt
