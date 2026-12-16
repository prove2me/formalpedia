-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity.free_int_of_projective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T04:13:45.080077+00:00
-- url     : https://prove2.me/submissions/588be69f-e3ec-4a25-9188-b8563b688b4c

import Mathlib
import Definitions.hex_cb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFanCarrierDimensionBounded
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_9b.hex_15.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_VoronoiMeans_VorFunEvalEqFineMean
import Definitions.hex_82.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_ConvexCones_CarrierDimensionLabelBounded
import Theorems.hex_47.hex_64.Thm_GlobalTheory_PolFan_free_int_of_projective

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
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.CompanionTheory.Ar.Fan
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fan GlobalTheory.CompanionTheory.Ar.Fan.IntegerFinrankMultiplicativity
theorem solution (O : Type) [CommRing O] [IsDomain O] [CharZero O] [Module.Finite ℤ O]
    {Y : Type} [AddCommGroup Y] [Module O Y] [Module.Finite O Y] [Module.Projective O Y] : Module.Free ℤ Y := by
  have : Module.Finite ℤ Y := Module.Finite.trans O Y
  have : NoZeroSMulDivisors ℤ Y := by
    constructor
    intro n y h
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    have hO : (n : O) ≠ 0 := by exact_mod_cast hn
    have hreg : IsSMulRegular Y (n : O) :=
      Module.Flat.isSMulRegular_of_isRegular (isRegular_of_ne_zero' hO)
    apply hreg
    simp only [smul_zero]
    rw [← h, Int.cast_smul_eq_zsmul]
  exact Module.free_of_finite_type_torsion_free'
