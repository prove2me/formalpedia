-- Prove2me | solution 1 for P2M_GlobalTheory_OrbFinAf_AwayIrr_lattice__eed428162167
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:51:05.969871+00:00
-- url     : https://prove2.me/submissions/6676455c-cbf9-4f28-826c-34875419f2db

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_c2.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrbitCentralizerAlmostAll
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelMeanValueNonnegative
import Definitions.hex_19.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactCentralizerTranslate
import Definitions.hex_ea.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFinIrr
import Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
import Definitions.hex_da.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCentralizerComm
import Definitions.hex_51.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryAdelicPointOfEventuallyIntegralLocaStatement
import Definitions.hex_e3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicPointExtOfComponentsStatement
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryAdelicProdLocalCompactsStatement
import Definitions.hex_9f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompactUnitaryAdelicImageIntegralStatement
import Definitions.hex_68.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitaryAdelicComponentAtPlaceExplicitStatement
import Definitions.hex_56.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralUnitaryPointsAtPlaceMulMemStatement
import Definitions.hex_17.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactIntegralUnitaryPointsAtPlaceStatement
import Definitions.hex_d5.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIsIntegralInCompletedTensorBasisMulExpStatement
import Definitions.hex_f4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarPreservesIntegrality
import Definitions.hex_dd.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitsLocallyCompactStatement
import Definitions.hex_e5.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactUnitaryPointsAtPlaceFstMemCompactStatement
import Definitions.hex_8f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyIntegralTensorPointsSharpStableRingStatement
import Definitions.hex_24.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupActionRingHomStatement
import Definitions.hex_33.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralOrderCentralizerStable
import Definitions.hex_d0.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompletedTensorMatrixSplitSemilocalStatement
import Definitions.hex_3a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqrtFixedNearOneCommutativeCentralizerStatement
import Definitions.hex_a8.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedConjClass
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3a.hex_c7.Thm_GlobalTheory_OrbFinAf_KottLat_conj_integral
import Theorems.hex_4f.hex_e9.Thm_GlobalTheory_OrbFinAf_KottLat_eventually_isIntV_map
import Theorems.hex_cd.hex_76.Thm_GlobalTheory_OrbFinAf_isIntV_mul_eventually
import Theorems.hex_19.hex_1e.Thm_GlobalTheory_T_eventually_completedTensor_matrix_split_semilocal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.OrbFinAf GlobalTheory.OrbFinAf.AwayIrr
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.OrbFinAf.AwayIrr
theorem _root_.solution (G : HTGroup p) (y : G.Cˣ) (hdeg : (minpoly G.F (y : G.C)).natDegree = G.n)
    (hsep : (minpoly G.F (y : G.C)).Separable) (x : (AfP p ⊗[ℚ] G.C)ˣ) :
    ∀ᶠ v in (Filter.cofinite : Filter (AwayP p)), ∀ g : (Qv v ⊗[ℚ] G.C)ˣ,
      IsIntV G v ((g⁻¹ * (xV G x v * yV G y v * (xV G x v)⁻¹) * g : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) →
      IsIntV G v ((g⁻¹ * (xV G x v * yV G y v * (xV G x v)⁻¹)⁻¹ * g : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) →
      ∃ e : (Qv v ⊗[ℚ] G.C)ˣ, e * (xV G x v * yV G y v * (xV G x v)⁻¹) =
        (xV G x v * yV G y v * (xV G x v)⁻¹) * e ∧ IsIntV G v ((e⁻¹ * g : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) ∧
        IsIntV G v ((g⁻¹ * e : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) := by
  filter_upwards [GlobalTheory.T.eventually_completedTensor_matrix_split_semilocal p G (y : G.C) hdeg hsep, isIntV_mul_eventually G,
    GlobalTheory.OrbFinAf.KottLat.eventually_isIntV_map G (x : AfP p ⊗[ℚ] G.C),
    GlobalTheory.OrbFinAf.KottLat.eventually_isIntV_map G ((x⁻¹ : (AfP p ⊗[ℚ] G.C)ˣ) : AfP p ⊗[ℚ] G.C),
    GlobalTheory.OrbFinAf.KottLat.eventually_isIntV_map G ((1 : AfP p) ⊗ₜ[ℚ] (y : G.C))] with v hA hmul hx1 hx2 hγ1
  intro g h1 _
  obtain ⟨K, _, R, Φ, hfin, hInt, Q, hQs, hQm⟩ := hA
  set xv := xV G x v with hxv
  set γ₀ := yV G y v with hγ₀
  have hγ0 : IsIntV G v (γ₀ : Qv v ⊗[ℚ] G.C) := by
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] at hγ1
    exact hγ1
  have e1 : (xv⁻¹ * g)⁻¹ * γ₀ * (xv⁻¹ * g) = g⁻¹ * (xv * γ₀ * xv⁻¹) * g := by group
  obtain ⟨U, hU, hU1, hU2⟩ := GlobalTheory.OrbFinAf.KottLat.conj_integral R Φ hfin Q hQs γ₀ hQm ((hInt _).1 hγ0)
    (xv⁻¹ * g) (by rw [e1]; exact (hInt _).1 h1)
  have hU1' : IsIntV G v (U : Qv v ⊗[ℚ] G.C) := (hInt _).2 hU1
  have hU2' : IsIntV G v ((U⁻¹ : (Qv v ⊗[ℚ] G.C)ˣ) : Qv v ⊗[ℚ] G.C) := (hInt _).2 hU2
  have key : U⁻¹ * γ₀ = ((xv⁻¹ * g)⁻¹ * γ₀ * (xv⁻¹ * g)) * U⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hU, mul_assoc, mul_inv_cancel, mul_one]
  refine ⟨g * U⁻¹ * xv⁻¹, ?_, ?_, ?_⟩
  · calc g * U⁻¹ * xv⁻¹ * (xv * γ₀ * xv⁻¹) = g * (U⁻¹ * γ₀) * xv⁻¹ := by group
      _ = g * (((xv⁻¹ * g)⁻¹ * γ₀ * (xv⁻¹ * g)) * U⁻¹) * xv⁻¹ := by rw [key]
      _ = xv * γ₀ * xv⁻¹ * (g * U⁻¹ * xv⁻¹) := by group
  · rw [show (g * U⁻¹ * xv⁻¹)⁻¹ * g = xv * U by group, Units.val_mul]
    exact hmul _ _ hx1 hU1'
  · rw [show g⁻¹ * (g * U⁻¹ * xv⁻¹) = U⁻¹ * xv⁻¹ by group, Units.val_mul]
    exact hmul _ _ hU2' hx2
end GlobalTheory.OrbFinAf.AwayIrr
