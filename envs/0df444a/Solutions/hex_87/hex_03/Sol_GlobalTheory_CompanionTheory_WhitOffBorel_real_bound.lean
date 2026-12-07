-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WhitOffBorel.real_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:47:33.436258+00:00
-- url     : https://prove2.me/submissions/220e086c-63fb-4da5-b606-6c37e5be222c

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_57.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TemperedBoundGL2
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_53.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSmoothCharCompNorm
import Definitions.hex_ed.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WcEqZero
import Definitions.hex_a6.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerBoundQuadraticExtensionStatement
import Definitions.hex_25.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportQuadraticExtensionStatement
import Definitions.hex_2f.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilCharacterTwistNontrivialGaloisStatement
import Definitions.hex_12.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisConjugateStatement
import Definitions.hex_ae.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialGaloisIntegralStatement
import Definitions.hex_fc.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTranslateEntriesBoundedStatement
import Definitions.hex_19.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenNormImageUnitsStatement
import Definitions.hex_66.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormImageNeighbourhoodEventuallyStatement
import Definitions.hex_7a.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuityQuadraticExtensionStatement
import Definitions.hex_be.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasureIndependenceStatement
import Definitions.hex_17.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNonvanishingCharacterStatement
import Definitions.hex_ad.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerMeasurabilityStatement
import Definitions.hex_34.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerGaloisInvarianceStatement
import Definitions.hex_66.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerIntegrableQuadraticStatement
import Definitions.hex_87.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerContinuousQuadraticStatement
import Definitions.hex_63.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerSupportBoundQuadraticStatement
import Definitions.hex_7d.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerCentralTwistStatement
import Definitions.hex_3f.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilWhittakerNontrivialCharacterExtension
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
open GlobalTheory.CompanionTheory.DualHol
open GlobalTheory.CompanionTheory.WcB
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitOffBorel
namespace GlobalTheory.CompanionTheory.WhitOffBorel
theorem _root_.solution {X Y δ p q M I C₀ L : ℝ} (hX : 0 < X) (hY : 0 < Y) (hδ : 0 < δ) (hp : 0 < p)
    (hM : 0 < M) (hI : 0 ≤ I) (hL : 0 ≤ L)
    (h1 : I * max 1 (q / p) ≤ C₀) (h2 : δ ≤ M * max p q) :
    L * (X * Y * δ) ^ (1 / 2 : ℝ) * (Y * p)⁻¹ * I ≤
      (L * (Real.sqrt δ)⁻¹ * |C₀| * M) * (X / Y) ^ (1 / 2 : ℝ) := by
  have hXY : 0 < X / Y := div_pos hX hY
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (X / Y) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Real.sqrt δ := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 hXY
  have hd0 : 0 < d := hd ▸ Real.sqrt_pos.2 hδ
  have hss : s * s = X / Y := by rw [hs]; exact Real.mul_self_sqrt hXY.le
  have hdd : d * d = δ := by rw [hd]; exact Real.mul_self_sqrt hδ.le
  have e : (X * Y * δ) ^ (1 / 2 : ℝ) = s * d * Y := by
    rw [← Real.sqrt_eq_rpow]
    have : X * Y * δ = (s * d * Y) ^ 2 := by
      have : (s * d * Y) ^ 2 = (s * s) * (d * d) * Y ^ 2 := by ring
      rw [this, hss, hdd]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  rw [e, ← Real.sqrt_eq_rpow (X / Y), ← hs, ← hd]
  have hmax : p * max 1 (q / p) = max p q := by
    rw [mul_max_of_nonneg _ _ hp.le, mul_one, mul_div_cancel₀ _ hp.ne']
  have key : I * max p q ≤ |C₀| * p := by
    rw [← hmax]
    calc I * (p * max 1 (q / p)) = (I * max 1 (q / p)) * p := by ring
      _ ≤ |C₀| * p := mul_le_mul_of_nonneg_right (h1.trans (le_abs_self _)) hp.le
  have key2 : d * d * I ≤ |C₀| * M * p := by
    rw [hdd]
    calc δ * I ≤ (M * max p q) * I := mul_le_mul_of_nonneg_right h2 hI
      _ = M * (I * max p q) := by ring
      _ ≤ M * (|C₀| * p) := mul_le_mul_of_nonneg_left key hM.le
      _ = |C₀| * M * p := by ring
  have key3 : d * I / p ≤ |C₀| * M / d := by
    rw [div_le_div_iff₀ hp hd0]
    calc d * I * d = d * d * I := by ring
      _ ≤ |C₀| * M * p := key2
  calc L * (s * d * Y) * (Y * p)⁻¹ * I = (L * s) * (d * I / p) := by
        field_simp
    _ ≤ (L * s) * (|C₀| * M / d) := mul_le_mul_of_nonneg_left key3 (by positivity)
    _ = L * d⁻¹ * |C₀| * M * s := by field_simp
end GlobalTheory.CompanionTheory.WhitOffBorel
