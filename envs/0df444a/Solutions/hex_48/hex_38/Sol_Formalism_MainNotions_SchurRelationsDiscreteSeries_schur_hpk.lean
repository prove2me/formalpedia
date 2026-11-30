-- Prove2me | solution 1 for Formalism.MainNotions.SchurRelationsDiscreteSeries.schur_hpk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:07:49.443551+00:00
-- url     : https://prove2.me/submissions/8831d3e8-d57b-4831-a32e-f3b3f4e5d8f5

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_a9.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialGaugeOfGaugeIdentitySlices
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_29.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TopsChoicePartA
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_e8.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SchurRelationsDiscreteSeries
import Theorems.hex_c5.hex_1b.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_measurableEmbedding_conjCayley
import Theorems.hex_65.hex_ca.Thm_Formalism_MainNotions_SchurRelationsDiscreteSeries_transport
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SchurRelationsDiscreteSeries
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.QuantumDeterminants
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace Formalism.MainNotions.SchurRelationsDiscreteSeries
theorem _root_.solution {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : MatKR k r → (H →L[ℂ] H)}
    {P : MatKR k r} (hP : IsCayleyU k r ε P) {d : ℝ} (hd : IsFdeg (Formalism.REAL.muG ε) (fun g => σ (P⁻¹ * g * P)) d)
    {μG : Measure (Mt k r)} (hμ : Formalism.MainNotions.S.IsHaarOn (UH (Hpk k r)) μG) :
    ∃ d' : ℝ, 0 < d' ∧ ∀ v w v' w' : H,
      Integrable (fun x => inner ℂ w (σ (Matrix.of x) v) * star (inner ℂ w' (σ (Matrix.of x) v'))) μG ∧
      ∫ x, inner ℂ w (σ (Matrix.of x) v) * star (inner ℂ w' (σ (Matrix.of x) v')) ∂μG =
        inner ℂ v' v * inner ℂ w w' / (d' : ℂ) := by
  obtain ⟨c, c0, ctop, hc⟩ := transport hP hμ
  have hc' : 0 < c.toReal := ENNReal.toReal_pos c0 ctop
  obtain ⟨hd0, hS⟩ := hd
  refine ⟨d / c.toReal, div_pos hd0 hc', fun v w v' w' => ?_⟩
  obtain ⟨hi, he⟩ := hS v w v' w'
  have hemb := measurableEmbedding_conjCayley (ε := ε) hP
  constructor
  · rw [hc]
    refine Integrable.smul_measure ?_ ctop
    rw [hemb.integrable_map_iff]
    exact hi
  · rw [hc, integral_smul_measure, hemb.integral_map]
    have : (∫ g, inner ℂ w (σ (Matrix.of (ioP P g)) v) * star (inner ℂ w' (σ (Matrix.of (ioP P g)) v'))
        ∂(Formalism.REAL.muG ε)) = inner ℂ v' v * inner ℂ w w' / (d : ℂ) := he
    rw [this, Complex.real_smul]
    push_cast
    have h1 : (c.toReal : ℂ) ≠ 0 := by exact_mod_cast hc'.ne'
    have h2 : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    field_simp
end Formalism.MainNotions.SchurRelationsDiscreteSeries
