-- Prove2me | solution 1 for Formalism.MainNotions.BigCellDensity.weil_vec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:37:37.974152+00:00
-- url     : https://prove2.me/submissions/21a35651-46f6-4830-8744-19b70cc99dd2

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_07.hex_8a.Def_Formalism_HermitianCurvature_BigCellVanishingOfCommute
import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_8b.hex_e7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLemma3
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Definitions.hex_04.hex_3c.Def_Formalism_HermitianCurvature_StatementJF
import Definitions.hex_68.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDiagonalMap
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_bb.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableUnipotentNormRpowNeg
import Definitions.hex_1e.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralIdentities
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_84.hex_2c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BigCellDensity
import Theorems.hex_e5.hex_78.Thm_Formalism_MainNotions_BigCellDensity_meas_act
import Theorems.hex_8c.hex_ca.Thm_P2M_Formalism_MainNotions_BigCellDensity_meas_act__89bec981fc13
import Theorems.hex_6e.hex_59.Thm_Formalism_MainNotions_BigCellDensity_weil_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BigCellDensity
open MeasureTheory Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.MainNotions.S.TopsChoicePartA
open scoped InnerProductSpace
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] pairSp_borel
attribute [local instance] pairSpMt_borel
namespace Formalism.MainNotions.BigCellDensity
theorem _root_.solution {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (P : Measure (PairSp k r)) (μR : Measure (Mt k r)) [SFinite μR]
    (ν : Measure (PairSp k r)) (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)
    (hq : ∀ f : PairSp k r → ENNReal, Measurable f →
      ∫⁻ x, f x ∂P = ∫⁻ x, (∫⁻ a, f (stabAct g (Matrix.of a) x) ∂μR) ∂ν)
    (h : PairSp k r → E) (hh : StronglyMeasurable h) (hi : Integrable h P) :
    (∀ᵐ x ∂ν, Integrable (fun a => h (stabAct g (Matrix.of a) x)) μR) ∧
      ∫ x, h x ∂P = ∫ x, (∫ a, h (stabAct g (Matrix.of a) x) ∂μR) ∂ν := by
  obtain ⟨hn1, hn2, -⟩ := weil_real P μR ν g hq (fun p => ‖h p‖) hh.norm.measurable hi.norm
  have hInt : ∀ᵐ x ∂ν, Integrable (fun a => h (stabAct g (Matrix.of a) x)) μR := by
    filter_upwards [hn1] with x hx
    exact (integrable_norm_iff ((hh.comp_measurable (meas_act' g x)).aestronglyMeasurable)).1 hx
  refine ⟨hInt, ?_⟩
  have hHm : StronglyMeasurable (fun x => ∫ a, h (stabAct g (Matrix.of a) x) ∂μR) := by
    have : StronglyMeasurable (Function.uncurry fun x (a : Mt k r) => h (stabAct g (Matrix.of a) x)) :=
      hh.comp_measurable (meas_act g)
    exact this.integral_prod_right'
  have hHi : Integrable (fun x => ∫ a, h (stabAct g (Matrix.of a) x) ∂μR) ν :=
    Integrable.mono' hn2 hHm.aestronglyMeasurable (Filter.Eventually.of_forall fun x => norm_integral_le_integral_norm _)
  by_contra hne
  obtain ⟨ℓ, hℓ⟩ := SeparatingDual.exists_ne_zero (R := ℝ) (sub_ne_zero.2 hne)
  apply hℓ
  rw [map_sub, sub_eq_zero, ← ℓ.integral_comp_comm hi, ← ℓ.integral_comp_comm hHi]
  have hr := (weil_real P μR ν g hq (fun p => ℓ (h p)) (ℓ.continuous.comp_stronglyMeasurable hh).measurable
    (ℓ.integrable_comp hi)).2.2
  rw [hr]
  refine integral_congr_ae ?_
  filter_upwards [hInt] with x hx
  exact ℓ.integral_comp_comm hx
end Formalism.MainNotions.BigCellDensity
