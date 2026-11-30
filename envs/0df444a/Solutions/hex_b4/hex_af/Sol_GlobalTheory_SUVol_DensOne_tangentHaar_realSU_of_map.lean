-- Prove2me | solution 1 for GlobalTheory.SUVol.DensOne.tangentHaar_realSU_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:09:10.500486+00:00
-- url     : https://prove2.me/submissions/fbb8e7d3-e774-4a44-b2bd-c1f5f685b4bf

import Mathlib
import Definitions.hex_3a.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EmbGLMemRealSU_dd53fabb718cd1c0
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_17.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealIndependentSkewMatricesStatement
import Definitions.hex_6a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearIndependentComplexMapStatement
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Definitions.hex_50.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentHaarRealSUOfMap
import Theorems.hex_ae.hex_2f.Thm_GlobalTheory_SUVol_DensOne_tangentHaar_realSU_of_det
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SUVol GlobalTheory.SUVol.DensOne
open MeasureTheory Filter Topology Matrix Metric Set GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped ENNReal NNReal
variable {E : Type} [Field E] {r : ℕ}
variable (Ψ : Finset (E →+* ℂ)) (G : Matrix (Fin r) (Fin r) E)
namespace GlobalTheory.SUVol.DensOne
theorem _root_.solution [NumberField E] [NumberField.IsCMField E] (hG : G.det ≠ 0)
    [MeasurableSpace (realSU Ψ G)] [BorelSpace (realSU Ψ G)]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (Φ : V →ₗ[ℝ] (Ψ → Fin r → Fin r → ℂ))
    (hinj : Function.Injective Φ) (hrange : ∀ X, X ∈ realLie Ψ G ↔ ∃ v, Φ v = X) :
    (tangentHaar (realSU Ψ G) (μ.map Φ)).IsHaarMeasure ∧
      HasDensityOne (realSU Ψ G) (tangentHaar (realSU Ψ G) (μ.map Φ)) (μ.map Φ) := by
  let Φ' : V →ₗ[ℝ] realLie Ψ G := Φ.codRestrict (realLie Ψ G) fun v => (hrange _).2 ⟨v, rfl⟩
  have hb : Function.Bijective Φ' := by
    refine ⟨fun v w h => hinj (congrArg Subtype.val h), fun X => ?_⟩
    obtain ⟨v, hv⟩ := (hrange X.1).1 X.2
    exact ⟨v, Subtype.ext hv⟩
  let φ : V ≃L[ℝ] realLie Ψ G := (LinearEquiv.ofBijective Φ' hb).toContinuousLinearEquiv
  have : (μ.map φ).IsAddHaarMeasure := φ.isAddHaarMeasure_map μ
  have e : μ.map Φ = (μ.map φ).map Subtype.val := by
    rw [Measure.map_map measurable_subtype_coe φ.continuous.measurable]
    rfl
  rw [e]
  exact tangentHaar_realSU_of_det Ψ G hG (μ.map φ)
end GlobalTheory.SUVol.DensOne
