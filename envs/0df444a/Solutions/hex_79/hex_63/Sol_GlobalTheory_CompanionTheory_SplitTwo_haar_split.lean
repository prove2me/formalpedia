-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitTwo.haar_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:03:39.518141+00:00
-- url     : https://prove2.me/submissions/f161182e-f9cc-463d-b1eb-418b73a65ff2

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution {X P Q : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [MeasurableSpace X]
    [BorelSpace X] [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [LocallyCompactSpace P]
    [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P] [Group Q] [TopologicalSpace Q]
    [IsTopologicalGroup Q] [LocallyCompactSpace Q] [SecondCountableTopology Q] [MeasurableSpace Q] [BorelSpace Q]
    (e : X ≃ₜ* (P × P) × Q) (μ : Measure X) [μ.IsHaarMeasure] :
    ∃ (μ₁ : Measure P) (μ₂ : Measure Q), μ₁.IsHaarMeasure ∧ μ₂.IsHaarMeasure ∧
      μ.map e = (μ₁.prod μ₁).prod μ₂ := by
  let μ₁ : Measure P := Measure.haar
  let μ₃ : Measure Q := Measure.haar
  haveI : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
  have h := Measure.isMulLeftInvariant_eq_smul (μ.map e) ((μ₁.prod μ₁).prod μ₃)
  have hc := Measure.haarScalarFactor_pos_of_isHaarMeasure (μ.map e) ((μ₁.prod μ₁).prod μ₃)
  refine ⟨μ₁, Measure.haarScalarFactor (μ.map e) ((μ₁.prod μ₁).prod μ₃) • μ₃, inferInstance,
    Measure.IsHaarMeasure.nnreal_smul _ hc.ne', ?_⟩
  rw [Measure.prod_smul_right]
  exact h
end GlobalTheory.CompanionTheory.SplitTwo
