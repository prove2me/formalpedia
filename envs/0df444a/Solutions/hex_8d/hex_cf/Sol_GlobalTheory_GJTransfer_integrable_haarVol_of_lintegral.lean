-- Prove2me | solution 1 for GlobalTheory.GJTransfer.integrable_haarVol_of_lintegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:05:33.376434+00:00
-- url     : https://prove2.me/submissions/cc65701f-e735-48a6-bf5c-e0a9dea9e48d

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_71.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsMulLeftInvariantVolGL
import Definitions.hex_4a.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableHaarVolOfLintegral
import Theorems.hex_6e.hex_6c.Thm_GlobalTheory_GJTransfer_integrable_volGL_of_lintegral
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_06.hex_18.Thm_GlobalTheory_SplitWeil_Model_secondCountable_and_t2_local_field
import Theorems.hex_7b.hex_22.Thm_GlobalTheory_SplitWeil_isHaarMeasure_volGL
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_StepData_MaxM_intM
import Theorems.hex_57.hex_22.Thm_GlobalTheory_UnitaryFrames_secondCountable_GL
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
noncomputable section
open GlobalTheory GlobalTheory.GJTransfer
namespace GlobalTheory.GJTransfer
theorem _root_.solution {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (n : ℕ) (σ s : ℝ) (hs : s ≤ σ - n)
    (hI : ∫⁻ X : Matrix (Fin n) (Fin n) k, (intM k (Fin n) (Fin n)).indicator (fun Y => ENNReal.ofReal
      (if h : Y.det = 0 then 0 else nabs k (Units.mk0 Y.det h)) ^ s) X
        ∂(volM (Measure.addHaar : Measure k) (Fin n) (Fin n)) < ⊤) :
    Integrable (fun g : GL (Fin n) k => (intM k (Fin n) (Fin n)).indicator (fun _ => (1 : ℝ)) g.val *
      nabs k (gdet g) ^ σ) (haarVol (KO k (Fin n))) := by
  obtain ⟨_, _⟩ := Model.secondCountable_and_t2_local_field (k := k)
  have : BorelSpace (GL (Fin n) k) := borel_GL
  have : SecondCountableTopology (GL (Fin n) k) := secondCountable_GL
  have : (volGL (Measure.addHaar : Measure k) (Fin n)).IsHaarMeasure := isHaarMeasure_volGL _
  have : (haarVol (KO k (Fin n))).IsHaarMeasure := isHaarMeasure_haarVol_KO
  rw [Measure.isMulLeftInvariant_eq_smul (haarVol (KO k (Fin n))) (volGL (Measure.addHaar : Measure k) (Fin n))]
  exact (integrable_volGL_of_lintegral _ n σ s hs hI).smul_measure_nnreal
end GlobalTheory.GJTransfer
