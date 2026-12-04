-- Prove2me | solution 1 for GlobalTheory.SiegelFormula.Model.data_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T17:23:01.410488+00:00
-- url     : https://prove2.me/submissions/22e33fa5-799f-4fd6-9bf2-55a4fbfd7f3d

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_bd.hex_9c.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLw
import Definitions.hex_74.hex_fc.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_WeilSiegelFormulaUnitary
import Definitions.hex_e2.hex_68.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IntegrableOfIsAniso
import Definitions.hex_8c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsThetaFunNeZero
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5c.hex_31.Thm_GlobalTheory_Mem_ThetaNonzero_exists_thetaO_ne_zero
import Theorems.hex_03.hex_f9.Thm_GlobalTheory_MixModel_exists_isCovolOne
import Theorems.hex_55.hex_db.Thm_GlobalTheory_ThetaMean_Model_hypotheses_inhabited


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct ENNReal Matrix Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Eis
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
variable {D : D7}
namespace GlobalTheory.SiegelFormula.Model
theorem _root_.solution (H : GlobalTheory.Published.WeilRepresentationUnitaryPair) (A B : HSp D) :
    ∃ (m : Measure (GA D B)) (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle)
      (ω : GA D (dblSp A) × GA D B →* Module.End ℂ (WO (dblSp A) B → ℂ)) (f : WO (dblSp A) B → ℂ)
      (ν : Measure (Mx D B.rank A.rank)) (𝓖 : Set (Mx D B.rank A.rank)),
      m.IsHaarMeasure ∧ IsWeilDatumO ψ (dblSp A) B 1 χ ω ∧ IsThetaFunO ψ (dblSp A) B f ∧ f ≠ 0 ∧
        IsCovolOne (ratL B A) ν 𝓖 := by
  obtain ⟨ψ, A', B', χ, ω', -, -, -, -, hA, hB, -, h', -⟩ := GlobalTheory.ThetaMean.Model.hypotheses_inhabited H D A.rank B.rank
  obtain ⟨ω, hω⟩ := H D ψ (dblSp A) B 1 χ h'.std h'.hecS h'.hecT
    (by have := h'.resS; change ResEta D 1 (A'.rank + A'.rank) at this; rwa [hA] at this) (hB ▸ h'.resT)
  obtain ⟨f, hf, h0⟩ := GlobalTheory.Mem.ThetaNonzero.exists_thetaO_ne_zero hω.std (dblSp A) B
  obtain ⟨ν, 𝓖, hν⟩ := GlobalTheory.MixModel.exists_isCovolOne D B.rank A.rank
  exact ⟨Measure.haar, ψ, χ, ω, f, ν, 𝓖, inferInstance, hω, hf, h0, hν⟩
end GlobalTheory.SiegelFormula.Model
