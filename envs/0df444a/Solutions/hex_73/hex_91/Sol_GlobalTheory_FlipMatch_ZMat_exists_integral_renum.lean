-- Prove2me | solution 1 for GlobalTheory.FlipMatch.ZMat.exists_integral_renum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:45:33.872357+00:00
-- url     : https://prove2.me/submissions/c827280a-0a0d-4d80-a466-ed1e6eaee574

import Mathlib
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_60.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZetaIdentityPersistsRowColumnChanges
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At piW psiLoc chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.FlipMatch
noncomputable section
open GlobalTheory GlobalTheory.FlipMatch GlobalTheory.FlipMatch.ZMat
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instBorelGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [MeasurableSpace k] [BorelSpace k]
namespace GlobalTheory.FlipMatch.ZMat
theorem _root_.solution {A A₁ : Type} [Fintype A] [DecidableEq A] [Fintype A₁] [DecidableEq A₁] (e : A ≃ A₁)
    (μ : Measure (GL A k)) [μ.IsHaarMeasure] (μ₁ : Measure (GL A₁ k)) [μ₁.IsHaarMeasure] :
    ∃ r : ℂ, r ≠ 0 ∧ ∀ f : GL A₁ k → ℂ, ∫ g, f (renum e g) ∂μ = r * ∫ g, f g ∂μ₁ := by
  have hme : MeasurableEmbedding (renum e : GL A k → GL A₁ k) :=
    (renum e).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  haveI : (μ.map (renum e)).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ (renum e)
  obtain ⟨c, hpos, hmap⟩ : ∃ c : NNReal, 0 < c ∧ μ.map (renum e) = c • μ₁ :=
    ⟨_, Measure.haarScalarFactor_pos_of_isHaarMeasure _ _, Measure.isMulLeftInvariant_eq_smul _ _⟩
  refine ⟨((c : ℝ) : ℂ), ?_, fun f => ?_⟩
  · exact_mod_cast hpos.ne'
  · rw [← hme.integral_map f, hmap, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end GlobalTheory.FlipMatch.ZMat
