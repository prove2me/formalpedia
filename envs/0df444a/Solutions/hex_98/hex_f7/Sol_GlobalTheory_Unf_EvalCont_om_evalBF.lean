-- Prove2me | solution 1 for GlobalTheory.Unf.EvalCont.om_evalBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:01:32.334483+00:00
-- url     : https://prove2.me/submissions/994ac498-ec07-4c3f-be64-b8b9a07b4d02

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegrand
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_c0.hex_6f.Thm_GlobalTheory_MixModel_HypDec_wittDecomp_anisotropicEmbedding_inclX
import Theorems.hex_25.hex_7b.Thm_GlobalTheory_MixModel_OrthDec_emb_jB
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_8e.hex_8e.Thm_GlobalTheory_MixPer_embA_apply
import Theorems.hex_00.hex_5f.Thm_GlobalTheory_MixPer_yZero_vecB
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.EvalCont
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
variable {ρ : ℕ} {B : BesLev D ρ} {J : JacLev D ρ} (s : StepBF ψ B J)
namespace GlobalTheory.Unf.EvalCont
theorem _root_.solution (hd : Descent D) (hm : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.MixedModelFormulas D) (hv : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.MixedValues D)
    {Ψ : WO B.V J.W → ℂ} (hΨ : IsThetaFunO ψ B.V J.W Ψ) (h₀ : GA D B.A) (h' : GA D J.W₀) :
    s.om₀ (B.o.emb (h₀, 1), h') (evalBF s Ψ) = evalBF s (s.om (embA B.d B.o h₀, J.d.emb0 h') Ψ) := by
  obtain ⟨om₁, h₁⟩ := (hd ψ _ _ _ _ _ s.weil).1 _ _ B.d
  have hS := hm.1 ψ _ _ _ _ B.d _ _ _ _ s.weil h₁ _ _ s.vS.covol
  have hT := hm.2 ψ _ _ _ _ J.d _ _ _ _ h₁ s.weil₀ _ _ s.vT.covol
  have hf := (hv ψ s.weil.std).1 _ _ _ _ B.d _ _ s.vS.covol _ hΨ (xZero J.d)
  have ex : mt J.W (J.d.emb0 h')⁻¹ ⬝ xZero J.d = xZero J.d := by
    rw [← map_inv]; exact J.d.wittDecomp_anisotropicEmbedding_inclX _
  have ey : mt B.V₀ (B.o.emb (h₀, 1))⁻¹ ⬝ yZero B.V₀ ρ (vecB B.o B.ζ) = yZero B.V₀ ρ (vecB B.o B.ζ) := by
    rw [← map_inv, Prod.inv_mk, inv_one, yZero_vecB, ← Matrix.mul_assoc, B.o.emb_jB, mt_one, Matrix.mul_one]
  have e1 : ((embA B.d B.o h₀, J.d.emb0 h') : GA D B.V × GA D J.W) =
      (B.d.emb0 (B.o.emb (h₀, 1)), 1) * (1, J.d.emb0 h') := by
    rw [Prod.mk_mul_mk, mul_one, one_mul, embA_apply]
  have e2 : ((B.o.emb (h₀, 1), h') : GA D B.V₀ × GA D J.W₀) = (B.o.emb (h₀, 1), 1) * (1, h') := by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  unfold evalBF evalZero evalAt
  rw [e1, e2, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
    (hS _ (s.weil.om_pres _ _ hΨ)).core, (hS _ hΨ).target, ex, (hT _ (h₁.om_pres _ _ hf)).source, ey, (hT _ hf).core]
end GlobalTheory.Unf.EvalCont
