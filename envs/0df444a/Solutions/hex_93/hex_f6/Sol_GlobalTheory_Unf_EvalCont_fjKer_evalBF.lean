-- Prove2me | solution 1 for GlobalTheory.Unf.EvalCont.fjKer_evalBF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:17:09.95349+00:00
-- url     : https://prove2.me/submissions/7faa3ab9-0145-4623-81f2-356ebdfb122b

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_78.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WeilRepresentationContinuous
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EncardSmulMemLeEncardSmulInterNonempty
import Definitions.hex_49.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegrand
import Theorems.hex_fd.hex_3f.Thm_GlobalTheory_Unf_EvalCont_heisO_apply_zero
import Theorems.hex_b1.hex_cb.Thm_GlobalTheory_Unf_EvalCont_isTheta_evalBF
import Theorems.hex_98.hex_f7.Thm_GlobalTheory_Unf_EvalCont_om_evalBF
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
    {Φ : WO B.V J.W → ℂ} (hΦ : IsThetaFunO ψ B.V J.W Φ) (h : GA D J.W) (h₀ : GA D B.A) (n : GA D J.W)
    (h' : GA D J.W₀) :
    fjKer ψ J.d B.o B.ζ s.om₀ (evalBF s (s.om (1, h) Φ)) h₀ n h' =
      ψ (cenT J.d B.V₀ (yZero B.V₀ ρ (vecB B.o B.ζ)) n) *
        evalBF s (s.om (embA B.d B.o h₀, J.d.emb0 h' * h) Φ)
          (actO B.V₀ J.W₀ (B.o.emb (h₀, 1)) 1 (ptT J.d B.V₀ (yZero B.V₀ ρ (vecB B.o B.ζ)) n)) := by
  have hΨ := s.weil.om_pres (1, h) Φ hΦ
  have hΞ := isTheta_evalBF s hv hΨ
  have e1 : ((embA B.d B.o h₀, J.d.emb0 h' * h) : GA D B.V × GA D J.W) =
      (embA B.d B.o h₀, J.d.emb0 h') * (1, h) := by
    rw [Prod.mk_mul_mk, mul_one]
  have e2 : ((B.o.emb (h₀, 1), h') : GA D B.V₀ × GA D J.W₀) = (B.o.emb (h₀, 1), 1) * (1, h') := by
    rw [Prod.mk_mul_mk, mul_one, one_mul]
  rw [e1, map_mul, Module.End.mul_apply, ← om_evalBF s hd hm hv hΨ, e2, map_mul, Module.End.mul_apply, fjKer, opA, jacT,
    map_smul, s.weil₀.om_heis _ _ _ _ (s.weil₀.om_pres _ _ hΞ), Pi.smul_apply, smul_eq_mul, heisO_apply_zero]
end GlobalTheory.Unf.EvalCont
