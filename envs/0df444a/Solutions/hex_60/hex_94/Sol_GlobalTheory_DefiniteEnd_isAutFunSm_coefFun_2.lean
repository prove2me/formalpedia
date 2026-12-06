-- Prove2me | solution 2 for GlobalTheory.DefiniteEnd.isAutFunSm_coefFun
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T19:47:05.761365+00:00
-- url     : https://prove2.me/submissions/5fb837f1-d300-462e-9e93-9bb88aee4f3b

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ConjAtFixedIff
import Definitions.hex_37.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinCongMemLevEnv
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_1b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LatHatOpenAndContinuous
import Definitions.hex_72.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteDimensionalModel
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_DefiniteEnd_invOp_apply
import Theorems.hex_f1.hex_98.Thm_GlobalTheory_DefiniteEnd_coefFun_mul
import Theorems.hex_d6.hex_13.Thm_GlobalTheory_DefiniteEnd_rder_mem
import Theorems.hex_c4.hex_95.Thm_GlobalTheory_DefiniteEnd_foldr_mem
import Theorems.hex_5e.hex_87.Thm_GlobalTheory_DefiniteEnd_smooth_coefFun
import Theorems.hex_52.hex_37.Thm_GlobalTheory_DefiniteEnd_gelf_mem
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Lev Formalism.IndefR.Cx GlobalTheory.Chain
open NumberField Matrix
open scoped TensorProduct ContDiff Topology ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.DefiniteEnd
variable {D : D7}
variable {V : HSp D} (c : CoefA V) {θ : InfFam D}
variable {c}
variable {F : GA D V → c.W}
namespace GlobalTheory.DefiniteEnd
theorem _root_.solution (hθ : IsInfFam θ) (hc : c.Is) (hF : ∀ g, ∀ k ∈ GinfC V, F (g * k) = F g)
    (ℓ : c.W →L[ℂ] ℂ) (h : IsAutFun V (coefFun c F ℓ)) : IsAutFunSm θ V (coefFun c F ℓ) where
  toIsAutFun := h
  smooth := smooth_coefFun hθ hc hF ℓ
  zfin := ⟨LinearMap.range (coefFun c F), inferInstance, ⟨ℓ, rfl⟩, fun τ k _ hf => gelf_mem hθ hc hF τ k hf⟩
  growth := by
    refine ⟨0, fun l hl x => ?_⟩
    obtain ⟨ℓ', e⟩ := foldr_mem (LinearMap.range (coefFun c F))
      (fun (p : D.what₂.Tau × Matrix (Fin V.rank) (Fin V.rank) ℂ) f => Rder θ V p.1 p.2 f) l
      (fun p hp y hy => rder_mem hθ hc hF (hl p hp) hy) (LinearMap.mem_range_self _ ℓ)
    refine ⟨‖ℓ'‖ * ‖invOp c x (F x)‖, fun g hg => ?_⟩
    rw [← e, coefFun_mul c hF ℓ' x hg, pow_zero, mul_one]
    refine (ℓ'.le_opNorm _).trans (le_of_eq ?_)
    rw [invOp_apply c g, norm_eq_sqrt_re_inner (𝕜 := ℂ) (c.ρ _ _), hc.2.1, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]
end GlobalTheory.DefiniteEnd
