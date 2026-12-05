-- Prove2me | solution 1 for GlobalTheory.DefiniteEnd.smooth_coefFun
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:17:10.559333+00:00
-- url     : https://prove2.me/submissions/3a784c54-5673-4903-91dc-954111b42d62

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
import Theorems.hex_f1.hex_98.Thm_GlobalTheory_DefiniteEnd_coefFun_mul
import Theorems.hex_98.hex_fb.Thm_GlobalTheory_DefiniteEnd_contDiff_oneP
import Theorems.hex_51.hex_81.Thm_GlobalTheory_DefiniteEnd_contDiff_prod
import Theorems.hex_14.hex_5b.Thm_GlobalTheory_PointAtPlaceHom_atTau_mem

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
theorem solution (hθ : IsInfFam θ) (hc : c.Is) (hF : ∀ g, ∀ k ∈ GinfC V, F (g * k) = F g)
    (ℓ : c.W →L[ℂ] ℂ) (k : ℕ) (τs : Fin k → D.what₂.Tau) (Xs : Fin k → Matrix (Fin V.rank) (Fin V.rank) ℂ)
    (hX : ∀ i, Xs i ∈ lieAt V (τs i)) (g : GA D V) :
    ContDiff ℝ ∞ fun t : Fin k → ℝ => coefFun c F ℓ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod) := by
  have h1 := contDiff_prod (c := c) (List.ofFn fun i (t : Fin k → ℝ) => oneP θ V (τs i) (Xs i) (t i)) (fun f hf => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hf
    exact (contDiff_oneP hθ hc (hX i)).comp (contDiff_apply ℝ ℝ i))
  simp only [List.map_ofFn, Function.comp_def] at h1
  have h2 := ((ℓ.comp (ContinuousLinearMap.apply ℂ c.W (invOp c g (F g)))).restrictScalars ℝ).contDiff.comp h1
  have e : (fun t : Fin k → ℝ => coefFun c F ℓ (g * (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod)) =
      fun t => ℓ (invOp c (List.ofFn fun i => oneP θ V (τs i) (Xs i) (t i)).prod (invOp c g (F g))) := by
    refine funext fun t => coefFun_mul c hF ℓ g (Subgroup.list_prod_mem _ fun x hx => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    exact GlobalTheory.PointAtPlaceHom.atTau_mem V _ _
  rw [e]
  exact h2
