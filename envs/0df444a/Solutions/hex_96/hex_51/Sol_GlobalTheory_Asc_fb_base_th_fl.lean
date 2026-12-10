-- Prove2me | solution 1 for GlobalTheory.Asc.fb_base_th_fl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T12:18:08.51722+00:00
-- url     : https://prove2.me/submissions/e7682626-7d97-4de2-93b2-a5eea579cb81

import Mathlib
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_b9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselBasePointIsUnfoldingBasePointSpecStatement
import Definitions.hex_7f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionFunctionIsUnfoldingNoCompactCoreStatement
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldedBaseTermEqFlatMapLineContractionStatement
import Definitions.hex_1e.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FourierJacobiStepBasePointJacobiFunctionUnfolded
import Theorems.hex_c9.hex_8e.Thm_GlobalTheory_T_besselBasePoint_isUnfoldingBasePoint_spec
import Theorems.hex_89.hex_89.Thm_GlobalTheory_T_jacobiActionFunction_isUnfolding_noCompactCore
import Theorems.hex_96.hex_cd.Thm_GlobalTheory_T_unfoldedBaseTerm_eq_flatMap_lineContraction
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc
open GlobalTheory GlobalTheory.Asc
namespace GlobalTheory.Asc
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (σ : ℕ) (J : JacL D (σ + 1)) (B : BesL D σ) (s : StFB ψ J B), ∃ x₀ : Matrix (Fin B.V.rank) (Fin (σ + 1)) D.host.E, (rat x₀ : Mx D B.V.rank (σ + 1)) = xLast B.d (vecB B.o B.ζ) ∧ IsBase B.V x₀ ∧ Rgrp B.V (rat x₀ : Mx D B.V.rank (σ + 1)) = besGrp B.d B.o ∧ ∀ y : WO J.W₀ B.L → ℂ, GlobalTheory.Unf.FB.Quasi ψ J.W₀ B.L y → IsTh ψ J.d B.V x₀ (fun n => star (jacS ψ J.d B.L (zEll B.L (σ + 1) B.ζ) n y 0) * star (psiFlag ψ J.d n)) ∧ ∀ (vb : VolM D (σ + 1) J.W₀.rank) (vL : VolM D B.L.rank J.W₀.rank) Ψ, IsThetaFunO ψ J.W B.V Ψ → fl ψ J.d B.V s.vS vb s.vU (fun n => star (jacS ψ J.d B.L (zEll B.L (σ + 1) B.ζ) n y 0) * star (psiFlag ψ J.d n)) (rat x₀) Ψ = contractT B.o J.W₀ vL.μ vL.𝓕 (flFB s Ψ) y 0 := by
  intro D ψ σ J B s
  obtain ⟨x₀, hx, hbase, hR, -, -⟩ := GlobalTheory.T.besselBasePoint_isUnfoldingBasePoint_spec D σ B
  refine ⟨x₀, hx, hbase, hR, fun y hy => ⟨GlobalTheory.T.jacobiActionFunction_isUnfolding_noCompactCore D ψ s.weil.std σ J B y hy x₀ hx, fun vb vL Ψ hΨ => ?_⟩⟩
  rw [hx]
  exact (GlobalTheory.T.unfoldedBaseTerm_eq_flatMap_lineContraction D ψ σ J B s vb vL y Ψ hy hΨ).1
end GlobalTheory.Asc
