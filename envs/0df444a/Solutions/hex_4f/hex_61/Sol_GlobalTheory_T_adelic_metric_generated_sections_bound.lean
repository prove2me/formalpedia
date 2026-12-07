-- Prove2me | solution 1 for GlobalTheory.T.adelic_metric_generated_sections_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:12:11.060246+00:00
-- url     : https://prove2.me/submissions/a857342f-122d-43ef-9486-e638741f0187

import Mathlib
import Definitions.hex_1f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBound
import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicMetricGeneratedSectionsBoundStatement
import Theorems.hex_92.hex_e3.Thm_GlobalTheory_AnalyticLineDerivative_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_bf.hex_7c.Thm_GlobalTheory_ProjVar_Var_Met_SmoothOn_mPow
import Theorems.hex_35.hex_15.Thm_GlobalTheory_TrueGeo_ExtConj_main
import Theorems.hex_37.hex_06.Thm_GlobalTheory_TrueGeo_HtEvalUp_main
import Theorems.hex_1d.hex_4c.Thm_GlobalTheory_TrueGeo_HtTwist_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar Formalism.BasicNotions GlobalTheory.TrueGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (k : ℕ+) (x : Y.X),
    IsClosed ({x} : Set Y.X) →
    (∀ y : AlgPt Y, below y.1 = x → {v : HeightOneSpectrum (𝓞 F) | ∃ e : Ext v, A.lg v e y ≠ 0}.Finite) →
    ∀ s : Y.Fn, ((k : ℕ) • A.D).GeneratesAt x s →
    ∀ (α : (F →+* ℂ) → ℝ) (β : HeightOneSpectrum (𝓞 F) → ℝ), (Function.support β).Finite →
    (∀ (σ : F →+* ℂ) (z : Pts Y σ), under z = x →
      Real.exp (-(2 * α σ)) ≤ C.pn Y σ _ (C.mPow Y σ A.D (k : ℕ) (A.m σ)) (C.cx Y σ s) z) →
    (∀ (v : HeightOneSpectrum (𝓞 F)) (e : Ext v) (y : AlgPt Y), below y.1 = x →
      Real.exp (-β v) ≤ e.w (valAt y.1 (s * (eqn A.D x : Y.Fn) ^ (k : ℕ))) * Real.exp ((k : ℕ) * A.lg v e y)) →
    A.ht x ≤ (∑ σ : F →+* ℂ, (α σ + (k : ℕ) * (A.n : ℕ) * A.ci (InfinitePlace.mk σ)) + ∑ᶠ v, β v) /
      ((k : ℕ) * (A.n : ℕ) * (Module.finrank ℚ F : ℝ)) := by
  first | exact @GlobalTheory.TrueGeo.HtEvalUp.main | exact GlobalTheory.TrueGeo.HtEvalUp.main | (intros; apply GlobalTheory.TrueGeo.HtEvalUp.main <;> assumption)
end _root_.GlobalTheory.T
