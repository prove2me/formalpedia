-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.MatSmooth.der
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:24:04.285147+00:00
-- url     : https://prove2.me/submissions/7a112ee9-35b7-42e8-ace6-b1084b3ad230

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_6c.hex_e8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__SiegelEisensteinContinuationOfDoublingMethod_c7975a4d50dc59a4
import Definitions.hex_8d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MixSDblDecZero
import Definitions.hex_22.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyOnto
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_2e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionSmooth
import Theorems.hex_09.hex_a3.Thm_CompanionTheory_D_gk_admitted_Gard_contDiff_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter GlobalTheory.Doubling GlobalTheory.EisCont
open CompanionTheory.D.gk.admitted.Gard (contDiff_integral_comp contDiff_Phi isCompact_mul_inv integral_mul_right_of_conj)
open scoped ContDiff NNReal
open GlobalTheory GlobalTheory.EisCont GlobalTheory.EisCont.Smooth
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] {N : ℕ}
  (j : H →* G) (ι : H →* Matrix (Fin N) (Fin N) ℂ)
variable {j ι} {φ : G → ℂ}
omit [IsTopologicalGroup G]
theorem solution (h : MatSmooth j ι φ) {x : ℝ → H} (hx : ContDiff ℝ ∞ fun t => ι (x t)) :
    MatSmooth j ι fun g => deriv (fun t => φ (g * j (x t))) 0 := by
  intro C _
  obtain ⟨Φ, hΦ, e⟩ := h C
  have hm : ∀ M : Matrix (Fin N) (Fin N) ℂ, ContDiff ℝ ∞ fun X : Matrix (Fin N) (Fin N) ℂ => X * M := fun M =>
    CompanionTheory.D.gk.admitted.Gard.contDiff_mul.comp (contDiff_id.prodMk contDiff_const)
  refine ⟨fun X => fderiv ℝ Φ (X * ι (x 0)) (X * deriv (fun t => ι (x t)) 0),
    ((hΦ.fderiv_right (m := ∞) le_rfl).comp (hm _)).clm_apply (hm _), fun c y => ?_⟩
  have h1 := (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℝ (ι y))).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (hx.differentiable (by simp) 0).hasDerivAt
  have h2 := (ContinuousMap.evalCLM (M := ℂ) ℝ c).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    ((hΦ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)
  refine Eq.trans (congrArg (fun u : ℝ → ℂ => deriv u 0) (funext fun t => ?_)) h2.deriv
  rw [mul_assoc, ← map_mul, e, map_mul]
  rfl
