-- Prove2me | solution 1 for GlobalTheory.EisCont.Smooth.MatSmooth.contDiff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:05.618675+00:00
-- url     : https://prove2.me/submissions/09539ba6-edfc-43a7-97eb-20a4594cf7dd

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
theorem solution (h : MatSmooth j ι φ) {k : ℕ} {x : Fin k → ℝ → H} (hx : ∀ i, ContDiff ℝ ∞ fun t => ι (x i t))
    (g : G) : ContDiff ℝ ∞ fun t : Fin k → ℝ => φ (g * (List.ofFn fun i => j (x i (t i))).prod) := by
  obtain ⟨Φ, hΦ, e⟩ := h {g}
  have key : ∀ l : List (Fin k), ContDiff ℝ ∞ fun t : Fin k → ℝ => ι (l.map fun i => x i (t i)).prod := fun l => by
    induction l with
    | nil => exact contDiff_const (c := ι 1)
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul]
      exact CompanionTheory.D.gk.admitted.Gard.contDiff_mul.comp (((hx i).comp (contDiff_apply ℝ ℝ i)).prodMk ih)
  have h2 := (ContinuousMap.evalCLM (M := ℂ) ℝ (⟨g, rfl⟩ : ({g} : Set G))).contDiff.comp (hΦ.comp (key (List.ofFn id)))
  convert h2 using 1
  funext t
  refine Eq.trans ?_ (e ⟨g, rfl⟩ _)
  simp [map_list_prod, List.map_ofFn, Function.comp_def]
