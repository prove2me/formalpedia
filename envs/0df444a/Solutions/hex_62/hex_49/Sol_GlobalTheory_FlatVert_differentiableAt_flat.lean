-- Prove2me | solution 1 for GlobalTheory.FlatVert.differentiableAt_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:17:55.23493+00:00
-- url     : https://prove2.me/submissions/7584eac2-7c74-491b-a512-532441b535f8

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapFlatDerivative
import Theorems.hex_60.hex_4e.Thm_GlobalTheory_FlatVert_differentiableAt_inv_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.FlatVert
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
namespace GlobalTheory.FlatVert
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
    (hτ : IsPeriodMap B τ) {b : E} (hb : b ∈ B) (z : Fin g → ℂ) :
    DifferentiableAt ℝ (flat τ) (b, z) := by
  have hent : ∀ i j, DifferentiableAt ℝ (fun P : Pt E g => τ P.1 i j) (b, z) := fun i j => by
    have h1 : DifferentiableAt ℝ (fun b => τ b i j) b :=
      ((hτ.2.1 i j).differentiableAt (hτ.1.mem_nhds hb)).restrictScalars ℝ
    have h2 : DifferentiableAt ℝ (fun P : Pt E g => P.1) (b, z) := differentiableAt_fst
    exact h1.comp (b, z) h2
  have him : ∀ i j, DifferentiableAt ℝ (fun P : Pt E g => ((τ P.1).map Complex.im) i j) (b, z) :=
    fun i j => by
      simp only [Matrix.map_apply]
      exact Complex.imCLM.differentiableAt.comp _ (hent i j)
  have hre : ∀ i j, DifferentiableAt ℝ (fun P : Pt E g => ((τ P.1).map Complex.re) i j) (b, z) :=
    fun i j => by
      simp only [Matrix.map_apply]
      exact Complex.reCLM.differentiableAt.comp _ (hent i j)
  have hdet : ((τ b).map Complex.im).det ≠ 0 := ((hτ.2.2 b hb).2.det_pos).ne'
  have hinv := differentiableAt_inv_of (M := fun P : Pt E g => (τ P.1).map Complex.im) him hdet
  have hzi : ∀ j, DifferentiableAt ℝ (fun P : Pt E g => (P.2 j).im) (b, z) := fun j => by fun_prop
  have hzr : ∀ j, DifferentiableAt ℝ (fun P : Pt E g => (P.2 j).re) (b, z) := fun j => by fun_prop
  have hp : ∀ i, DifferentiableAt ℝ (fun P : Pt E g =>
      ((fun j => (P.2 j).im) ᵥ* ((τ P.1).map Complex.im)⁻¹) i) (b, z) := fun i => by
    simp only [Matrix.vecMul, dotProduct]
    exact DifferentiableAt.fun_sum fun j _ => (hzi j).mul (hinv j i)
  rw [differentiableAt_pi]
  rintro (i | i)
  · exact hp i
  · simp only [flat, flatOf, Sum.elim_inr, Pi.sub_apply]
    refine (hzr i).sub ?_
    simp only [Matrix.vecMul, dotProduct] at hp ⊢
    exact DifferentiableAt.fun_sum fun k _ => (hp k).mul (hre k i)
end GlobalTheory.FlatVert
