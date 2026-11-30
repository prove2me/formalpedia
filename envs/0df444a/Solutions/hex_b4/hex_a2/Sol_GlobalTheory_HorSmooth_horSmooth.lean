-- Prove2me | solution 1 for GlobalTheory.HorSmooth.horSmooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:42:02.690555+00:00
-- url     : https://prove2.me/submissions/0881c4c0-a20a-4d99-a400-b390e0a1e141

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_f1.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftSmooth
import Theorems.hex_90.hex_17.Thm_GlobalTheory_HorSmooth_contDiffOn_tau_C
import Theorems.hex_f1.hex_af.Thm_GlobalTheory_HorSmooth_contDiffOn_flat_inl
import Theorems.hex_14.hex_88.Thm_GlobalTheory_HorSmooth_fderiv_per

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HorSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {g : ℕ}
  {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.HorSmooth
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ), IsPeriodMap B τ →
    ∀ v : E, ContDiffOn ℝ ∞ (fun Q : Pt E g => hor τ Q v) (cov B g) := by
  intro E _ _ _ g B τ hτ v
  have hdv : ∀ i j, ContDiffOn ℝ ∞ (fun P : Pt E g => fderiv ℂ (fun b' => τ b' i j) P.1 v)
      (cov B g) := fun i j => by
    have h1 : ContDiffOn ℂ ∞ (fun b => fderiv ℂ (fun b' => τ b' i j) b) B :=
      (contDiffOn_tau_C hτ i j).fderiv_of_isOpen hτ.1 (by simp)
    have h2 : ContDiffOn ℂ ∞ (fun b => fderiv ℂ (fun b' => τ b' i j) b v) B :=
      h1.clm_apply contDiffOn_const
    exact (h2.restrict_scalars ℝ).comp contDiff_fst.contDiffOn fun P (hP : P ∈ cov B g) => hP.1
  have hF : ContDiffOn ℝ ∞ (fun Q : Pt E g => ((v : E), fun j =>
      ∑ i, ((flat τ Q (Sum.inl i) : ℝ) : ℂ) * fderiv ℂ (fun b' => τ b' i j) Q.1 v)) (cov B g) := by
    refine contDiffOn_const.prodMk (contDiffOn_pi.2 fun j => ContDiffOn.sum fun i _ => ?_)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiffOn_flat_inl hτ i)).mul (hdv i j)
  refine hF.congr fun Q hQ => ?_
  simp only [hor]
  rw [fderiv_per hτ hQ.1]
end GlobalTheory.HorSmooth
