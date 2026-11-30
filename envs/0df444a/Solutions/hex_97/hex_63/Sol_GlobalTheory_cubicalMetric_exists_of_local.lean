-- Prove2me | solution 1 for GlobalTheory.cubicalMetric_exists_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:26:07.867201+00:00
-- url     : https://prove2.me/submissions/671f78cd-49a5-44a9-9850-933e113b5beb

import Mathlib
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_be.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalMetricLocalToGlobal
import Theorems.hex_6a.hex_45.Thm_GlobalTheory_CubicalGlue_isOpen_cov
import Theorems.hex_f5.hex_2c.Thm_GlobalTheory_CubicalGlue_ddc_congr
import Theorems.hex_f1.hex_a4.Thm_GlobalTheory_CubicalGlue_agree_on_inter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory.CubicalGlue
namespace GlobalTheory
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), (∀ b₀ ∈ B, ∃ U : Set E, IsOpen U ∧ b₀ ∈ U ∧ U ⊆ B ∧ ∃ h, IsCubicalMetric U τ j r h) → ∃ h, IsCubicalMetric B τ j r h := by
  intro g E _ _ _ B τ hτ j r hloc
  classical
  choose U hUo hbU hUB hh hcub using hloc
  let H : Pt E g → ℝ := fun P => if hP : P.1 ∈ B then hh P.1 hP P else 1
  have key : ∀ b (hb : b ∈ B), ∀ Q ∈ cov (U b hb) g, H Q = hh b hb Q := by
    intro b hb Q hQ
    have hQB : Q.1 ∈ B := hUB b hb hQ.1
    simp only [H, dif_pos hQB]
    exact agree_on_inter hτ (hUo _ hQB) (hUB _ hQB) (hUo b hb) (hcub _ hQB) (hcub b hb)
      ⟨⟨hbU _ hQB, hQ.1⟩, trivial⟩
  have mem : ∀ P : Pt E g, ∀ hb : P.1 ∈ B, P ∈ cov (U P.1 hb) g := fun P hb =>
    ⟨hbU _ hb, trivial⟩
  have hev : ∀ P : Pt E g, ∀ hb : P.1 ∈ B, H =ᶠ[nhds P] hh P.1 hb := fun P hb =>
    Filter.eventually_of_mem ((isOpen_cov (hUo _ hb)).mem_nhds (mem P hb)) (key _ hb)
  refine ⟨H, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · refine contDiffOn_of_locally_contDiffOn fun P hP => ⟨cov (U P.1 hP.1) g,
      isOpen_cov (hUo _ hP.1), mem P hP.1, ?_⟩
    exact ((hcub _ hP.1).1.1.congr (fun Q hQ => key _ hP.1 Q hQ)).mono Set.inter_subset_right
  · intro P hP
    rw [key _ hP.1 P (mem P hP.1)]
    exact (hcub _ hP.1).1.2.1 P (mem P hP.1)
  · intro l hl P hP
    have hm : transl τ l P ∈ cov (U P.1 hP.1) g := mem P hP.1
    rw [key _ hP.1 P (mem P hP.1), key _ hP.1 _ hm]
    exact (hcub _ hP.1).1.2.2 l hl P (mem P hP.1)
  · intro P hP v w
    have hl : (fun Q => Real.log (H Q)) =ᶠ[nhds P] fun Q => Real.log (hh P.1 hP.1 Q) :=
      (hev P hP.1).mono fun Q hQ => by simp only [hQ]
    rw [ddc_congr hl]
    exact (hcub _ hP.1).2.1 P (mem P hP.1) v w
  · intro b hb
    rw [key b hb (zeroSec g b) ⟨hbU b hb, trivial⟩]
    exact (hcub b hb).2.2 b (hbU b hb)
end GlobalTheory
