-- Prove2me | solution 1 for GlobalTheory.BundleIsoGlue.glue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:25:58.794606+00:00
-- url     : https://prove2.me/submissions/63863ca9-383c-4ff3-9de1-61c1d9659ebc

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EntireApplyEqOfPeriodicOfSpanReal
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Definitions.hex_7b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BundleIsomorphismLocalToGlobal
import Theorems.hex_10.hex_ae.Thm_GlobalTheory_BundleIsoGlue_normalise
import Theorems.hex_ed.hex_e5.Thm_GlobalTheory_BundleIsoGlue_uniq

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
open GlobalTheory GlobalTheory.BundleIsoGlue
variable {g : ℕ}
namespace GlobalTheory.BundleIsoGlue
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j₁ j₂ : Fl g → Pt E g → ℂ),
    (∀ l ∈ stdLat g, ∀ P ∈ cov B g, j₁ l P ≠ 0) →
    (∀ b ∈ B, ∃ U : Set E, IsOpen U ∧ b ∈ U ∧ U ⊆ B ∧ ∃ φ, IsBundleIso U τ (stdLat g) j₁ j₂ φ) →
    ∃ φ, IsBundleIso B τ (stdLat g) j₁ j₂ φ ∧ ∀ b ∈ B, φ (zeroSec g b) = 1 := by
  intro g E _ _ B τ hτ j₁ j₂ hj hloc
  have hdet : ∀ b ∈ B, IsUnit ((τ b).map Complex.im).det := fun b hb =>
    isUnit_iff_ne_zero.2 (hτ.2.2 b hb).2.det_pos.ne'
  have hnorm : ∀ b : E, ∃ U : Set E, ∃ ψ : Pt E g → ℂ, b ∈ B → (IsOpen U ∧ b ∈ U ∧ U ⊆ B ∧
      IsBundleIso U τ (stdLat g) j₁ j₂ ψ ∧ ∀ b' ∈ U, ψ (zeroSec g b') = 1) := by
    intro b
    by_cases hb : b ∈ B
    · obtain ⟨U, hU, hbU, hUB, φ, hφ⟩ := hloc b hb
      exact ⟨U, _, fun _ => ⟨hU, hbU, hUB, (normalise hφ).1, (normalise hφ).2⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hb⟩
  choose U ψ hψ using hnorm
  refine ⟨fun P => ψ P.1 P, ⟨?_, fun P hP => (hψ P.1 hP.1).2.2.2.1.2.1 P ⟨(hψ P.1 hP.1).2.1, trivial⟩,
    fun l hl P hP => (hψ P.1 hP.1).2.2.2.1.2.2 l hl P ⟨(hψ P.1 hP.1).2.1, trivial⟩⟩,
    fun b hb => (hψ b hb).2.2.2.2 b (hψ b hb).2.1⟩
  intro P hP
  obtain ⟨hUo, hbU, hUB, hiso, h0⟩ := hψ P.1 hP.1
  have hopen : IsOpen (cov (U P.1) g) := hUo.prod isOpen_univ
  have hmem : P ∈ cov (U P.1) g := ⟨hbU, trivial⟩
  have hev : (fun Q : Pt E g => ψ Q.1 Q) =ᶠ[nhds P] ψ P.1 := by
    filter_upwards [hopen.mem_nhds hmem] with Q hQ
    obtain ⟨b', z⟩ := Q
    obtain ⟨_, hbU', hUB', hiso', h0'⟩ := hψ b' (hUB hQ.1)
    exact uniq hiso' hiso (fun l hl R hR => hj l hl R ⟨hUB' hR.1, trivial⟩) hbU' hQ.1
      (hdet _ (hUB hQ.1)) (h0' _ hbU') (h0 _ hQ.1) z
  exact (((hiso.1 P hmem).differentiableAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq
    hev).differentiableWithinAt
end GlobalTheory.BundleIsoGlue
