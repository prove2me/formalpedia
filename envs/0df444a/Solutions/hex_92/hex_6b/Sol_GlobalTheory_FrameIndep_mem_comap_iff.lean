-- Prove2me | solution 1 for GlobalTheory.FrameIndep.mem_comap_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:55:29.61378+00:00
-- url     : https://prove2.me/submissions/26bd1ff1-ff51-4156-a2ef-05e97013f0bb

import Mathlib
import Definitions.hex_26.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstMeasurableSpaceRealSU
import Definitions.hex_e1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RiemannianHaarIndependentOfOrthonormalFrame
import Theorems.hex_db.hex_a7.Thm_GlobalTheory_FrameIndep_isSkew_conj
import Theorems.hex_df.hex_6a.Thm_GlobalTheory_FrameIndep_trace_conj
import Theorems.hex_b9.hex_8d.Thm_GlobalTheory_FrameIndep_herm_skew_iff
import Theorems.hex_f9.hex_fa.Thm_GlobalTheory_FrameIndep_gram_eq
import Theorems.hex_8a.hex_8b.Thm_GlobalTheory_FrameIndep_frame_facts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameIndep
open NumberField MeasureTheory Matrix GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.FrameIndep
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r p : ℕ} {Ψ : Finset (E →+* ℂ)}
    (G : Matrix (Fin r) (Fin r) E) (x : Frame Ψ r) (hx : ∀ τ : Ψ, gram τ.1 G (mat x τ) = sgnMat r p)
    (Y : WW Ψ r) :
    Y ∈ (realLie Ψ G).comap (fromFrame x) ↔ ∀ τ : Ψ, (blk Y τ).trace = 0 ∧ IsSkew (sgnMat r p) (blk Y τ) := by
  rw [Submodule.mem_comap]
  show (∀ τ : Ψ, (Matrix.of (fromFrame x Y τ)).trace = 0 ∧ ∀ u w,
    hermC τ.1 G (Matrix.of (fromFrame x Y τ) *ᵥ u) w + hermC τ.1 G u (Matrix.of (fromFrame x Y τ) *ᵥ w) = 0) ↔ _
  refine forall_congr' fun τ => ?_
  obtain ⟨h1, h2, h3⟩ := frame_facts τ.1 G (mat x τ) (hx τ)
  have e : Matrix.of (fromFrame x Y τ) = mat x τ * blk Y τ * (mat x τ)⁻¹ := rfl
  rw [e, herm_skew_iff, trace_conj h2]
  refine and_congr Iff.rfl ⟨fun h => ?_, fun h => ?_⟩
  · have := isSkew_conj h1 h2 h3 h
    have e2 : (mat x τ)⁻¹ * (mat x τ * blk Y τ * (mat x τ)⁻¹) * mat x τ = blk Y τ := by
      calc _ = ((mat x τ)⁻¹ * mat x τ) * blk Y τ * ((mat x τ)⁻¹ * mat x τ) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2]; simp
    rwa [e2] at this
  · exact isSkew_conj h2 h1 (by rw [← gram_eq]; exact hx τ) h
end GlobalTheory.FrameIndep
