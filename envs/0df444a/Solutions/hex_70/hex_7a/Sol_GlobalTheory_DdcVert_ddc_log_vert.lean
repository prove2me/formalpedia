-- Prove2me | solution 1 for GlobalTheory.DdcVert.ddc_log_vert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:34.348906+00:00
-- url     : https://prove2.me/submissions/8f7d1148-636a-4057-b925-3b82003186f9

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_e8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcLogVertical
import Theorems.hex_1a.hex_40.Thm_GlobalTheory_TorsionForm_FlatAcyc_contrR_apply
import Theorems.hex_1e.hex_da.Thm_GlobalTheory_TorsionForm_FlatAcyc_wedgeR_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.contrR_apply
attribute [local simp] GlobalTheory.TorsionForm.FlatAcyc.wedgeR_apply



set_option autoImplicit false
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.DdcVert
namespace GlobalTheory.DdcVert
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {B : Set E}
    {h : Pt E g → ℝ} (hB : IsOpen B) (hh : ContDiffOn ℝ ∞ h (cov B g))
    (hpos : ∀ P ∈ cov B g, 0 < h P) {b : E} (hb : b ∈ B) (z v w : Fin g → ℂ) :
    ddc (fun Q => Real.log (h Q)) (b, z) (0, v) (0, w) =
      (1 / (4 * π)) *
        (fderiv ℝ (fun z' => fderiv ℝ (fun z'' => Real.log (h (b, z''))) z' (Complex.I • v)) z w -
          fderiv ℝ (fun z' => fderiv ℝ (fun z'' => Real.log (h (b, z''))) z' (Complex.I • w)) z v) := by
  set u : Pt E g → ℝ := fun Q => Real.log (h Q) with hu
  have hU : IsOpen (cov B g) := hB.prod isOpen_univ
  have hmem : ∀ z' : Fin g → ℂ, ((b, z') : Pt E g) ∈ cov B g := fun z' => ⟨hb, Set.mem_univ _⟩
  have hu_cd : ContDiffOn ℝ ∞ u (cov B g) := hh.log (fun P hP => (hpos P hP).ne')
  have hu_at : ∀ z' : Fin g → ℂ, ContDiffAt ℝ ∞ u (b, z') :=
    fun z' => hu_cd.contDiffAt (hU.mem_nhds (hmem z'))
  have hinr : ∀ z' : Fin g → ℂ, HasFDerivAt (fun z'' : Fin g → ℂ => ((b, z'') : Pt E g))
      (ContinuousLinearMap.inr ℝ E (Fin g → ℂ)) z' := fun z' => hasFDerivAt_prodMk_right b z'
  have key1 : ∀ z' y : Fin g → ℂ,
      fderiv ℝ u (b, z') (0, y) = fderiv ℝ (fun z'' => u (b, z'')) z' y := by
    intro z' y
    have hd : DifferentiableAt ℝ u (b, z') := (hu_at z').differentiableAt (by simp)
    exact (DFunLike.congr_fun (hd.hasFDerivAt.comp z' (hinr z')).fderiv y).symm
  have key2 : ∀ y w' : Fin g → ℂ,
      fderiv ℝ (fun Q => fderiv ℝ u Q (0, y)) (b, z) (0, w') =
        fderiv ℝ (fun z' => fderiv ℝ (fun z'' => u (b, z'')) z' y) z w' := by
    intro y w'
    have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) (b, z) := (hu_at z).fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
    have hφ : DifferentiableAt ℝ (fun Q => fderiv ℝ u Q (0, y)) (b, z) :=
      (h1.differentiableAt one_ne_zero).clm_apply (differentiableAt_const _)
    have he : (fun z' => fderiv ℝ (fun z'' => u (b, z'')) z' y) =
        (fun Q => fderiv ℝ u Q (0, y)) ∘ (fun z'' : Fin g → ℂ => ((b, z'') : Pt E g)) := by
      funext z'; simp only [Function.comp_apply, key1]
    rw [he]
    exact (DFunLike.congr_fun (hφ.hasFDerivAt.comp z (hinr z)).fderiv w').symm
  have hs : ∀ y : Fin g → ℂ, Complex.I • ((0 : E), y) = ((0 : E), Complex.I • y) := by
    intro y; simp [Prod.smul_mk]
  unfold ddc
  rw [hs v, hs w, key2, key2]
end GlobalTheory.DdcVert
