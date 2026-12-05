-- Prove2me | solution 1 for PositivityTheory.RL.Frame.inertia_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:10:57.908327+00:00
-- url     : https://prove2.me/submissions/5361ae25-fdc3-423c-916d-bfaf33d205eb

import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_86.hex_32.Def_Development_WeilBound_CoreStatements_GaussianSeminormBounds_RealSeminormFiltration_RLFrame
import Theorems.hex_e7.hex_52.Thm_PositivityTheory_RL_Frame_quad_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix ComplexOrder MatrixOrder
open Formalism.BasicNotions.TH GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open PositivityTheory PositivityTheory.RL PositivityTheory.RL.Frame
theorem solution {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (d : α → ℝ) (e : β → ℝ)
    (G : Matrix β α ℂ) (h : Gᴴ * Matrix.diagonal (fun b => (e b : ℂ)) * G = Matrix.diagonal (fun a => (d a : ℂ))) :
    Fintype.card {a // 0 < d a} ≤ Fintype.card {b // 0 < e b} := by
  classical
  let ext : ({a // 0 < d a} → ℂ) →ₗ[ℂ] (α → ℂ) :=
    { toFun := fun v a => if h : 0 < d a then v ⟨a, h⟩ else 0
      map_add' := by
        intro v w; funext a; by_cases h : 0 < d a <;> simp [h]
      map_smul' := by
        intro c v; funext a; by_cases h : 0 < d a <;> simp [h] }
  let f : ({a // 0 < d a} → ℂ) →ₗ[ℂ] ({b // 0 < e b} → ℂ) :=
    (LinearMap.funLeft ℂ ℂ Subtype.val) ∘ₗ G.mulVecLin ∘ₗ ext
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hw : ∀ b, 0 < e b → (G *ᵥ ext v) b = 0 := fun b hb => congrFun hv ⟨b, hb⟩
    have h1 : star (ext v) ⬝ᵥ (Matrix.diagonal (fun a => (d a : ℂ))) *ᵥ ext v =
        star (G *ᵥ ext v) ⬝ᵥ (Matrix.diagonal (fun b => (e b : ℂ))) *ᵥ (G *ᵥ ext v) := by
      rw [← h, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [quad_diag, quad_diag, Complex.ofReal_inj] at h1
    have h2 : ∑ b, e b * Complex.normSq ((G *ᵥ ext v) b) ≤ 0 := by
      refine Finset.sum_nonpos fun b _ => ?_
      by_cases hb : 0 < e b
      · simp [hw b hb]
      · exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hb) (Complex.normSq_nonneg _)
    have h3 : ∀ a ∈ Finset.univ, 0 ≤ d a * Complex.normSq (ext v a) := by
      intro a _
      by_cases ha : 0 < d a
      · exact mul_nonneg ha.le (Complex.normSq_nonneg _)
      · simp [ext, ha]
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg h3).mp (le_antisymm (h1 ▸ h2) (Finset.sum_nonneg h3))
    funext a
    have h5 := h4 a.1 (Finset.mem_univ _)
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact absurd h6 a.2.ne'
    · have h7 := Complex.normSq_eq_zero.mp h6
      simpa [ext, a.2] using h7
  simpa using LinearMap.finrank_le_finrank_of_injective hf
