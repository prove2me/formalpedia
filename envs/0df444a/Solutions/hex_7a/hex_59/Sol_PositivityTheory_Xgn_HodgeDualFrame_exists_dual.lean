-- Prove2me | solution 1 for PositivityTheory.Xgn.HodgeDualFrame.exists_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:25:46.361893+00:00
-- url     : https://prove2.me/submissions/ddc4a561-ed5f-43ba-864e-8e449c940a17

import Mathlib
import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_4d.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_BundleObjects
import Definitions.hex_33.hex_9c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_HodgeDualFrameExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GlobalTheory.CompanionTheory.Ar.Num (dotDual)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.HodgeDualFrame
namespace PositivityTheory.Xgn.HodgeDualFrame
theorem _root_.solution {Ω : Type} [Field Ω] {r : ℕ} (b : Fin r → Fin r → Ω)
    (hli : LinearIndependent Ω b) (hsp : Submodule.span Ω (Set.range b) = ⊤) :
    ∃ d : Fin r → Fin r → Ω, (∀ (a : Fin r → Ω) (q : Fin r), (∑ p, a p • b p) ⬝ᵥ d q = a q) ∧
      ∀ e : Fin r → Ω, e = ∑ q, (b q ⬝ᵥ e) • d q := by
  classical
  let M : Matrix (Fin r) (Fin r) Ω := Matrix.of b
  have hu : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hli
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hu
  have hrow : ∀ p q, b p ⬝ᵥ (fun i => M⁻¹ i q) = if p = q then 1 else 0 := by
    intro p q
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hdet) p) q
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  refine ⟨fun q i => M⁻¹ i q, ?_, ?_⟩
  · intro a q
    rw [sum_dotProduct]
    simp_rw [smul_dotProduct, hrow]
    simp
  · intro e
    have h := Matrix.mulVec_mulVec e M⁻¹ M
    rw [Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec] at h
    funext i
    calc e i = Matrix.mulVec M⁻¹ (Matrix.mulVec M e) i := by rw [h]
      _ = _ := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro q _
        rw [mul_comm]
        rfl
end PositivityTheory.Xgn.HodgeDualFrame
