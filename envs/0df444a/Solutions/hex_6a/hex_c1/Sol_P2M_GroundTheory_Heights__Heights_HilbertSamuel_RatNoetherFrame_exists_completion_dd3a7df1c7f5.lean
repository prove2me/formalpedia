-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_RatNoetherFrame_exists_completion_dd3a7df1c7f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:36:37.175762+00:00
-- url     : https://prove2.me/submissions/d4221778-b9a0-4716-a19a-2dbb2191777f

import Mathlib
import Definitions.hex_8e.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRatNoetherFrame
import Definitions.hex_e8.hex_8e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodA
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_0b.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodE
import Definitions.hex_8d.hex_72.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStB
import Definitions.hex_d6.hex_f6.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IntToRat
import Definitions.hex_2e.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRatNoetherFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
theorem _root_.solution [Fintype J] {n : ℕ} (L : Fin n → J → ℚ) (hL : LinearIndependent ℚ L) :
    ∃ (B : Matrix J J ℚ) (e : Fin n → J), Function.Injective e ∧ IsInvMat B ∧ ∀ k, B (e k) = L k := by
  classical
  have hs := hL.linearIndepOn_id
  let b := Module.Basis.extend hs
  let σ := b.indexEquiv (Pi.basisFun ℚ J)
  have hsub : ∀ k, L k ∈ hs.extend (Set.subset_univ _) :=
    fun k => Module.Basis.subset_extend hs (Set.mem_range_self k)
  let B : Matrix J J ℚ := Matrix.of fun i => ((σ.symm i : hs.extend (Set.subset_univ _)) : J → ℚ)
  have hBrow : LinearIndependent ℚ (fun i => B i) := by
    have h1 := b.linearIndependent.comp σ.symm σ.symm.injective
    rw [Module.Basis.coe_extend] at h1
    exact h1
  have hdet : IsUnit B.det :=
    (Matrix.isUnit_iff_isUnit_det B).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hBrow)
  refine ⟨B, fun k => σ ⟨L k, hsub k⟩,
    fun a c hac => hL.injective (congrArg Subtype.val (σ.injective hac)),
    ⟨B⁻¹, fun v => ⟨?_, ?_⟩⟩, fun k => ?_⟩
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · change ((σ.symm (σ ⟨L k, hsub k⟩) : hs.extend (Set.subset_univ _)) : J → ℚ) = L k
    rw [Equiv.symm_apply_apply]
end GroundTheory.Heights₂.Heights.HilbertSamuel.RatNoetherFrame
