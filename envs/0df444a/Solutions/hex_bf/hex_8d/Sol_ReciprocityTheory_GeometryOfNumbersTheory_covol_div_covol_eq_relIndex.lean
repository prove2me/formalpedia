-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.covol_div_covol_eq_relIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:33:56.519283+00:00
-- url     : https://prove2.me/submissions/86c44a6c-7702-4694-93b4-97e18f45a05e

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_5b.hex_12.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_EllipsoidSt
import Definitions.hex_40.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MeasurePreservingSwapPi
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open MeasureTheory Module NumberField Set
set_option backward.isDefEq.respectTransparency.types false
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L₁ L₂ : Submodule ℤ E) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    [DiscreteTopology L₂] [IsZLattice ℝ L₂] (h : L₁ ≤ L₂) :
    ZLattice.covolume L₁ μ / ZLattice.covolume L₂ μ =
      L₁.toAddSubgroup.relIndex L₂.toAddSubgroup := by
  classical
  let b₂ := Module.Free.chooseBasis ℤ L₂
  let e : Module.Free.ChooseBasisIndex ℤ L₁ ≃ Module.Free.ChooseBasisIndex ℤ L₂ :=
    Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ← Module.finrank_eq_card_chooseBasisIndex,
        ZLattice.rank ℝ L₁, ZLattice.rank ℝ L₂])
  let b₁ := (Module.Free.chooseBasis ℤ L₁).reindex e
  let b₀ := b₂.ofZLatticeBasis ℝ L₂
  have h1 := ZLattice.covolume_eq_det_mul_measureReal L₁ μ b₁ b₀
  have h2 := ZLattice.covolume_eq_det_mul_measureReal L₂ μ b₂ b₀
  have hb : ((↑) ∘ b₂ : _ → E) = ⇑b₀ := by ext i; simp [b₀, Basis.ofZLatticeBasis_apply]
  rw [hb, Basis.det_self, abs_one, one_mul] at h2
  have hpos := ZLattice.covolume_pos L₂ μ
  rw [h2] at hpos
  rw [h1, h2, mul_div_assoc, div_self hpos.ne', mul_one,
    AddSubgroup.relIndex_eq_natAbs_det L₁.toAddSubgroup L₂.toAddSubgroup h b₁ b₂,
    Nat.cast_natAbs, Int.cast_abs]
  congr 1
  rw [Basis.det_apply, Basis.det_apply, Int.cast_det]
  congr; ext i j
  rw [Matrix.map_apply, Basis.toMatrix_apply, Basis.toMatrix_apply]
  exact (b₂.ofZLatticeBasis_repr_apply ℝ L₂ ⟨b₁ j, h (Submodule.coe_mem _)⟩ i)
end ReciprocityTheory.GeometryOfNumbersTheory
