-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.proj_two_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:07:45.885722+00:00
-- url     : https://prove2.me/submissions/6be1aaf3-e78f-407e-9ad7-174831b66e3c

import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Definitions.hex_b9.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealDirection
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col Topology
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (t : EuclideanSpace ℂ (Fin (gB (IR I)))) : p2 (IR I) (jj (IR I) t) = jj (IR I) t := by
  have hmem : jj (IR I) t ∈ V2 (IR I) := ((ob2 (IR I)).repr.symm t).2
  have hz : ∀ k, z (IR I) k (jj (IR I) t) = 0 := by
    intro k
    have h0 : inner ℂ (e (IR I) k) (jj (IR I) t) = 0 :=
      (Submodule.mem_orthogonal _ _).1 hmem _ (Submodule.subset_span ⟨k, rfl⟩)
    rw [PiLp.inner_apply] at h0
    simp only [z, Hf]
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]
  simp only [p2, p1, hz, zero_smul, Finset.sum_const_zero, sub_zero]
end ReciprocityTheory.ChartRestriction.G.I2.ZM
