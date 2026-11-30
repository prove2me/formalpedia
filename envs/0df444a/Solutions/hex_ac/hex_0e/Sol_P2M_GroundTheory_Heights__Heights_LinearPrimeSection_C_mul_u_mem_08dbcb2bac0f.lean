-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LinearPrimeSection_C_mul_u_mem_08dbcb2bac0f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:51:01.415117+00:00
-- url     : https://prove2.me/submissions/b1b4d8ba-1a5a-4d7b-90fd-14f3d8a0ee57

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
import Theorems.hex_a5.hex_08.Thm_P2M_GroundTheory_Heights__Heights_LinPrimeExample_linPointMap_first_e207aea439ea


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]
namespace GroundTheory.Heights₂.Heights.LinearPrimeSection
theorem _root_.solution {m : ℕ} (α : T → k) (M : T → Fin m → k) (hα : Submodule.span ℤ (Set.range α) = ⊤) (x : k) :
    C x * X none ∈ (linPointMap α M).range := by
  have hx : x ∈ Submodule.span ℤ (Set.range α) := hα ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, rfl⟩ := hy
    exact ⟨graphFirst t, LinPrimeExample.linPointMap_first α M t⟩
  | zero => simp only [map_zero, zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add, add_mul]; exact add_mem hy hz
  | smul a y _ hy => rw [map_zsmul, smul_mul_assoc]; exact zsmul_mem hy a
end GroundTheory.Heights₂.Heights.LinearPrimeSection
