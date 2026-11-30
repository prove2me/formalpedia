-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.rk_li_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:29:59.377584+00:00
-- url     : https://prove2.me/submissions/f0e772a7-8e76-4ce0-bcac-04dcc7838cb4

import Definitions.hex_c9.hex_41.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitC
import Definitions.hex_2a.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_SplitR
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply



set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
open scoped InnerProductSpace
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution (X : PT E) {ι : Type} [Fintype ι] (u : ι → Vsp X.dim) (hu : ∀ i, u i ∈ X.L)
    (hli : LinearIndependent ℤ u) : LinearIndependent ℝ u := by
  classical
  have hc : ∀ i k, ∃ n : ℤ, (n : ℝ) = X.b.repr (u i) k := fun i k => by
    obtain ⟨n, hn⟩ := (X.b.mem_span_iff_repr_mem ℤ (u i)).1 (hu i) k
    exact ⟨n, by simpa using hn⟩
  choose v hv using hc
  have hu' : ∀ i, X.b.equivFun.symm (fun k => algebraMap ℤ ℝ (v i k)) = u i := fun i =>
    X.b.equivFun.symm_apply_eq.2 (funext fun k => by simp [hv])
  have h1 : LinearIndependent ℤ v := by
    have heq : u = (X.b.equivFun.symm.toLinearMap.restrictScalars ℤ).comp
        ((Algebra.linearMap ℤ ℝ).compLeft _) ∘ v := by
      funext i; rw [← hu' i]; rfl
    rw [heq] at hli
    exact hli.of_comp
  have h2 : LinearIndependent ℝ (fun i => algebraMap ℤ ℝ ∘ v i) :=
    linearIndependent_algebraMap_comp_iff.2 h1
  have h3 := h2.map' X.b.equivFun.symm.toLinearMap (LinearEquiv.ker _)
  have heq2 : u = X.b.equivFun.symm.toLinearMap ∘ (fun i => algebraMap ℤ ℝ ∘ v i) := by
    funext i; exact (hu' i).symm
  rw [heq2]
  exact h3
end ReciprocityTheory.ChartRestriction.G.I2
