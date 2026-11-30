-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UnitB.actM_mem_perpPerp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:18:00.194569+00:00
-- url     : https://prove2.me/submissions/9e034b26-0b6e-4f34-9cca-d9a97930c885

import Definitions.hex_06.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeC
import Definitions.hex_f7.hex_5b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_UnitarizeD
import Theorems.hex_34.hex_d4.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_inner_sig
import Theorems.hex_d5.hex_15.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_sig_inner
import Theorems.hex_62.hex_cf.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_sig_inv_apply
import Theorems.hex_e2.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_sig_mul
import Theorems.hex_b3.hex_e2.Thm_ReciprocityTheory_ChartRestriction_DS_UnitB_umat_ex


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UnitB
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {D : Submodule ℂ H} {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.UnitB
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E) (V : Submodule ℂ D)
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) {v : D} (hv : v ∈ perpPerp ε σ V) :
    actM E X v ∈ perpPerp ε σ V := by
  intro u hu
  have hz : ∀ t : ℝ, inner ℂ u (σ (NormedSpace.exp ((t : ℂ) • X)) (v : H)) = 0 := by
    intro t
    rw [← umat_ex hX t, inner_sig hσ]
    refine hv _ fun g y hy => ?_
    rw [← sig_inner hσ (ex X hX t), sig_inv_apply hσ, ← ContinuousLinearMap.comp_apply, ← sig_mul hσ]
    exact hu _ y hy
  have hd : HasDerivAt (fun t : ℝ => inner ℂ u (σ (NormedSpace.exp ((t : ℂ) • X)) (v : H)))
      (inner ℂ u ((actM E X v : D) : H)) 0 := by
    exact ((innerSL ℂ u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hD.deriv X hX v)
  have hf : (fun t : ℝ => inner ℂ u (σ (NormedSpace.exp ((t : ℂ) • X)) (v : H))) = fun _ => 0 :=
    funext hz
  rw [hf] at hd
  exact hd.unique (hasDerivAt_const 0 0)
end ReciprocityTheory.ChartRestriction.DS.UnitB
