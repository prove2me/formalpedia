-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC.multilinear_mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:12.677328+00:00
-- url     : https://prove2.me/submissions/0fb0e0db-9218-4e00-88a8-d58bf0b98ee8

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Definitions.hex_ac.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartFormsBaseChange
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4
open CrystallineSemistableComparison.Onto
open GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
open TensorProduct
namespace GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
theorem _root_.solution {R ι M N : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : MultilinearMap R (fun _ : ι => M) N) (X : ι → Set M) (T : Submodule R N)
    (h : ∀ w : ι → M, (∀ i, w i ∈ X i) → f w ∈ T) (v : ι → M)
    (hv : ∀ i, v i ∈ Submodule.span R (X i)) : f v ∈ T := by
  have key : ∀ (s : Finset ι) (w : ι → M), (∀ i ∈ s, w i ∈ Submodule.span R (X i)) → (∀ i, i ∉ s → w i ∈ X i) →
      f w ∈ T := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro w _ hw; exact h w fun i => hw i (by simp)
    | insert i s hi ih =>
      intro w h1 h2
      have hup : ∀ x ∈ Submodule.span R (X i), f (Function.update w i x) ∈ T := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx =>
          refine ih _ (fun j hj => ?_) (fun j hj => ?_)
          · have hji : j ≠ i := fun e => hi (e ▸ hj)
            rw [Function.update_of_ne hji]
            exact h1 j (Finset.mem_insert_of_mem hj)
          · by_cases hji : j = i
            · subst hji
              rw [Function.update_self]
              exact hx
            · rw [Function.update_of_ne hji]
              exact h2 j (by simp [hji, hj])
        | zero =>
          rw [f.map_coord_zero i (Function.update_self i 0 w)]
          exact T.zero_mem
        | add x y _ _ hx hy =>
          rw [f.map_update_add]
          exact T.add_mem hx hy
        | smul c x _ hx =>
          rw [f.map_update_smul]
          exact T.smul_mem c hx
      have := hup _ (h1 i (Finset.mem_insert_self _ _))
      rwa [Function.update_eq_self] at this
  exact key Finset.univ v (fun i _ => hv i) (fun i hi => absurd (Finset.mem_univ i) hi)
end GlobalTheory.CompanionTheory.SurjectionOntoH4.RelBC
