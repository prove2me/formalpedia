-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone.lift0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:30:43.796151+00:00
-- url     : https://prove2.me/submissions/f4a44eae-a918-437f-97a7-3e183c58bd95

import Definitions.hex_bc.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IsKRelationCompactWordAction
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_4f.hex_dc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_InnerCompactWordActionAdjoint
import Theorems.hex_1c.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_ipK_apply
import Theorems.hex_96.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_ipK_symm
import Theorems.hex_3d.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_inner_compactWordAction_adjoint
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_0b.hex_5d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_compactWordAction_single
import Theorems.hex_b5.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_Cone_contraction_compactWordAction
import Theorems.hex_34.hex_34.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_adLW_length
import Theorems.hex_fe.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sT_surj
import Theorems.hex_ae.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_lift_khw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
theorem _root_.solution (hV : IsKStableSub ε E V) [FiniteDimensional ℂ V] (hE : IsGlRep E) (hU : IsKUnitary ε E)
    {μ : Fin n → ℝ} {f : Fin n → M} (hf : ∀ c, f c ∈ genSub E V) (hμ : ∀ c, IsKHWVec ε E μ (f c)) :
    ∃ u, IsKHWVec ε (compactWordAction ε E V hV) μ u ∧ sT E V u = f := by
  obtain ⟨x, rfl⟩ := sT_surj E V f hf
  set R := x.support.sup fun p => p.1.length with hR
  let S : Set (List (Fin n × Fin n) × Fin n) := {p | p.1.length ≤ R}
  have hSf : S.Finite := ((List.finite_length_le (Fin n × Fin n) R).prod Set.finite_univ).subset
    fun p hp => ⟨hp, trivial⟩
  have := hSf.to_subtype
  have hfd : FiniteDimensional ℂ (Finsupp.supported V ℂ S) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp (M := V) (R := ℂ) S).symm
  have hS : IsKStableSub ε (compactWordAction ε E V hV) (Finsupp.supported V ℂ S) := by
    intro a b hab y hy
    rw [← Finsupp.sum_single y, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hpS : p.1.length ≤ R := hy hp
    rw [compactWordAction_single]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun w' hw' =>
      Submodule.smul_mem _ _ (Finsupp.single_mem_supported ℂ _ ?_)) ?_
    · show w'.length ≤ R
      rw [TRA.adLW_length a b _ _ hw']; exact hpS
    · rw [dif_pos hab]
      exact Finsupp.single_mem_supported ℂ _ hpS
  let cr : InnerProductSpace.Core ℂ (KS (n := n) V) :=
    { inner := fun x y => ipK V x y
      conj_inner_symm := fun x y => ipK_symm x y
      re_inner_nonneg := fun x => by
        rw [ipK_apply, map_sum]; exact sum_nonneg fun p _ => inner_self_nonneg
      add_left := fun x y z => by rw [map_add, LinearMap.add_apply]
      smul_left := fun x y r => by rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
      definite := fun x hx => by
        have h1 := congrArg RCLike.re hx
        rw [ipK_apply, map_sum, map_zero,
          sum_eq_zero_iff_of_nonneg fun p _ => inner_self_nonneg] at h1
        ext1 p
        by_cases hp : p ∈ x.support
        · have h2 := h1 p hp
          rw [inner_self_eq_norm_sq] at h2
          exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2)
        · exact Finsupp.notMem_support_iff.mp hp }
  let _ : NormedAddCommGroup (KS (n := n) V) := @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _ cr
  let _ : InnerProductSpace ℂ (KS (n := n) V) := InnerProductSpace.ofCore cr.toCore
  obtain ⟨u, -, -, h1, h2⟩ := lift_khw (ε := ε) (A := compactWordAction ε E V hV) (μ := μ)
    (B := fun a b => (E a b).compLeft (Fin n)) (fun a b hab x y => inner_compactWordAction_adjoint hV hU hab x y) (sT E V)
    (fun a b hab x => funext fun c => contraction_compactWordAction hV hE a b hab x c) hfd hS (x₀ := x)
    (fun p hp => Finset.le_sup (f := fun p : List (Fin n × Fin n) × Fin n => p.1.length) hp)
    ⟨fun a => funext fun c => (hμ c).1 a, fun a b hab he => funext fun c => (hμ c).2 a b hab he⟩
  exact ⟨u, h1, h2⟩
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.Cone
