-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LP.lpc_formMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:59:22.067232+00:00
-- url     : https://prove2.me/submissions/542f3f22-d0f9-4fa4-9b61-ac0e1ded1f2c

import Definitions.hex_44.hex_46.Def_Formalism_PieriBlockIdeals_StatementLP
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Definitions.hex_a1.hex_6b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LpcDpartCommEps
import Theorems.hex_fc.hex_28.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_glrel
import Theorems.hex_eb.hex_50.Thm_Formalism_CohomologicalDescent_LP_lpc_Dpart_diag
import Theorems.hex_3b.hex_e6.Thm_Formalism_CohomologicalDescent_LP_lpc_form_apply
import Theorems.hex_32.hex_13.Thm_Formalism_CohomologicalDescent_LP_lpc_form_unitY
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LP
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.LP
theorem _root_.solution {K P M : Type} {q : ℕ} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup M] [Module K M]
    [DecidableEq P] [Fintype P] (EM : Fin q → Fin q → Module.End K M) (B : LinearMap.BilinForm K M) (n : ℕ) (h : FormMod EM B)
    (j : ℕ) : FormMod (Dpart K EM j : Fin q → Fin q → Module.End K (Tens (Fin q) P M n)) (tensForm n B) where
  gl := lpc_Dpart_glrel K h.gl j
  symm := by
    intro x y
    rw [lpc_form_apply, lpc_form_apply]
    exact Finset.sum_congr rfl fun g _ => h.symm _ _
  pos := by
    intro x hx
    obtain ⟨g, hg⟩ : ∃ g, x g ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hx (funext hc)
    rw [lpc_form_apply]
    refine Finset.sum_pos' ?_ ⟨g, Finset.mem_univ _, h.pos _ hg⟩
    intro g' _
    by_cases h0 : x g' = 0
    · simp [h0]
    · exact (h.pos _ h0).le
  adj := by
    intro a b x y
    unfold Dpart
    simp only [LinearMap.add_apply, map_add, LinearMap.sum_apply, map_sum, lpc_form_unitY]
    congr 1
    rw [lpc_form_apply, lpc_form_apply]
    exact Finset.sum_congr rfl fun g _ => h.adj a b _ _
  diag := by
    intro a
    rw [eq_top_iff]
    intro z _
    have hz : z = ∑ g, LinearMap.single K (fun _ : Fin n → Fin q × P => M) g (z g) := by
      funext g'
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hz]
    refine Submodule.sum_mem _ fun g _ => ?_
    have hm : z g ∈ ⨆ μ : K, Module.End.eigenspace (EM a a) μ := by
      rw [h.diag a]
      trivial
    refine Submodule.iSup_induction (motive := fun m => LinearMap.single K (fun _ : Fin n → Fin q × P => M) g m ∈
      ⨆ μ : K, Module.End.eigenspace (Dpart K EM j a a : Module.End K (Tens (Fin q) P M n)) μ) _ hm ?_ ?_ ?_
    · intro μ m hμ
      refine Submodule.mem_iSup_of_mem (μ + (lpc_cnt j a g : K)) ?_
      rw [Module.End.mem_eigenspace_iff] at hμ ⊢
      funext g'
      rw [lpc_Dpart_diag]
      by_cases hg : g' = g
      · subst hg
        simp [hμ, add_smul]
      · simp [hg]
    · simp
    · intro m1 m2 h1 h2
      rw [map_add]
      exact Submodule.add_mem _ h1 h2
end Formalism.CohomologicalDescent.LP
