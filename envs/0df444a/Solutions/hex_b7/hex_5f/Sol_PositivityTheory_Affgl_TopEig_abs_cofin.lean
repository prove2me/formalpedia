-- Prove2me | solution 1 for PositivityTheory.Affgl.TopEig.abs_cofin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:40:44.817158+00:00
-- url     : https://prove2.me/submissions/6720f519-e441-4999-89fe-b732373c85c9

import Definitions.hex_a8.hex_c7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_GenSpace
import Definitions.hex_71.hex_7e.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_AffineGLForms_TopEig
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl
open PositivityTheory PositivityTheory.Affgl PositivityTheory.Affgl.TopEig
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace PositivityTheory.Affgl.TopEig
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] (G J : Set A)
    (h : ∀ g ∈ G, ∃ r : ℂ, g - r • (1 : A) ∈ J) :
    ∀ z ∈ Algebra.adjoin ℂ G, z ∈ Submodule.span ℂ {(1 : A)} ⊔
      Submodule.span ℂ {y | ∃ x ∈ Algebra.adjoin ℂ G, ∃ j ∈ J, y = x * j} := by
  generalize hS : Submodule.span ℂ {y | ∃ x ∈ Algebra.adjoin ℂ G, ∃ j ∈ J, y = x * j} = S
  have hmul : ∀ x ∈ Algebra.adjoin ℂ G, ∀ s ∈ S, x * s ∈ S := by
    subst hS
    intro x hx s hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨x', hx', j, hj, rfl⟩ := hy
      exact Submodule.subset_span ⟨x * x', mul_mem hx hx', j, hj, (mul_assoc _ _ _).symm⟩
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨r, hr⟩ := h x hx
    have e : x = r • (1 : A) + 1 * (x - r • 1) := by rw [one_mul]; abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (hS ▸ Submodule.subset_span ⟨1, one_mem _, _, hr, rfl⟩)
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y hx0 _ hx hy =>
    obtain ⟨v, hv, s, hs, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hv
    rw [mul_add, mul_smul_comm, mul_one]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx) (Submodule.mem_sup_right (hmul x hx0 s hs))
end PositivityTheory.Affgl.TopEig
