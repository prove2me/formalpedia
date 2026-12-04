-- Prove2me | solution 1 for GlobalTheory.Pst.LetterDim.sum_finrank_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:36:42.283317+00:00
-- url     : https://prove2.me/submissions/58ae281f-b969-4114-b205-d012737bab51

import Mathlib
import Definitions.hex_f7.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalWdSpace
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_9a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankLetterHomComp
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module GlobalTheory.Pst
open GlobalTheory GlobalTheory.Pst GlobalTheory.Pst.LetterDim
variable {L U D : Type} [Field L] [Field U] [AddCommGroup D] [Module L D] (m : U →+* End L D)
  {F : Type} [Field F]
namespace GlobalTheory.Pst.LetterDim
theorem _root_.solution {k : Type} [Field k] [Algebra k L] [Algebra k F] [IsAlgClosed F]
    [FiniteDimensional k L] [Algebra.IsSeparable k L] {W : Type} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] (r : L →+* End F W)
    (hr : ∀ c : k, r (algebraMap k L c) = algebraMap F (End F W) (algebraMap k F c)) :
    ∑ s : L →ₐ[k] F, finrank F ↥(⨅ a, (r a).eigenspace (s a)) = finrank F W := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k L
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  have hpoly : ∀ a : L, ∃ q : k[X], a = aeval α q := fun a => by
    have : a ∈ (IntermediateField.adjoin k {α}).toSubalgebra := by rw [hα]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨q, hq⟩ := this
    exact ⟨q, hq.symm⟩
  have hev : ∀ q : k[X], r (aeval α q) = aeval (r α) (q.map (algebraMap k F)) := fun q => by
    rw [aeval_def, aeval_def, hom_eval₂, eval₂_map]
    congr 1
    exact RingHom.ext hr
  have hE : ∀ s : L →ₐ[k] F, (⨅ a, (r a).eigenspace (s a)) = (r α).eigenspace (s α) := fun s => by
    refine le_antisymm (iInf_le _ α) (le_iInf fun a x hx => ?_)
    obtain ⟨q, rfl⟩ := hpoly a
    rw [End.mem_eigenspace_iff] at hx ⊢
    rw [hev, End.aeval_apply_of_mem_apply_eq_smul hx, eval_map_algebraMap, aeval_algHom_apply]
  have hinj : Function.Injective fun s : L →ₐ[k] F => s α := fun s t h => AlgHom.ext fun a => by
    obtain ⟨q, rfl⟩ := hpoly a
    rw [← aeval_algHom_apply, ← aeval_algHom_apply, show s α = t α from h]
  have h0 : aeval (r α) ((minpoly k α).map (algebraMap k F)) = 0 := by
    rw [← hev, minpoly.aeval, map_zero]
  have hss : (r α).IsSemisimple := End.isSemisimple_of_squarefree_aeval_eq_zero
    (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable k α)).squarefree h0
  have hI : DirectSum.IsInternal fun s : L →ₐ[k] F => (r α).eigenspace (s α) := by
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      ((r α).eigenspaces_iSupIndep.comp hinj) (eq_top_iff.mpr ?_)
    rw [← hss.iSup_eigenspace_eq_top]
    refine iSup_le fun μ x hx => ?_
    rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem _
    have h1 := End.aeval_apply_of_mem_apply_eq_smul (p := (minpoly k α).map (algebraMap k F))
      (End.mem_eigenspace_iff.mp hx)
    rw [h0, LinearMap.zero_apply, eq_comm, smul_eq_zero_iff_left hx0, eval_map_algebraMap] at h1
    have h2 : μ ∈ Set.range fun s : L →ₐ[k] F => s α := by
      rw [Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly F α, mem_rootSet]
      exact ⟨minpoly.ne_zero hint, h1⟩
    obtain ⟨s, rfl⟩ := h2
    exact Submodule.mem_iSup_of_mem s hx
  rw [Finset.sum_congr rfl fun s _ => by rw [hE s],
    ← (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hI).finrank_eq, finrank_directSum]
end GlobalTheory.Pst.LetterDim
