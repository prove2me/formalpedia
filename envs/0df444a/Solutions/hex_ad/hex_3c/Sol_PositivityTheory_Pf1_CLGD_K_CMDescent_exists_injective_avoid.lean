-- Prove2me | solution 1 for PositivityTheory.Pf1.CLGD.K.CMDescent.exists_injective_avoid
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:38:09.161811+00:00
-- url     : https://prove2.me/submissions/39c4e560-6750-4fa1-a450-7f47243dcfed

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent
import Theorems.hex_ed.hex_72.Thm_PositivityTheory_Pf1_CLGD_K_CMDescent_exists_injective_fin
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open PositivityTheory PositivityTheory.Pf1 PositivityTheory.Pf1.CLGD PositivityTheory.Pf1.CLGD.K PositivityTheory.Pf1.CLGD.K.CMDescent
theorem solution {α ι : Type*} [Finite ι] (P : ι → α → Prop)
    (h : ∀ i (S : Set α), S.Finite → ∃ a ∉ S, P i a) (S₀ : Set α) (hS₀ : S₀.Finite) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∉ S₀ ∧ P i (f i) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨f, hf, hP⟩ := exists_injective_fin n (fun k => P (e.symm k)) (fun k => h _) S₀ hS₀
  refine ⟨f ∘ e, hf.comp e.injective, fun i => ?_⟩
  simpa using hP (e i)
