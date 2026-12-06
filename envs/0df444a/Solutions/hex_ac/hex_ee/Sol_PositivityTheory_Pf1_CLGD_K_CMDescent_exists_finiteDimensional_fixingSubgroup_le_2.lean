-- Prove2me | solution 2 for PositivityTheory.Pf1.CLGD.K.CMDescent.exists_finiteDimensional_fixingSubgroup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:26.988303+00:00
-- url     : https://prove2.me/submissions/7c6f1f5c-c0ef-4285-b4c2-5a3bafd7e1e0

import Definitions.hex_ce.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriCompatibilityOfChains
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_16.hex_6b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_CMDescent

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
variable (F : Type*) {E Ω : Type*} [Field F] [Field E] [Field Ω] [Algebra F E] [Algebra E Ω] [Algebra F Ω]
  [IsScalarTower F E Ω]
namespace PositivityTheory.Pf1.CLGD.K.CMDescent
theorem _root_.solution {K L : Type*} [Field K] [Field L] [Algebra K L]
    (N : Subgroup (L ≃ₐ[K] L)) (hN : IsOpen (N : Set (L ≃ₐ[K] L))) :
    ∃ M : IntermediateField K L, FiniteDimensional K M ∧ M.fixingSubgroup ≤ N := by
  have h1 : (N : Set (L ≃ₐ[K] L)) ∈ nhds 1 := hN.mem_nhds N.one_mem
  obtain ⟨M, hM, hle⟩ := (krullTopology_mem_nhds_one_iff K L _).1 h1
  exact ⟨M, hM, hle⟩
end PositivityTheory.Pf1.CLGD.K.CMDescent
